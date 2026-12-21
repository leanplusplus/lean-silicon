-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.ApicMsr
public import X86.Virt.VirtualApic
public import X86.Virt.Svm.Check

/-! How AVIC offers, ends and sends interrupts. APM 2 15.29.3, 15.29.6 and 15.29.8. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb VirtualApic
variable (g : SvmGuest)

def apic : VirtualApic := (g.page Vmcb.backingPage).toNat

/-- V_TPR usually counts only at delivery. -/
def readTpr (vTpr : Nat) : Sem (Bits 8) := do
  let task := (← g.apic.read tpr).slice 0 8
  pure (if ← showsIf .avicFree (task.field 4 4 != vTpr) then Bits.ofNat 8 (16 * vTpr) else task)

def inService : Sem (Bits 4) := do pure (priorityClass ((← g.apic.vectors isr).highest.getD 0#8))

def priority (vTpr : Nat) (busy : Bits 4) : Sem (Bits 8) := do
  pure (processorPriority (← g.readTpr vTpr) busy)

def outranks (level v : Bits 8) : Bool := Bits.ult (priorityClass level) (priorityClass v)

/-- The highest request, and whether it is held back. A disabled controller may offer none. -/
def look : Sem (Option (Bits 8) × Bool) := do
  let off ← showsIf .avicFree (!(← g.apic.read svr).bit 8)
  pure ((← g.apic.vectors irr).highest, off)

def offerAbove (level : Bits 8) (seen : Option (Bits 8) × Bool) : Sem (Option (Bits 8)) := do
  let found := seen.1.filter fun v => !seen.2 && outranks level v
  persist (change fun x => { x with seen := seen.1, offered := found })
  pure found

/-- Bits 31:8 usually keep their value. -/
def writePpr (level : Bits 8) : Sem Unit := do
  storePhysical (g.apic + ppr) level
  whenShown .avicFree (storePhysical (g.apic + ppr + 1) 0#24)

def remember (level : Bits 8) (busy : Bits 4) : Sem Unit :=
  persist (change fun x => { x with level := level, busy := busy })

/-- PPR need not be written if it has not changed. -/
def setPriority (level : Bits 8) (busy : Bits 4) : Sem Unit := do
  if level == g.level then maybe (g.writePpr level) else g.writePpr level
  remember level busy
  void (offerAbove level (← g.look))

def refreshPpr (vTpr : Nat) : Sem Unit := do
  let busy ← g.inService
  g.setPriority (← g.priority vTpr busy) busy

/-- A write to TPR or EOI usually does not look at IRR again, and withdraws no offer. -/
def reprioritise (vTpr : Nat) (task : Bits 8) (busy : Bits 4) : Sem Unit := do
  if ← shows .avicFree then g.refreshPpr vTpr else do
    let level := processorPriority task busy
    when (level != g.level) (g.writePpr level)
    remember level busy
    when (g.seen.any (outranks level)) (persist (change fun x => { x with offered := g.seen }))

/-- The case is stuck under `oddAvic`. -/
def asMeasured (odd : Bool) : Sem Unit := do stuckIf (← showsIf .oddAvic odd)

/-- Usually an entry computes and writes PPR, and other looks use the one remembered. -/
def newLevel (entering : Bool) (busy : Bits 4) : Sem (Option (Bits 8)) := do
  let level ← g.priority g.vmcb.vTpr busy
  when (← usually .avicFree entering) (g.writePpr level)
  if !entering && !(← shows .avicFree) then pure none else do
    pure (some (← anyOf level [(← g.apic.read ppr).slice 0 8]))

def poll (entering : Bool) : Sem (Option (Bits 8)) := do
  let busy ← g.inService
  let (level, seen) ← par (g.newLevel entering busy) g.look
  Sem.forM (remember · busy) level.toList
  offerAbove (level.getD g.level) seen

/-- Signals that arrive from here on ask for another look. -/
def answerDoorbell (entering : Bool) : Sem Unit := do
  writeApic fun a => { a with doorbell := false }
  void (g.poll entering)

/-- Put an interrupt in service, usually the one found earlier. -/
def acknowledge : Sem (Option (Bits 8)) := do
  let taken ← if ← shows .avicFree then g.poll false else pure g.offered
  Sem.forM (fun v => do
    g.apic.assign irr v false
    g.apic.assignOwned isr v true
    if ← shows .avicFree then g.refreshPpr g.vmcb.vTpr
    else do g.setPriority (priorityClass v ++ 0#4) (← anyOf (priorityClass v) [← g.inService]))
    taken.toList
  pure taken

def avicNextRip : Sem (Option (Bits 64)) := do
  let rip := (← regs).rip
  pure (if ← shows .avicFree then some rip else none)

/-- An exit after the instruction has completed. A debug trap that is due is lost, or stuck.
After WRMSR the interrupt shadow and RF are usually saved as they were before it. -/
def trap (code : Nat) (info1 : Bits 64) (info2 : Option (Bits 64)) : Sem Unit := do
  let start ← startRegs
  asMeasured (start.systemFlags.tf || (← regs).trapPending)
  when (g.vmcb.flag x2AvicEnable) (unlessShown .avicFree do
    modifyRegs fun r => { r with interruptShadow := start.interruptShadow }
    setSystemFlags fun f => { f with rf := start.systemFlags.rf })
  commit
  vmExit (.svm ⟨code, some info1, info2, ← avicNextRip, []⟩)

def accessInfo (register : Nat) (writes : Bool) : Bits 64 :=
  (Bits.ofNat 64 register).setBit 32 writes

def writeTpr (vTpr : Nat) : Sem Unit := do
  setControls (·.setVTpr (Bits.ofNat 4 vTpr))
  g.reprioritise vTpr (← g.readTpr vTpr) g.busy

/-- The host ends a level-triggered interrupt itself. -/
def endService : Sem (Bits 4) := do
  Sem.forM (fun v => do
    when ((← g.apic.vectors tmr).bit v.toNat)
      (g.trap SvmExit.noAcceleration (accessInfo eoi true) (some (v.zext 64)))
    g.apic.assignOwned isr v false)
    (← g.apic.vectors isr).highest.toList
  g.inService

def writeEoi : Sem Unit := do
  let (busy, task) ← par g.endService (g.readTpr g.vmcb.vTpr)
  g.reprioritise g.vmcb.vTpr task busy

inductive IpiFailure | type | notRunning | target | backingPage | vector

def IpiFailure.id : IpiFailure → Bits 32
  | .type => 0#32
  | .notRunning => 1#32
  | .target => 2#32
  | .backingPage => 3#32
  | .vector => 4#32

def IpiFailure.hasIndex : IpiFailure → Bool
  | .type | .vector => false
  | _ => true

/-- The command may be left marked busy. The manual fixes only an index into the physical table. -/
def incomplete (command : Bits 64) (why : IpiFailure) (index : Nat) : Sem Unit := do
  let busy ← shows .avicFree
  let fixed := !Icr.logical command && why.hasIndex && index <ᵇ pageBytes
  let shown ← if ← showsIf .avicFree (!fixed) then anyBits 32 else pure (Bits.ofNat 32 index)
  when busy (g.apic.write icrLow ((command.slice 0 32).setBit 12 true))
  g.trap SvmExit.incompleteIpi (command.setBit 12 (busy || command.bit 12))
    (some (why.id ++ shown))

/-- A destination: the index that an exit reports, its number in the physical table, and whether
it is skipped if invalid. -/
structure IpiTarget where
  index : Nat
  id : Option Nat
  optional : Bool

def logicalTarget (index : Nat) : Sem IpiTarget := do
  let entry ← loadPhysical 32 ((g.page logicalTable).toNat + 4 * index)
  asMeasured (entry.field 8 23 != 0)
  pure ⟨index, if entry.msb && entry.field 8 4 == 0 then some (entry.field 0 8) else none, false⟩

/-- A reserved format is usually flat if odd and clustered if even. Cluster 15 is reserved. -/
def directed (command : Bits 64) : Sem (List IpiTarget) := do
  let x : Bits 64 := if g.vmcb.xAvic then command >>> 56 else command >>> 32
  let members := fun width => (List.range width).filter x.bit
  let limit := g.vmcb.apicLimit (← cpu)
  let named := fun k id => IpiTarget.mk (if id ≤ᵇ limit then k else 2 ^ 32 - 1) (some id) false
  if !Icr.logical command then pure [named x.toNat x.toNat]
  else if !g.vmcb.xAvic then do
    let first := 16 * x.field 16 16
    let whole ← showsIf .ipiIndexCountsCluster (first != 0)
    let quarterCluster := first / 64
    pure ((members 16).map fun k => named (k + if whole then first else quarterCluster) (first + k))
  else do
    let format := (← g.apic.read dfr).field 28 4
    let flat := format % 2 == 1
    asMeasured (!flat && x.field 4 4 == 15)
    asMeasured (format != 15 && format != 0)
    Sem.mapM g.logicalTarget (if flat then members 8 else (members 4).map (4 * x.field 4 4 + ·))

def isValid (entry : Bits 64) : Bool := entry.bit 63
def isRunning (entry : Bits 64) : Bool := entry.bit 62
def entryPage (entry : Bits 64) : VirtualApic := entry.field 12 40 * pageBytes

/-- APM 2 15.29.5.2. -/
def physicalEntry (x : IpiTarget) : Sem (Bits 64) :=
  match x.id.filter (· ≤ᵇ g.vmcb.lastApic) with
  | some id => loadPhysical 64 ((g.page physicalTable).toNat + 8 * id)
  | none => pure 0#64

/-- The sender is known by its ID register. xAVIC reserves entry FFH. -/
def everyone (sender : Bool) : Sem (List IpiTarget) := do
  let all := (List.range (g.vmcb.lastApic + 1)).map fun k => IpiTarget.mk k (some k) true
  let entries ← Sem.mapM g.physicalEntry all
  let own := (← g.apic.read apicId).toNat / if g.vmcb.xAvic then 2 ^ 24 else 1
  stuckIf (g.vmcb.xAvic && isValid (entries.getD 255 0#64))
  asMeasured (!sender && entryPage (entries.getD own 0#64) != g.apic)
  pure (all.filter fun x => sender || x.index != own)

def targets (command : Bits 64) : Sem (List IpiTarget) :=
  let all := if g.vmcb.xAvic then command.field 56 8 == 255 else ~~~command >>> 32 == 0#64
  match Icr.shorthand command with
  | .allExcludingSelf => g.everyone false
  | .none => if all then g.everyone true else g.directed command
  | _ => g.everyone true

def targetEntry (command : Bits 64) (x : IpiTarget) : Sem (Option (Bits 64)) := do
  let entry ← g.physicalEntry x
  if x.optional && !isValid entry then pure none else do
    when (!isValid entry) (g.incomplete command .target x.index)
    stuckUnless (entry.field 52 10 == 0)
    when (2 ^ (← cpu).physBits ≤ᵇ entryPage entry) (g.incomplete command .backingPage x.index)
    pure (some entry)

/-- A disabled controller may refuse. The vector is usually not marked edge-triggered. With
xAVIC the request comes after older stores. -/
def request (target : VirtualApic) (vector : Bits 8) : Sem Unit := do
  when g.vmcb.xAvic (fence .drain)
  unlessShownIf .avicFree (!(← target.read svr).bit 8) do
    whenShown .avicFree (target.assign tmr vector false)
    target.assign irr vector true

/-- Returns the target if it is not running. APM 2 15.29.6.1. -/
def sendTo (command : Bits 64) (x : IpiTarget) : Sem (List Nat) := do
  let first ← g.targetEntry command x
  Sem.forM (fun y => g.request (entryPage y) (Icr.vector command)) first.toList
  let entry ← g.physicalEntry x
  let counts ← if isValid entry == first.isSome then pure first.isSome else anyBool
  if !counts then pure []
  else if !isRunning entry then pure [x.index] else do
    let host ← anyOf entry (first.filter (· != entry)).toList
    Icr.post .doorbell (.one (Bits.zext 32 (host.slice 0 12)))
    pure []

/-- Usually the steps of APM 2 15.29.6.1 come in order. Those for different targets may
interleave. -/
def send (command : Bits 64) : Sem Unit := do
  let odd := DeliveryMode.of command != .fixed || Icr.levelTriggered command
  let illegal := !legalVector (Icr.vector command)
  when (odd && !(← showsIf .avicFree (odd && illegal))) (g.incomplete command .type 0)
  when illegal (g.incomplete command .vector 0)
  asMeasured (!Bits.subsetOf command ApicMsr.icrBits)
  if Icr.shorthand command == .self then do
    g.request g.apic (Icr.vector command)
    if ← shows .avicFree then do Icr.post .doorbell (.one (← cpu).apicId)
    else void (g.poll false)
  else do
    let all ← lift (Prog.shuffle .avicFree (← g.targets command))
    unlessShown .avicFree (Sem.forM (fun x => void (g.targetEntry command x)) all)
    let asleep := (← parAll (all.map (g.sendTo command))).flatten
    Sem.forM (g.incomplete command .notRunning) (asleep.take 1)

end SvmGuest
end X86
