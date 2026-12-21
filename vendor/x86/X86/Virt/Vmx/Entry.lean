-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.CheckControls
public import X86.Virt.Vmx.CheckGuest
public import X86.Virt.Vmx.Apic

/-! A VM entry loads the guest. SDM 3C 29.3.2 to 29.8. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs PendingDebug

namespace VmxGuest
variable (g : VmxGuest)

def guestSegment (v : Vmcs) (k : Slot) : Segment :=
  let s := v.segmentFields k
  segment s.selector s.base s.limit (Bits.zext 16 s.rights) s.usable

def guestRegs (v : Vmcs) (r : Regs) : Regs :=
  let long := v.has .guest64
  let ldtr := system (guestSegment v .ldtr)
  { resetDue false r with
    cr0 := { v.cr0 with cd := r.cr0.cd, nw := r.cr0.nw }
    cr3 := .ofBits (v.get guestCr3), cr4 := v.cr4
    efer := { r.efer with lma := long, lme := if v.cr0.pg then long else r.efer.lme }
    sysenter := v.sysenter guestSysenterCs guestSysenterEsp guestSysenterEip
    cs := guestSegment v .cs, cpl := (guestSegment v .ss).dpl
    ldtr := if (v.segmentFields .ldtr).usable then ldtr else .empty ldtr.selector
    tr := ⟨system (guestSegment v .tr), (v.segmentFields .tr).taskSize⟩
    gdtr := ⟨v.get guestGdtrBase, Bits.zext 16 (v.get guestGdtrLimit)⟩
    idtr := ⟨v.get guestIdtrBase, Bits.zext 16 (v.get guestIdtrLimit)⟩
    gpr := r.gpr.set .rsp (v.get guestRsp), rip := v.get guestRip
    flags := .ofBits (v.get guestRflags), systemFlags := v.flags
    interruptShadow := if v.blockedBySti then .sti else if v.blockedByMovSs then .movSs else .none
    nmiBlocked := v.blockedByNmi, monitored := [] }

def unusableBase (base : Bits 64) : Seg → Sem (Bits 64)
  | .fs | .gs | .cs => pure base
  | .ss => anyWithin 0xFFFFFFF0#64
  | .ds | .es => anyWithin (bitsBelow 32)

def loadGuestData (v : Vmcs) (seg : Seg) : Sem Unit := do
  let s := guestSegment v (.ofSeg seg)
  if (v.segmentFields (.ofSeg seg)).usable then setSegment seg s else do
    let x ← anyUnusable s.selector (← unusableBase s.base seg)
    setSegment seg (if seg == .ss then { x with dpl := s.dpl } else x)

def activity : ActivityState :=
  if g.injecting then .active else (ActivityState.all.find? g.vmcs.inState).getD .active

/-- Traps outlast an injection only as they would an INT n after MOV SS. -/
def keepsTraps : Sem Bool := do
  let r ← regs
  let event := g.vmcs.injected
  let software := event.isOneOf [.softwareInterrupt, .softwareException]
  if !g.injecting then pure (g.activity == .active || g.activity == .halted)
  else if r.cr4.fred || r.interruptShadow != .movSs || !software then pure false
  else if event.kind == .softwareInterrupt || event.namesTrap then pure true
  else anyBool

/-- After MOV SS the next instruction makes its own single-step trap. A step held over one that
is not stepped is not modelled. -/
def loadTraps : Sem VmxGuest := do
  let r ← regs
  let pending := if ← g.keepsTraps then g.vmcs.get pendingDebug else 0#64
  let stepped ← if g.injecting then showsIf .injectedIntSteps (pending.bit singleStep)
    else pure (r.interruptShadow != .movSs)
  stuckIf (g.vmcs.pends transaction)
  stuckUnless (!pending.bit singleStep || r.interruptShadow != .movSs || r.stepsInstructions)
  pure { g with
    noted := pending &&& (hits ||| bitsAt [busLock])
    stepTrap := pending.bit singleStep && stepped, breakTrap := pending.bit enabled }

def failEntry (code info : Nat) : Sem Unit := do
  let blocked := (← startRegs).nmiBlocked
  modifyRegs fun r => { r with nmiBlocked := blocked }
  g.loadHost (g.vmcs.setAll
    [(exitReason, (Bits.ofNat 64 code).setBit ExitReason.entryFailed true),
     (exitQualification, Bits.ofNat 64 info)])

/-- Valid parts of the state may be loaded before a check fails. -/
def failGuestState (info : Nat) : Sem Unit := do
  let v := g.vmcs
  let loadValid := fun row => do
    when (← v.loadable (← cpu) none [row]) (Sem.forM v.loadPlace (v.select [row]))
  let apart := VmcsRegister.outlastingEntry.flatMap fun row => row.2.map fun x => (row.1, [x])
  Sem.forM (fun row => whenShown .failedEntryLoads (loadValid row)) apart
  g.failEntry VmxExit.invalidGuest info

/-- The pages and lists that the guest's run depends on. SDM 3C 27.11.4 and 32.1. -/
def leaseStructures : Sem Unit := do
  let v := g.vmcs
  Sem.forM (fun f => lease (v.get f).toNat pageBytes) (v.select
    [(.ioBitmaps, [ioBitmapA, ioBitmapB]), (.useMsrBitmaps, [msrBitmaps]),
     (.eptpSwitching, [eptpList]), (.shadowing, [vmreadBitmap, vmwriteBitmap])])
  when (v.has .pml) (openLog (v.get pmlAddress) (v.get pmlIndex))
  let entries ← Sem.mapM (fun x => v.msrEntries x.1 x.2) msrLists
  Sem.forM (lease · 16) (← anyOf [] (entries.flatten.map ([·])))

/-- Each structure in use, with its size. -/
def structures : List (PAddr × Nat) :=
  let v := g.vmcs
  let sized := fun field size => ((v.get field).toNat, size)
  (g.root.region :: v.shadowVmcs.toList ++ g.root.active.map (·.1)).map (·, pageBytes) ++
    (v.select pages).map (sized · pageBytes) ++
    msrLists.map (fun x => sized x.1 (16 * (v.get x.2).toNat)) ++
    v.select [(.postedInterrupts, [sized postedDescriptor 64]),
      (.ipiVirtualization, [sized pidPointerTable (8 * (v.get lastPidPointer).toNat + 8)])]

/-- What changes as the guest runs, and the APIC-access page, overlap another structure.
SDM 3C 27.11 and 32.4.6.2. -/
def aliased : Bool :=
  let alone : List (Nat × Nat) := g.vmcs.select
    [(.tprShadow, [(virtualApic, pageBytes)]), (.apicAccesses, [(apicAccess, pageBytes)]),
     (.pml, [(pmlAddress, pageBytes)]), (.eptViolationVe, [(veInformation, pageBytes)]),
     (.postedInterrupts, [(postedDescriptor, 64)])]
  alone.any fun x =>
    let start := (g.vmcs.get x.1).toNat
    1 <ᵇ (g.structures.filter fun y => max start y.1 <ᵇ min (start + x.2) (y.1 + y.2)).length

/-- An exit for the TPR threshold that waits for the end of a shutdown is not modelled.
SDM 3C 29.3.2.5 and 29.7.7. -/
def loadApic : Sem VmxGuest := do
  let acts := g.delivers || (g.vmcs.has .apicAccesses && g.activity != .waitForSipi)
  let next ← g.changingApic (if acts then g.virtualizeTpr else pure g)
  stuckUnless (next.trapExit.isNone || g.activity != .shutdown)
  pure next

/-- The entry makes a shadow VMCS active. SDM 3C 27.1. -/
def withShadowVmcs : Sem VmxRoot :=
  match g.vmcs.shadowVmcs with
  | some a => do return g.root.hold a (← g.root.activated a)
  | none => pure g.root

def ofRoot (x : VmxRoot) (a : PAddr) (v : Vmcs) : VmxGuest :=
  { root := x, address := a, vmcs := v, delaysExits := true, exitsEarly := false, noted := 0#64
    injecting := v.injected.valid && !v.injectsMonitorTrap
    trapExit := none, lockExit := false, mtfExit := v.injectsMonitorTrap, stepTrap := false
    breakTrap := false, recognized := false, priority := 0#8, apicWrite := none
    oneElement := false, pauses := none, deepWait := none, timeout := none }

def narrowStack : Sem Unit := do
  maybe clearUpperRsp
  whenShown .exitLosesUpperHalves (forgetUpperHalf .rsp)

/-- Not modelled: controls or EFER that went unchecked, a CS that is unusable or 64-bit data, and
events or waits after an enclave was interrupted. -/
def enter : Sem Unit := do
  let v := g.vmcs
  whenShownIf .failedEntryLoads g.delivers do (← g.virtualizePpr).savePpr
  Sem.forM g.failGuestState (← g.guestFailure).toList
  stuckUnless (v.settingsAllowed (← cpu) && v.eferRules.hold)
  let quiet := !v.injected.valid && v.get pendingDebug == 0#64 && v.inState .active
  stuckUnless (v.cs.usable && !(v.cs.isWritableData && v.cs.long && v.has .guest64))
  stuckUnless (quiet || !v.leftEnclave)
  let idle := [VmxControl.enableInvpcid, .enableVpid].any fun c => (v.get c.field).bit c.bit
  stuckIf (← showsIf .inactiveControlsAct (idle && !v.has .secondary))
  misusedIf g.aliased
  leaveLongModeUnless (v.has .guest64)
  modifyRegs (guestRegs v)
  checkShortRoot (← regs).paging
  Sem.forM (loadGuestData v) [.es, .ss, .ds, .fs, .gs]
  Sem.forM v.loadPlace (v.select VmcsRegister.loadedAtEntry)
  when (!(← regs).in64BitMode) narrowStack
  g.setGuest
  enterSpace { v.space (← startRegs) (← cpu).vmx.eptVpid with
    sharesMisses := ← showsIf .apicPageMissed (v.has .apicAccesses) }
  Sem.forM (fun x => onFault (v.loadGuestMsr x.1) fun _ => g.failEntry VmxExit.msrLoading (x.2 + 1))
    (← v.msrEntries entryMsrLoad entryMsrLoadCount).zipIdx
  let next ← if v.has .tprShadow then g.loadApic else pure g
  g.leaseStructures
  let timer ← g.startTimer
  writeApic fun a => { a with sipiVector := none, preemptionTimer := timer }
  let prompt ← showsBare .exitsIgnoreInterruptShadow
  setGuest
    { (← next.loadTraps) with
      root := ← g.withShadowVmcs, vmcs := { v with launched := true }, delaysExits := !prompt
      exitsEarly := prompt && (← cpu).has .hypervisor }
  resume g.activity

end VmxGuest
end X86
