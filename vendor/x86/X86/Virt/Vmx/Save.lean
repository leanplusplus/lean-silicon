-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.UserDelivery
public import X86.Virt.Vmx.Space
public import X86.Virt.Vmx.Swap
public import X86.Virt.Vmx.Timer

/-! The VMCS fields set on leaving a guest: why it left, and its state. SDM 3C 30.1 to 30.3. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs PendingDebug

def VmxExit.byVector (x : VmxExit) (vector : Bits 8) : Bool :=
  x.code == exception && x.event.any (EventWord.vector · == vector)

/-- The bits of the qualification that have a meaning. APX widens the number of a register.
SDM 3C Tables 30-1 to 30-7. -/
def VmxExit.definedBits (x : VmxExit) (c : CpuModel) : Bits 64 :=
  let wide := c.bitsFor [(12, .apx)]
  if x.byVector VectorOf.debug then 0x1680F#64 else
  ([(taskSwitch, 0xC000FFFF#64), (controlReg, 0xFFFF0F7F#64 ||| wide),
    (debugReg, 0xF17#64 ||| wide), (io, 0xFFFF007F#64), (apicAccess, bitsBelow 17),
    (eptViolation, bitsBelow 17)].lookup x.code).getD everyBit

def VmxExit.savedQualification (x : VmxExit) : Sem (Bits 64) := do
  let spare := ~~~x.definedBits (← cpu)
  let free ← showsIf .vmxReportsFree (spare != 0#64)
  disturb (if free then spare else 0#64) (x.qualification.getD 0#64)

namespace VmxGuest
variable (g : VmxGuest)

def anyFields (fields : List Nat) : Sem VmcsFields :=
  Sem.mapM (fun f => do pure (f, ← anyWithin (bitsBelow (width f)))) fields

/-- A field that the exit does not use. -/
def idleField (field bits : Nat) (usual : Sem (Bits 64)) : Sem (Nat × Bits 64) := do
  return (field, ← if ← shows .idleExitFieldsFree then anyWithin (bitsBelow bits) else usual)

/-- An unused error code is free under a hypervisor. -/
def idleCode : Sem (Bits 64) := do
  if (← cpu).has .hypervisor then anyWithin (bitsBelow 32) else pure 0#64

def eventFields (field : Nat) : Option (Bits 64) → Sem VmcsFields
  | some e => pure [(field, e &&& ~~~high32), (field + 2, e >>> 32)]
  | none => Sem.mapM id [idleField field 31 (pure 0#64), idleField (field + 2) 32 idleCode]

/-- The event whose delivery is cut short. SDM 3C 30.2.4 and FRED 11.6.3 differ on the mark of an
injected double fault. -/
def originalWord (e : Interrupt) : Sem EventWord := do
  let r ← regs
  let inner := (← startRegs).delivering.isSome || r.virt.injected.any (·.nestedException)
  let nested := r.cr4.fred && e.kind == .hardwareException && inner
  let marks ← if nested && e.isDoubleFault then anyOf false [r.virt.injected.isSome]
    else pure nested
  pure ((← eventWord e.kind e).marked (← usualBit false) marks)

def originalExtra (e : Interrupt) : Sem (Bits 64) := do
  let r ← regs
  if !r.cr4.fred || r.notifiedBy e then anyBits 64
  else pure ((r.virt.injected.map (·.data)).getD (← Fred.eventData e))

def originalFields : Option Interrupt → Sem VmcsFields
  | some e => do
    let word ← originalWord e
    pure ((originalData, ← originalExtra e) :: (← eventFields originalEvent (some word)))
  | none => do pure ((← anyFields [originalData]) ++ (← eventFields originalEvent none))

def reportedAddress (la : Bits 64) : Sem (Bits 64) := do
  let low := (← regs).addressWidth.wrap la
  return if ← showsIf .exitAddressNarrow (low != la) then low else la

def lockedBus (during : ExitContext) : Bool :=
  g.vmcs.has .busLockExiting && (during.lockedBus || g.lockExit)

def reasonWord (code : Nat) (lockedBus : Bool) : Bits 64 :=
  (Bits.ofNat 64 code).setBit ExitReason.busLock lockedBus

def lengthTo (next : Bits 64) : Sem (Bits 64) := do return (next - (← regs).rip) &&& 15#64

/-- After most faults the instruction reports its length. -/
def usualLength (during : ExitContext) : Sem (Bits 64) :=
  match during.next.filter fun _ => during.event.isNone with
  | some next => lengthTo next
  | none => anyWithin 15#64

/-- The length of the instruction that exits, or that asked for the event being delivered. -/
def lengthField (x : VmxExit) (during : ExitContext) : Sem (Nat × Bits 64) := do
  let asked := (during.event.filter (·.1.byInstruction)).map (·.2)
  let unlisted := [VmxExit.eptMisconfigured, VmxExit.instructionTimeout].contains x.code
  let promised := if unlisted then none else asked
  match x.nextRip.or promised with
  | some next => do return (instructionLength, ← lengthTo next)
  | none => idleField instructionLength 32 ((asked.map lengthTo).getD (usualLength during))

def report (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
  let locked ← if x.code == VmxExit.busLock then usualBit true else pure (g.lockedBus during)
  let free ← anyFields [msrData, extendedInfo, ioRcx, ioRsi, ioRdi, ioRip]
  let idle ← Sem.mapM id
    [idleField instructionInfo 32 (pure 0#64),
     idleField guestPhysical 64 (pure (g.vmcs.get guestPhysical)),
     idleField guestSmbase 32 (anyOf 0#64 [g.vmcs.get guestSmbase])]
  let linear ← (x.linear.map reportedAddress).getD (anyBits 64)
  pure (free ++ idle ++ (← originalFields (during.event.map (·.1))) ++
    (← eventFields exitingEvent x.event) ++
    [← lengthField x during, (guestLinear, linear), (exitReason, reasonWord x.code locked),
     (exitQualification, ← x.savedQualification),
     (injectedEvent, (g.vmcs.get injectedEvent).setBit 31 false)])

def fieldsOf (k : Slot) (s : SystemSegment) (rights : Bits 64) : VmcsFields :=
  [(guestSelector k, Bits.zext 64 s.selector.toBits), (guestBase k, s.table.base),
   (guestLimit k, Bits.zext 64 s.table.limit), (guestRights k, rights)]

def unusable (k : Slot) (s : Selector) (base : Bits 64) : Sem VmcsFields := do
  pure (fieldsOf k ⟨s, ⟨base, ← anyBits 32⟩, 0#16⟩
    ((← anyWithin 0xF0FF#64).setBit 16 true))

def savedSegment (seg : Seg) : Sem VmcsFields := do
  let k := Slot.ofSeg seg
  let s := (← regs).segment seg
  if s.usable then pure (fieldsOf k (system s) (Bits.zext 64 (rights s)))
  else if seg == .fs || seg == .gs then unusable k s.selector s.base
  else do unusable k s.selector (← anyWithin (bitsBelow 32))

/-- The privilege level is saved in the rights of SS. -/
def withLevel (cpl : Bits 2) (x : Nat × Bits 64) : Nat × Bits 64 :=
  if x.1 == guestRights .ss then (x.1, x.2.splice 5 cpl) else x

def savedLocalTable : Sem VmcsFields := do
  let s := (← regs).ldtr
  if s.present then pure (fieldsOf .ldtr s (Bits.zext 64 (tableRights s)))
  else do unusable .ldtr s.selector (← anyBits 64)

/-- Bits that came without a trap may be dropped. -/
def stillNoted : Sem (Bits 64) :=
  if g.vmcs.pends enabled || g.vmcs.pends singleStep || g.noted == 0#64 then pure g.noted
  else anyOf 0#64 [g.noted &&& ~~~hits, g.noted]

/-- A code breakpoint on the next instruction may show too. -/
def pendingHits (doubtful : Bool) : Sem (Bits 4) := do
  let hits := (← regs).breakpointDue.hits
  if ← shows (if doubtful then .debugTrapsInexact else .trapReportFree) then anyBits 4
  else do
    let all := hits ||| (← codeHits)
    pure (if ← showsIf .debugTrapsInexact (all != hits) then all else hits)

/-- A step that MOV SS delays is `sure` to show only in some exits, and need not show if the entry
loaded the delay with no step pending. The other exits may cut short an instruction that met a
breakpoint or `locked` the bus, perhaps at another level. -/
def pendingTraps (sure locked : Bool) : Sem (Bits 64) := do
  let r ← regs
  let trapped := !sure && locked && r.debug.debugCtl.bld && (← cpu).has .busLockDetect
  let saved ← if trapped then anyOf (r.cpl != ring0) [r.cpl == ring0] else pure false
  let lock := r.busLockDue || saved
  let watched := !sure && !(r.debug.watching .memory ++ r.debug.watching .port).isEmpty
  let doubtful := r.breakpointDue == .perhaps || watched
  let due ← showsIf .debugTrapsInexact doubtful
  let delayed := r.interruptShadow == .movSs && r.stepsInstructions
  let first := g.vmcs.blockedByMovSs && g.vmcs.flags.tf && r.rip == g.vmcs.get guestRip
  let unloaded := delayed && first && !g.vmcs.pends singleStep
  let hidden ← if unloaded then anyBool else showsIf .exitDropsHeldStep (delayed && !sure)
  let step := g.stepTrap || (delayed && !hidden)
  pure ((← g.stillNoted) ||| Bits.zext 64 (← pendingHits (doubtful || lock)) |||
    Bits.ofFlags 64
      [(busLock, lock), (enabled, due || lock || r.trapDue || g.breakTrap), (singleStep, step)])

def savedTraps (x : VmxExit) (during : ExitContext) : Sem (Bits 64) := do
  let early :=
    [VmxExit.init, VmxExit.tprThreshold, VmxExit.virtualizedEoi, VmxExit.apicWrite,
     VmxExit.monitorTrap, VmxExit.busLock]
  let sure := early.contains x.code
  if sure || ((← regs).interruptShadow == .movSs
    && !x.byVector VectorOf.debug) then g.pendingTraps sure during.lockedBus
  else pure 0#64

def savedPlaces : Sem VmcsFields := do
  let exist := (← cpu).vmx.hasField
  let places := (VmcsRegister.alwaysSaved.flatMap (·.2)).filter (exist ·.1)
  Sem.mapM (fun x => do pure (x.1, ← x.2.read)) (g.vmcs.select VmcsRegister.savedAtExit ++ places)

def savedMode : Sem VmcsFields := do
  let controls := (g.vmcs.get entryControls).setBit VmxControl.guest64.bit (← regs).efer.lma
  pure (if (← cpu).vmx.savesLongMode then [(entryControls, controls)] else [])

/-- A notification of user interrupts does not end HLT. -/
def savedActivity (r : Regs) (during : ExitContext) : Bits 64 :=
  if !during.event.any (r.notifiedBy ·.1) then during.activity.number
  else if r.virt.injected.isSome then g.vmcs.get activityState
  else during.began.number

/-- Under FRED an exit in the delay after STI may save it and a pending step in any pair, if they
disagree. -/
def guestState (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
  let r ← regs
  let parts ← Sem.mapM id (Seg.all.map savedSegment ++
    [savedLocalTable,
     pure (fieldsOf .tr r.tr.toSystemSegment (Bits.zext 64 (taskRights r.tr))),
     g.savedPlaces, g.savedMode, savedPdptes,
     if g.vmcs.has .saveTimer then g.timeLeft else pure []])
  let traps ← g.savedTraps x during
  let odd := r.cr4.fred && r.interruptShadow == .sti && traps.bit singleStep != r.stepsInstructions
  let loose := fun bit => disturb (Bits.ofFlags 64 [(bit, odd)])
  pure (parts.flatten.map (withLevel r.cpl) ++
    [(guestGdtrBase, r.gdtr.base), (guestGdtrLimit, Bits.zext 64 r.gdtr.limit),
     (guestIdtrBase, r.idtr.base), (guestIdtrLimit, Bits.zext 64 r.idtr.limit),
     (guestCr0, r.cr0.toBits), (guestCr3, r.cr3.toBits), (guestCr4, r.cr4.toBits),
     (guestSysenterCs, SyscallMsr.sysenterCs.read r),
     (guestSysenterEsp, r.sysenter.rsp), (guestSysenterEip, r.sysenter.rip),
     (guestRsp, r.gpr.get .rsp), (guestRip, r.rip), (guestRflags, r.rflags),
     (guestDeadline, 0#64), (activityState, g.savedActivity r during),
     (pendingDebug, ← loose singleStep traps), (interruptibility, ← loose 0 r.interruptibility)])

end VmxGuest
end X86
