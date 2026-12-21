-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Apic

/-! Faults, task switches and shutdown in VMX non-root operation.
SDM 3C 28.2, 28.4, 28.5 and 30.2. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

namespace VmxGuest
variable (g : VmxGuest)

/-- An instruction that enters or leaves the kernel may drop `noted`, or only its breakpoint hits.
FRED drops pending traps. -/
def mayDropNoted : Sem Unit := do
  if (← regs).cr4.fred then persistGuest { g with noted := 0#64, breakTrap := false }
  else when (g.noted != 0#64) (maybe do
    persistGuest { g with noted := ← anyOf 0#64 [g.noted &&& ~~~PendingDebug.hits] })

/-- Before a debug exception. -/
def recallNoted : Sem Unit := do
  let x ← g.stillNoted
  when (x != 0#64) (persist fun r =>
    { setDue (.matched (r.breakpointDue.hits ||| x.slice 0 4)) r with
      busLockDue := r.busLockDue || x.bit PendingDebug.busLock })

/-- What is owed for an instruction or a delivery, even if it faults. -/
def owedFor (during : ExitContext) : Sem VmxGuest := do
  g.excuseWrite during
  pure { g with
    lockExit := g.lockedBus during, apicWrite := during.apicWrite.or g.apicWrite
    oneElement := false }

/-- An instruction or a delivery is over. A notification of user interrupts need not count as a
monitor-trap step unless injected. -/
def afterStep (during : ExitContext) : Sem VmxGuest := do
  let r ← regs
  let steps := g.vmcs.has .monitorTrap
  let notified := during.event.any (r.notifiedBy ·.1) && r.virt.injected.isNone
  let traps ← if notified then anyBoolIf steps else pure steps
  pure { (← g.owedFor during) with mtfExit := traps }

/-- Whether an IRET that is cut short let NMIs in again. -/
def unblocked (during : ExitContext) : Sem Bool := do
  if g.vmcs.iretKeepsBlocking || during.event.isSome then usualBit false
  else pure ((← startRegs).nmiBlocked && !(← regs).nmiBlocked)

def debugQualification (cause : DebugCause) : Sem (Bits 64) := do
  let r ← regs
  pure (cause.alone (← currentHits r cause) r.busLockDue)

/-- CR2 and DR6 are left alone. -/
def exceptionInfo : Exception → Sem (Option (Bits 64))
  | .pageFault address _ _ => do return some (← reportedAddress address)
  | .debug cause => do return some (← debugQualification cause)
  | e => do
    modifyRegs e.report
    pure none

def catches (event : EventWord) : Bool :=
  let matched := (event >>> 32) &&& g.vmcs.get pageFaultMask == g.vmcs.get pageFaultMatch
  (g.vmcs.get exceptionBitmap).bit event.vector.toNat ==
    (event.vector != VectorOf.pageFault || matched)

/-- RIP and RF as a handler would find them. RF may be lost (Intel erratum EMR8). -/
def asPushed (e : Interrupt) : Sem VmcsFields := do
  let r ← regs
  let frame ← Delivery.savedFrame e r.cs.selector
  let lost ← showsIf .debugTrapsInexact r.delivering.isSome
  let ran := lost || (e.byInstruction && r.virt.injected.isNone)
  pure [(guestRip, frame.rip),
    (guestRflags, if ran then withResumeFlag frame.rflags false else frame.rflags)]

/-- A delivery that is cut short leaves RIP alone. SDM 3C 30.1. -/
def flagsAsPushed (during : ExitContext) : Sem VmcsFields := do
  let pushed ← Sem.mapM (asPushed ·.1) during.event.toList
  pure (pushed.flatten.filter (·.1 == guestRflags))

def exitIfCaught (during : ExitContext) (e : Exception) : Sem Unit := do
  when (e.vector == VectorOf.debug) g.recallNoted
  let r ← regs
  let event ← eventWord .hardwareException (.exception e)
  when (g.catches event) do
    let inner := r.cr4.fred && during.event.isSome && e.exceptionClass != .doubleFault
    let marks ← if inner && during.event.any (r.notifiedBy ·.1) then anyBool else pure inner
    g.exit
      { VmxExit.plain VmxExit.exception with
        qualification := ← exceptionInfo e, details := ← asPushed (.exception e)
        event := some (event.marked (← g.unblocked during) marks) }
      (if e.exceptionClass == .doubleFault then { during with event := none } else during)
  let waits := g.breakTrap && e.vector != VectorOf.debug && !r.cr4.fred
  let kept ← showsIf .debugTrapsInexact waits
  persistGuest { (← g.owedFor during) with
    noted := 0#64, stepTrap := false, breakTrap := kept
    timeout := g.timeout.map Timeout.retried }

/-- The offset may be wrong when a flag is set in a table (Intel erratum HSD68). -/
def blurred (f : NestedFault) (la : Bits 64) : Sem (Bits 64) := do
  let marking := f.target.purpose.isTable && f.target.access.stores
  if ← showsIf .vmxReportsFree marking then do return la.splice 0 (← anyBits 12) else pure la

/-- Bit 12 tells of unblocked NMIs, and bit 16 that no instruction made the access. -/
def marked (during : ExitContext) (info : Bits 64) : Sem (Bits 64) := do
  return (info.setBit 12 (← g.unblocked during)).setBit 16 during.userInterrupt

def exitOnAccess (during : ExitContext) (x : VmxExit) : Sem Unit := do
  let pushed ← flagsAsPushed during
  when during.event.isNone (if during.userInterrupt then maybe setResumeFlag else setResumeFlag)
  g.exit { x with details := x.details ++ pushed } during

/-- The manual does not settle user interrupts or addresses beyond the tables, and a shadow stack
may have been left busy. SDM 3C 28.5.8.1. -/
def converts (during : ExitContext) (f : NestedFault) : Sem Bool := do
  let able := g.vmcs.has .eptViolationVe && (← regs).cr0.pe && during.event.isNone
  if !able then pure false
  else if (← loadPhysical 32 ((g.vmcs.get veInformation).toNat + 4)) != 0#32 then pure false
  else if f.suppressVe == some true then showsIf .suppressIgnored f.target.purpose.isTable
  else if f.suppressVe.isNone || during.userInterrupt || f.target.access.isShadow then anyBool
  else pure true

/-- SDM 3C Table 28-23. -/
def raiseVe (during : ExitContext) (info linear physical : Bits 64) : Sem Unit := do
  let area := (g.vmcs.get veInformation).toNat
  let reason := reasonWord VmxExit.eptViolation false
  Sem.forM (fun x => storePhysical (area + 8 * x.2) x.1)
    [reason ||| high32, info, linear, physical].zipIdx
  storePhysical (area + 32) (Bits.zext 16 (g.vmcs.get eptpIndex))
  settleNestedFault (← regs)
  g.exitIfCaught during .virtualization
  raise .virtualization

def onViolation (during : ExitContext) (address : Bits 64) (f : NestedFault) : Sem Unit := do
  let acc := f.target.access
  let pushes := during.event.isSome && acc.kind == .write && acc.privilege != .implicit
  let info ← g.marked during (← f.qualification (g.vmcs.get eptPointer) (← cpu).vmx.eptVpid
    (g.vmcs.has .modeBasedExecute) (if pushes then some false else during.readsFirst))
  let linear := f.linear (← blurred f address)
  when (← g.converts during f) do
    g.raiseVe during info (← reportedAddress (← orAny linear)) f.physical
  g.exitOnAccess during
    { VmxExit.qualified VmxExit.eptViolation info with
      linear := linear, details := [(guestPhysical, f.physical)] }

def usuallyZero (n : Nat) : Sem (Bits n) := do
  if ← shows .vmxOptionsReportFree then anyBits n else pure 0#n

/-- A user interrupt's access may be reported as an instruction's. SDM 3C Table 30-6. -/
def accessType (during : ExitContext) (x : GuestAccess) : Sem Nat :=
  let linear := x.purpose.isPage
  let plain :=
    if !linear then 15 else if x.access.isFetch then 2 else if x.access.stores then 1 else 0
  if during.event.isSome then pure (if linear then 3 else 10)
  else if during.userInterrupt then anyOf plain (if linear then [4, 3] else [11, 10])
  else pure plain

/-- A write other than a plain store may have locked the bus. -/
def mayHaveLocked (during : ExitContext) (type : Nat) : Sem ExitContext :=
  if type == 1 && during.readsFirst.getD true then anyOf during [{ during with lockedBus := true }]
  else pure during

/-- Bit 16 may stay clear (Intel erratum SPR63). -/
def onApicAccess (during : ExitContext) (x : GuestAccess) : Sem Unit := do
  let type ← accessType during x
  let offset ← if type <ᵇ 10 then pure (Bits.ofNat 12 x.address) else anyBits 12
  let apart ← if during.userInterrupt then anyBool else pure false
  let info := Bits.ofBool 1 apart ++ Bits.ofNat 4 type ++ offset
  g.exitOnAccess (← mayHaveLocked during type) (.qualified VmxExit.apicAccess (Bits.zext 64 info))

def timeoutExit (during : ExitContext) : Sem VmxExit := do
  let info := ((← usuallyZero 64).setBit 0 (← shows .timeoutLosesGuest)).setBit 12
    (← g.unblocked during)
  pure { VmxExit.qualified VmxExit.instructionTimeout info with
    details := [(guestRflags, withResumeFlag (← regs).rflags (← anyBool))] }

def onTimeout (during : ExitContext) : Sem Unit := do
  let untold ← showsIf .timeoutLosesEvent during.event.isSome
  g.exit (← g.timeoutExit during) (if untold then { during with event := none } else during)

def onNestedFault (during : ExitContext) (address : Bits 64) (f : NestedFault) : Sem Unit :=
  match f.cause with
  | .misconfigured => g.exitOnAccess during
    { VmxExit.plain VmxExit.eptMisconfigured with details := [(guestPhysical, f.physical)] }
  | .logFull => do
    g.exitOnAccess during (.qualified VmxExit.logFull (← g.marked during (← usuallyZero 64)))
  | .apicPage => g.onApicAccess during f.target
  | .timedOut => g.onTimeout during
  | .notPresent | .permissions | .misplaced => g.onViolation during address f

/-- Exit if the host takes the fault. A new single-step trap waits its turn at the boundary. -/
def onException (during : ExitContext) : Exception → Sem Unit
  | .pageFault address _ (.nested f) => g.onNestedFault during address f
  | .debug .singleStep => do
    when (!g.stepTrap) do
      setGuest { (← g.afterStep during) with stepTrap := true }
      resume .active
    g.exitIfCaught during (.debug .singleStep)
  | e => g.exitIfCaught during e

def sourceNumber : TaskSource → Bits 2
  | .call => 0#2
  | .iret => 1#2
  | .jump => 2#2
  | .gate => 3#2

def touchTask (t : SystemTable) : Sem Unit := maybe do
  let la := t.base + Bits.ofNat 64 (← anyUpTo (min t.limit.toNat 0x6B))
  void (lift (Physical.translate la ⟨← anyOf .read [.write], .implicit, .b32⟩))

def taskExit (during : ExitContext) (x : TaskRequest) : Sem Unit := do
  let r ← regs
  whenShown .taskFaultsBeforeExit do
    touchTask r.tr.table
    touchTask ((← readDescriptor x.target 0 false).systemSegment x.target).table
  let rip := if during.event.all (·.1.byInstruction) then r.rip else x.leaving.rip
  let rflags := withResumeFlag r.rflags x.leaving.systemFlags.rf
  let info := (Bits.zext 64 x.target.toBits).splice 30 (sourceNumber x.source)
  g.exit
    { VmxExit.qualified VmxExit.taskSwitch info with
      nextRip := if x.source == .gate then none else some x.leaving.rip
      details := [(guestRip, rip), (guestRflags, rflags)] }
    during

/-- Runs on the saved registers before each request. Whether a locked write to the virtual APIC
locks the bus is not modelled. -/
def onRequest (during : ExitContext) : Req → Sem Unit
  | .virt (.notify (.exit (.vmx x))) => g.exit x during
  | .virt (.notify (.taskSwitch x)) => g.taskExit during x
  | .virt (.notify (.writesApic _)) => when during.apicWrite.isNone checkLeases
  | .rmw .lock _ _ => when during.apicWrite.isSome do
    stuckIf (g.vmcs.has .busLockExiting || (← detectsBusLocks))
  | _ => pure ()

/-- Posted interrupts may leave a guest halted without a step. Only HLT still owes its step. -/
def onStop (during : ExitContext) (s : Stop) : Sem Unit := do
  let halts := ActivityState.ofStop (some s) == .halted
  let ran := during.event.isNone && halts && (← regs).stepsInstructions
  when (during.began == .active || during.event.isSome) do
    persistGuest { (← g.afterStep during) with stepTrap := ran, timeout := none }

/-- Runs on the final registers of an instruction or a delivery. A notification that met a
breakpoint may leave the guest halted until the trap. -/
def onDone (during : ExitContext) : Sem Unit := do
  setGuest (← (← g.awoken).afterStep during)
  let r ← regs
  let held := r.trapDue && during.event.any (r.notifiedBy ·.1) &&
    g.savedActivity r during == ActivityState.halted.number
  when held (maySkip halt)

def onShutdown (during : ExitContext) : Sem Unit := do
  let frame ← Delivery.savedFrame (.exception .doubleFault) (← regs).cs.selector
  maybe setResumeFlag
  g.exit { VmxExit.plain VmxExit.tripleFault with details := [(guestRip, frame.rip)] }
    { during with event := none }

def signalWord (e : Interrupt) : Sem (Option (Bits 64)) := do
  pure (some ((← eventWord e.kind e).marked (← g.unblocked (.start .active)) false))

end VmxGuest
end X86
