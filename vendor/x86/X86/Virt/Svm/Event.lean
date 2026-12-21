-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.KernelEntry
public import X86.Delivery.Startup
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Exit

/-! Events in an SVM guest. APM 2 15.8.4, 15.12 to 15.14, 15.20 and 15.21. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb
variable (g : SvmGuest)

/-- Save the guest, with an event on its way. -/
def startEvent : Sem Unit := do
  persistMode (.svmGuest g)
  persist Regs.beforeEvent

/-- Unless `strict`, the bytes are read as data, from pages of either level. -/
def translateCode (strict : Bool) (offset : Bits 64) : Sem Translation := do
  let la ← linearAddress .cs offset 1 .execute
  let fetch ← programAccess .execute
  let look := fun acc => ask (.translate (fetch.width.wrap la) acc)
  if strict then look fetch else do
    let a ← look ⟨.read, .supervisor (!(← anyBool)), fetch.width⟩
    if a.isPageFault then look ⟨.read, .user, fetch.width⟩ else pure a

/-- Up to `left` bytes of code, ending at the first fault. Uncached memory gives any bytes. -/
def codeBytes (strict : Bool) (offset : Bits 64) : (left : Nat) → Sem (List Byte)
  | .zero => pure []
  | .succ left => do
    match ← attempt (translateCode strict offset) with
    | .inr (.pageFault (.nested f)) => do
      stuckUnless (f.cause != .apicPage && f.cause != .misplaced)
      pure []
    | .inl _ | .inr (.pageFault _) => pure []
    | .inr .unmodelled => do
      let noise ← anyBits 120
      pure (noise.toBytes.take (← anyUpTo (left + 1)))
    | .inr (.ok a) => do pure ((← load 8 [a]) :: (← codeBytes strict (offset + 1#64) left))

/-- Usually none for a fault during a delivery. Older parts may stop early (AMD erratum
1096). -/
def faultingCode (during : ExitContext) (acc : Access) : Sem (List Byte) := do
  if acc.isFetch || !(← cpu).has .decodeAssists then pure [] else do
    let strict ← shows .exitFetchesCode
    let count ← usual (if during.event.isSome && !strict then 0#64 else 15#64) 15#64
    codeBytes strict (← regs).rip count.toNat

def pagingExit (during : ExitContext) (acc : Access) (code : Nat) (error address : Bits 64) :
    Sem Unit := do
  g.exit ⟨code, some error, some address, none, ← faultingCode during acc⟩ during

/-- A fault that would have escalated is usually not marked as external, unless an earlier event
led to it. #TS and real mode usually report a code too. -/
def reportedError (during : ExitContext) : Exception → Sem (Option (Bits 64))
  | .doubleFault => pure none
  | e => do
    let odd ← shows .svmReportsFree
    let inherited ← anyBoolIf (← startRegs).delivering.isSome
    let marked := odd || inherited || (← regs).delivering.all (· == .benign)
    let real := (← regs).inRealMode
    let full := if real then e.withExternal (during.event.any (·.1.setsExt)) else e
    let code ← Delivery.errorCode (.exception (if marked then full else e.withExternal false))
    pure (code.filter fun _ => !odd || (!real && e.vector != VectorOf.invalidTss))

/-- The saved address is the one that delivery would push, but usually RF is not. -/
def asDelivered (e : Exception) : Sem Unit := do
  let frame ← Delivery.savedFrame (.exception e) (← regs).cs.selector
  modifyRegs frame.interrupted
  whenShown .exitSetsRf (setRflags frame.rflags)

/-- An instruction that faults after it has saved its progress may still be in the shadow. -/
def mayRegainShadow : Sem Unit := do when (← leftShadow) (maybe regainShadow)

def withoutTag (address : Bits 64) : Sem (Bits 64) := do
  if ← Delivery.losesTag address then do pure (address.splice 57 (← anyBits 7))
  else pure address

def reportInterceptedDebug (e : Exception) : Sem Unit := do
  let old := (← regs).debug.debugCtl
  reportDebug (.exception e)
  whenShownIf .debugExitKeepsControls ((← regs).debug.debugCtl.toBits != old.toBits)
    (persist fun r => { r with debug.debugCtl := old })

/-- End guest mode in a state that only the pending INIT can leave. -/
def abandon : Sem Unit := do
  let c ← cpu
  g.host.restoreSpeculation
  when g.vmcb.nests (modifyRegs fun r => { r with pat := g.host.word Save.pat })
  modifyRegs fun r => { r.afterInit c with nmiBlocked := true }
  leaveSpace none
  resume .halted

/-- An INIT that the host lets through may come before a single-step trap. APM 2 8.5. -/
def yieldToInit : Exception → Sem Unit
  | .debug .singleStep => when (!g.vmcb.intercepts SvmExit.init) do
    let a ← ask .readApic
    when ((← regs).diverts a .init) (maybe g.abandon)
  | _ => pure ()

/-- Exit if the host takes `e`. The debug registers are written first, and CR2 is not. -/
def onException (during : ExitContext) (e : Exception) : Sem Unit := do
  let code := SvmExit.exception e.vector
  g.yieldToInit e
  keepInterruptShadow during
  when (e.exceptionClass != .benign) mayRegainShadow
  match e with
  | .pageFault _ acc (.nested f) => do
    stuckUnless (f.cause != .apicPage)
    asDelivered e
    when (f.cause == .logFull) do
      g.exit ⟨SvmExit.pmlFull, some (← anyBits 64), some (← anyBits 64), none, []⟩ during
    g.pagingExit during acc SvmExit.nestedFault (← f.errorCode (← regs).paging) (← f.reported)
  | .pageFault address acc cause => when (g.vmcb.intercepts code) do
    asDelivered e
    g.pagingExit during acc code (← Delivery.pageFaultCode acc cause) (← withoutTag address)
  | _ => when (g.vmcb.intercepts code) do
    reportInterceptedDebug e
    asDelivered e
    g.exit { SvmExit.plain code with info1 := ← reportedError during e } during

/-- APM 2 15.14.1; the flags are bits 36, 38, 44 and 48 of EXITINFO2. -/
def onTaskSwitch (during : ExitContext) (x : TaskRequest) : Sem Unit := do
  let rf := x.leaving.systemFlags.rf
  let how := Bits.ofFlags 32
    [(4, x.source == .iret), (6, x.source == .jump), (12, x.errorCode.isSome), (16, rf)]
  whenShownIf .taskExitSetsRf rf setResumeFlag
  g.exit ⟨SvmExit.taskSwitch, some (x.target.toBits.zext 64),
    some (how ++ (← orZero x.errorCode 0#64).zext 32), none, []⟩ during

/-- Runs on the saved registers before each request. Counting the bus locks of a delivery is not
modelled. -/
def onRequest (during : ExitContext) : Req → Sem Unit
  | .virt (.notify (.exit (.svm x))) => g.exit x during
  | .virt (.notify (.taskSwitch x)) =>
    when (g.vmcb.intercepts SvmExit.taskSwitch) (g.onTaskSwitch during x)
  | .rmw .lock loc _ =>
    stuckUnless (!g.vmcb.intercepts SvmExit.busLock || during.event.isNone ||
      Physical.aligned (loc.headD 0) loc.length)
  | _ => pure ()

/-- A wait before the instruction pointer has moved is for an x87 error. -/
def onStop (during : ExitContext) : Stop → Sem Unit
  | .waiting _ => do
    when (g.vmcb.intercepts SvmExit.ferrFreeze && (← regs).rip == (← startRegs).rip)
      (g.exit (.plain SvmExit.ferrFreeze) during)
  | _ => pure ()

def onShutdown (during : ExitContext) : Sem Unit := do
  when (g.vmcb.intercepts SvmExit.shutdown) do
    whenShown .exitSetsRf setResumeFlag
    g.exit (.plain SvmExit.shutdown) during
  persist fun r => { r with interruptShadow := .none }

/-- It does not block physical NMIs. -/
def virtualNmi (code : Option (Bits 32)) : Sem Unit :=
  Delivery.run (.injected ⟨.nmi, VectorOf.nmi, code, .benign⟩)

/-- The delivery begins with the instruction. APM 2 15.7.3 names no exception. -/
def guestInt (e : Interrupt) : Sem Unit := do
  notifyHost (.delivering e (← regs).rip)
  execInt e

/-- Run `m` as an instruction that ends at the next instruction pointer, if there is one. -/
def asInstruction (m : Sem Unit) : Sem Unit := do
  let next := g.vmcb.word (if (← cpu).has .nrips then nextRip else Save.rip)
  modifyRegs fun r => { r with rip := next, interruptShadow := .none }
  clearResumeFlag
  watchingAccesses .debugTrapsInexact m

/-- DR6 stays as the host set it (APM 2 15.12.2 and D.1). The controls change as for INT1. -/
def reportInjectedDebug : Sem Unit := do
  let status := (← regs).debug.dr6
  reportDebug .int1
  persist fun r => { r with debug.dr6 := status }

/-- Exceptions but #DB and #MC push RF set. #TS usually pushes it clear. -/
def injectException (event : EventWord) : Sem Unit := do
  let vector := event.vector
  when (vector == VectorOf.debug) reportInjectedDebug
  when (vector != VectorOf.debug && vector != VectorOf.machineCheck) setResumeFlag
  when (vector == VectorOf.invalidTss) (unlessShown .svmEffectsFree clearResumeFlag)
  Delivery.run (.injected ⟨.exception, vector, event.errorCode, .ofVector vector.toNat⟩)

/-- Deliver what VMRUN owes: the injected event or, if there is none, #GP. Interrupts push an error
code if asked. -/
def inject : Sem Unit := do
  let event := g.vmcb.injected
  let coded := fun kind plain =>
    if event.hasErrorCode then .injected ⟨kind, event.vector, event.errorCode, .benign⟩ else plain
  let software := fun kind => coded .software (.software kind event.vector)
  let masks := event.isOneOf [.nmi] && g.vmcb.flag vNmiEnable
  startEvent { g with owesEvent := false
                      vmcb := g.vmcb.setFlag vNmiMask (masks || g.vmcb.flag vNmiMask) }
  gpIf (!event.valid)
  match event.kind with
  | .external => Delivery.run (coded .exception (.external event.vector))
  | .nmi => virtualNmi event.errorCode
  | .softwareInterrupt => do
    stuckUnless ((← cpu).has .nrips)
    g.asInstruction (guestInt (software .interrupt))
  | .hardwareException =>
    if event.namesTrap then g.asInstruction (softwareInterrupt (software .trap))
    else injectException event
  | .reserved | .privilegedException | .softwareException | .other => stuck .system

def exitFor (code : Nat) : Sem Unit := vmExit (.svm (.plain code))

/-- AVIC usually honours the intercept. -/
def takeInterrupt : Sem (Option (Bits 8)) := do
  let avic := g.vmcb.flag avicEnable
  when (g.vmcb.intercepts SvmExit.vintr) (unlessShownIf .avicFree avic (exitFor SvmExit.vintr))
  if avic then do
    g.startEvent
    g.acknowledge
  else do
    startEvent { g with vmcb := g.vmcb.setFlag vIrq false }
    pure (some g.vmcb.vIntrVector)

def boundary (stopped : Option Stop) (otherwise : Sem Unit) : Sem Unit := do
  let r ← regs
  if g.owesEvent then g.inject
  else if g.nmiDue r then do
    Delivery.afterHiddenExit
    startEvent { g with vmcb := (g.vmcb.setFlag vNmi false).setFlag vNmiMask true }
    virtualNmi none
  else if g.interruptDue r then do
    Delivery.afterHiddenExit
    match ← g.takeInterrupt with
    | some vector => Delivery.run (.external vector)
    | none => resume (.ofStop stopped)
  else do
    whenShownIf .wideV86Code (r.mode == .wideV86) (stuck .system)
    otherwise

/-- An event that exits stays pending for the host. -/
def arrive (stopped : Option Stop) : Arrival → Sem Unit
  | .init => do
    when (g.vmcb.intercepts SvmExit.init) (exitFor SvmExit.init)
    g.abandon
  | .doorbell => do
    g.answerDoorbell false
    resume (.ofStop stopped)
  | .nmi => exitFor SvmExit.nmi
  | _ => exitFor SvmExit.intr

end SvmGuest
end X86
