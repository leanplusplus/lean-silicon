-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Virtual8086
public import X86.Delivery.UserDelivery
public import X86.Virt.Vmx.ApicAccess

/-! What a guest is owed between instructions. SDM 3C 28.2, 28.5, 29.6 and 29.7. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- An event that stands for an instruction returns to `next`. -/
def Virt.deliverSoftware (e : Interrupt) (next : Bits 64) : Sem Unit := do
  modifyRegs fun r => { r with rip := next, interruptShadow := .none }
  watchingAccesses .debugTrapsInexact (Delivery.enter e)

namespace VmxGuest
variable (g : VmxGuest)

/-- Vectors above 20 are benign, and so is 20 where #VE does not exist (SDM 3C 29.6.1.1), which a
hypervisor may hide. Vector 21 may be contributory. -/
def injectedClass (vector : Nat) : Sem ExceptionClass := do
  let used := vector <ᵇ 20 || (vector == 20 && (← cpu).vmx.hasField eptpIndex)
  let counts ← showsIf .injectedControlFaultCounts (vector == 21)
  let hidden ← anyBoolIf (vector == 20 && (← cpu).has .hypervisor)
  pure (if used || counts || hidden then .ofVector vector else .benign)

def injectException (event : EventWord) : Sem Unit := do
  let exceptionClass ← injectedClass event.vector.toNat
  Delivery.run (.injected ⟨.exception, event.vector, event.errorCode, exceptionClass⟩)

def injectExternal (vector : Bits 8) : Sem Unit := do
  if !(← regs).notifiedBy (.external vector) then Delivery.run (.external vector) else do
    persist fun r => { r with interruptShadow := .none }
    UserDelivery.process (if g.vmcs.inState .halted then some .halted else none)

def injectNmi : Sem Unit := do
  let virtual := g.vmcs.has .virtualNmis
  let blocks := virtual || (← showsIf .injectedNmiBlocks !(virtual || (← regs).cr4.fred))
  Delivery.run (if blocks then .nmi 0#16 else .injected ⟨.nmi, VectorOf.nmi, none, .benign⟩)

/-- IOPL is not checked. -/
def injectInt (vector : Bits 8) (next : Bits 64) : Sem Unit := do
  notifyHost (.delivering (.software .interrupt vector) next)
  modifyRegs fun s => { s with rip := next, interruptShadow := .none }
  watchingAccesses .debugTrapsInexact do
    if !(← Vme.takes vector) then Delivery.enter (.software .interrupt vector) else do
      Vme.deliver vector
      clearResumeFlag

def inject : Sem Unit := do
  let event := g.vmcs.injected
  let vector := event.vector
  let r ← regs
  let next := r.addressWidth.wrap (r.rip + g.vmcs.get injectedLength)
  let extra : InjectedData := ⟨g.vmcs.get injectedData, event.nestedException⟩
  persistGuest { g with injecting := false }
  { g with injecting := false }.mayDropNoted
  persistVirt fun v => { v with injected := some extra }
  match event.kind with
  | .external => g.injectExternal vector
  | .reserved => stuck .system
  | .nmi => g.injectNmi
  | .hardwareException => injectException event
  | .softwareInterrupt => injectInt vector next
  | .privilegedException => deliverSoftware (.injected ⟨.int1, vector, none, .benign⟩) next
  | .softwareException => deliverSoftware (.software .trap vector) next
  | .other => deliverSoftware (.software .systemCall vector) next

/-- Most urgent first. The exits for a bus lock and for the TPR threshold are not ranked. -/
def exitIfDue : Sem Unit := do
  let r ← regs
  let exitFor := fun code => vmExit (.vmx (.plain code))
  let interruptFor := fun code => do
    Delivery.afterHiddenExit
    exitFor code
  when g.deepWait.isSome do persistGuest (← g.awoken)
  when (g.lockExit && g.trapExit.any (·.code == VmxExit.tprThreshold))
    (maybe (exitFor VmxExit.busLock))
  Sem.forM (fun x => vmExit (.vmx x)) g.trapExit.toList
  when g.lockExit (exitFor VmxExit.busLock)
  when g.mtfExit (exitFor VmxExit.monitorTrap)
  raiseIf (g.trapDue r) (.debug (if g.stepTrap then .singleStep else .memory))
  when (← timesOut g.timeout) do vmExit (.vmx (← g.timeoutExit (.start .active)))
  when (← g.expired) (interruptFor VmxExit.preemption)
  when (g.nmiWindowOpen r) (interruptFor VmxExit.nmiWindow)
  when (!g.delaysExits && r.interruptShadow == .sti && g.awaitsNmiWindow r)
    (maybe (interruptFor VmxExit.nmiWindow))
  when (g.takesInterruptWindow r && !g.recognized) (interruptFor VmxExit.interruptWindow)

/-- Beyond SDM 3C 32.2.3, EOI and the word above it may be cleared, and the next request is
usually seen at once. -/
def endNotification : Sem VmxGuest := do
  Sem.forM (fun x => maySkip (g.apic.write x 0#32)) [VirtualApic.eoi, VirtualApic.eoi + 4]
  let ended ← g.endService
  pure (if ← shows .notificationHidesRequest then ended else ended.evaluate)

/-- A notification of user interrupts is ended at once. SDM 3C 32.2.2 and 32.2.3. -/
def deliverVirtual (stopped : Option Stop) : Sem Unit := do
  let e := Interrupt.external g.rvi
  Delivery.afterHiddenExit
  let next ← g.changingApic g.takeRequested
  if (← regs).notifiedBy e then do
    persistGuest (← next.changingApic next.endNotification)
    UserDelivery.process stopped
  else do
    persistGuest next
    Delivery.run e

def finishWrite (offset : Nat) : Sem Unit := do
  let next := { g with apicWrite := none }
  setGuest (← next.changingApic (next.emulateWrite offset))
  resume .active

def boundary (stopped : Option Stop) (otherwise : Sem Unit) : Sem Unit :=
  if g.injecting then g.throughApic .other g.inject else do
    let due := g.takesInterruptWindow (← regs)
    Sem.forM g.finishWrite g.apicWrite.toList
    g.exitIfDue
    if due then g.throughApic .other ({ g with deepWait := none }.deliverVirtual stopped)
    else otherwise

end VmxGuest
end X86
