-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Accept
public import X86.Virt.Vmx.Event

/-! Signals that reach a processor in VMX non-root operation. SDM 3C 28.2 and 32.6. -/

@[expose] public section
namespace X86
open Sem Virt Vmcs

namespace VmxGuest
variable (g : VmxGuest)

def notification : Bits 8 := Bits.zext 8 (g.vmcs.get notificationVector)

def withoutNotification (a : Apic) : Apic :=
  if !g.notifies g.notification then a
  else { a with irr := a.irr.setBit g.notification.toNat false }

/-- Take an interrupt from the APIC or an external controller. The notification vector stays
pending for its own arrival, and hides lower vectors only if an ExtINT is pending. -/
def acknowledge : Sem Interrupt := do
  let a ← ask .readApic
  let r ← regs
  let earlier := if a.extIntPending.isSome then a else g.withoutNotification a
  let offered := earlier.deliverable.filter fun v => !r.masks v && !g.notifies v
  let fromApic := offered.isSome || (a.deliverable.any r.masks && a.priorityRaced)
  let direct ← if fromApic then anyOf none [a.extIntPending] else pure a.extIntPending
  let vector := (direct.or offered).getD a.spuriousVector
  writeApic fun b =>
    if direct.isSome then { b with extIntPending := none }
    else if offered.isSome then b.dispatch vector else { b with priorityRaced := false }
  pure (.external vector)

/-- The notification of posted interrupts does not exit, and does not end HLT. -/
def processPosted {α : Type} (began : ActivityState) : Sem α := do
  let awake ← g.awoken
  setGuest (← awake.changingApic awake.takePosted)
  resume began

/-- An ExtINT or a spurious interrupt may have the notification's vector. -/
def exitingInterrupt (began : ActivityState) : Sem Interrupt := do
  let e ← g.acknowledge
  when (g.notifies e.vector) (g.processPosted began)
  pure e

def exitOnArrival (began : ActivityState) : Arrival → Sem VmxExit
  | .init => do
    writeApic fun a => { a with initPending := false }
    pure (.plain VmxExit.init)
  | .sipi => do
    let page := (← ask .readApic).sipiVector
    when page.isNone (resume began)
    writeApic fun a => { a with sipiVector := none }
    unlessShown .parkedInitKept (writeApic fun a => { a with initPending := false })
    pure { VmxExit.plain VmxExit.sipi with qualification := page.map (Bits.zext 64) }
  | .nmi => do
    let sources := (← ask .readApic).nmiSources
    writeApic fun a =>
      let later := a.nmiSources &&& ~~~sources
      { a with nmiPending := later != 0#16, nmiSources := later }
    pure { VmxExit.qualified VmxExit.exception (← Fred.eventData (.nmi sources)) with
      event := ← g.signalWord (.nmi sources) }
  | .user | .virtualNmi | .owed | .preemption => stuck .system
  | .doorbell => do
    writeApic (·.dispatch g.notification)
    g.processPosted began
  | .interrupt => do
    let event ← if g.vmcs.has .acknowledge then do g.signalWord (← g.exitingInterrupt began)
      else pure none
    pure { VmxExit.plain VmxExit.interrupt with event := event }

end VmxGuest
end X86
