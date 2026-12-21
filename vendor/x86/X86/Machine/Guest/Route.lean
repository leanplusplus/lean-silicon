-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.SvmRoute
public import X86.Machine.Guest.VmxRoute

/-! Where an event that arrives between instructions goes. SDM 3C 26.8, APM 2 15.17. -/

@[expose] public section
namespace X86

def Regs.route (r : Regs) (timer : PreemptionTimer) (x : Arrival) : Route :=
  match r.virt.mode with
  | .bare => Route.deliver.unless !r.virt.gif
  | .vmxRoot _ => Route.deliver.unless (x == .init)
  | .vmxGuest g => g.route r timer x
  | .vmxAborted => .block
  | .svmGuest g => (g.route r x).unless (g.owesEvent || !r.virt.gif)

/-- The flag that holds back external interrupts. -/
def Regs.interruptFlag (r : Regs) : Bool :=
  match r.virt.mode with
  | .svmGuest g => g.interruptFlag r
  | _ => r.systemFlags.ie

/-- The vector notifies this guest of posted interrupts. -/
def Regs.postedBy (r : Regs) (vector : Bits 8) : Bool :=
  match r.virt.mode with
  | .vmxGuest g => g.notifies vector
  | _ => false

/-- A guest waits in a state so deep that the preemption timer may stand still. -/
def Regs.waitsDeeply (r : Regs) : Bool :=
  match r.virt.mode with
  | .vmxGuest g => g.deepWait.isSome
  | _ => false

end X86
