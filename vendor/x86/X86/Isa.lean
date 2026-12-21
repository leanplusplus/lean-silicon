-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Cycle
public import X86.Machine.Processor
public import X86.Delivery.Startup
public import X86.Delivery.UserDelivery
public import X86.Delivery.Yield
public import X86.Virt.Cycle

/-! The x86 instruction set: what a processor does at each entry point. The type `Isa` is in
`Machine/Processor`. -/

@[expose] public section
namespace X86
open Sem

def EntryPoint.run (cycle : Sem Unit) : EntryPoint → Sem Unit
  | .instruction => cycle
  | .exception e => do
    yieldToInit e
    Delivery.afterRaise e
  | .accepted (.deliver e) stopped => do
    Delivery.afterHiddenExit
    if (← regs).notifiedBy e then UserDelivery.notify stopped else Delivery.run e
  | .accepted .user _ => do
    Delivery.afterHiddenExit
    UserDelivery.run
  | .accepted .init _ => Startup.init
  | .accepted .ignoredInit _ => stop .shutdown
  | .accepted (.sipi page) _ => Startup.sipi page
  | .accepted (.diverted _) _ => stuck .system

/-- Stuck on encodings outside `subset`. Guests and their hosts use the cycle of `Virt/Cycle`. -/
def isaWithin (subset : InstrSet) : Isa := fun cpu r entry =>
  if r.runsPlainly then (entry.run (cycleWithin subset)).run cpu r
  else if r.virt.inGuest then
    (Virt.asGuest (·.run (Virt.cycleWithin subset)) entry).run cpu (r.before entry)
  else (entry.run (Virt.cycleWithin subset)).run cpu (r.before entry)

/-- Every modelled instruction. -/
def x86Isa : Isa := isaWithin fun _ _ _ => true

end X86
