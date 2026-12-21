-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Machine

/-! How the timers of a processor change the machine. -/

@[expose] public section
namespace X86
variable {n : Nat} {Mem : Type}

/-- The controller after one step of a timer, and what the timer signals. -/
def Apic.pulse (a : Apic) (r : Regs) (time : Nat) : TimerKind → Apic × Option ApicSignal
  | .apic => (a.timerStep (r.timerTime time), a.timerSignal (r.timerTime time))
  | .preemption => (a.preemptionStep time, none)

/-- One step of a timer of processor `i`. -/
def Machine.timerStep (s : Machine n Mem) (i : Fin n) (which : TimerKind) : Machine n Mem :=
  let c := s.processors.get i
  let pulse := c.apic.pulse c.regs (s.platform.time.get i) which
  { s with
    processors := s.processors.set i { c with apic := pulse.1 }
    platform := s.platform.post (pulse.2.toList.map fun signal => (i, signal)) }

end X86
