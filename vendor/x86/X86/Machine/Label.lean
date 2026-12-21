-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Platform

/-! What a step of the machine shows. -/

@[expose] public section
namespace X86

inductive Label (n : Nat)
  | processor (i : Fin n) (e : ProcessorEvent)
  /-- An internal step of the memory system, such as a store leaving a buffer. -/
  | memory (a : Agent (Fin n))
  | device (d : Nat) (e : DeviceAccess)
  | deviceInterrupt (m : ApicMessage)
  /-- The clock of a processor advances. -/
  | tick (i : Fin n)
  /-- A timer of processor `i` counts down or fires. -/
  | timer (i : Fin n) (which : TimerKind)
  /-- A processor drops translations for INVLPGB. -/
  | shootdown (x : PendingShootdown n)
  /-- A step of another part of a larger system. The machine itself never takes it. -/
  | silent

variable {n : Nat} {σ : Type}

/-- The event memory serves in a step, walks and prefetches included. A store leaving a buffer is
not one, nor is a shootdown. -/
def Label.access : Label n → Option (Agent (Fin n) × MemEvent)
  | .processor i e => e.access.map fun x => (.processor i, x)
  | .device d e => some (.device d, e.event)
  | .memory _ | .deviceInterrupt _ | .tick _ | .timer _ _ | .shootdown _ | .silent => none

def Label.closed (interrupts : ApicMessage → Bool) : Label n → Bool
  | .device _ _ => false
  | .deviceInterrupt m => interrupts m
  | .processor _ _ | .memory _ | .tick _ | .timer _ _ | .shootdown _ | .silent => true

/-- The system whose devices start no access and send only the messages in `interrupts`, whatever
processors do with ports. Stores that devices buffered earlier may still land.
A processor's counters, sensors, error reports and power feedback count as devices. -/
def Lts.closed (S : Lts (Label n) σ) (interrupts : ApicMessage → Bool) : Lts (Label n) σ :=
  fun s l t => S s l t ∧ l.closed interrupts

end X86
