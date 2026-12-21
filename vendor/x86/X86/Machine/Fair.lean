-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Wake

/-! Fairness is a premise on infinite runs; neither manual promises it. -/

@[expose] public section
namespace X86
variable {n : Nat}

/-! ## Which processors owe a step -/

def ProcessorEvent.executes : ProcessorEvent → Bool
  | .speculative _ | .evict | .receive _ => false
  | .tau | .memory _ | .platform _ _ | .commit _ _ | .raise _ | .interrupt _ | .early _ =>
    true

def Status.runnable : Status → Bool
  | .running _ (.exit (.stuck _)) | .stopped _ => false
  | .running _ _ | .ready => true

/-- Between two computations, or with no promise of getting there: stuck, or faulting while it
delivers a fault. -/
def Status.atRest : Status → Bool
  | .ready | .stopped _ | .running _ (.exit (.stuck _))
  | .running (.exception _) (.exit (.raise _)) => true
  | .running _ _ => false

/-- The buffer without its non-temporal stores, which may stay until something waits for them. -/
def Memory.ordered {π : Type} (m : Memory π) (a : Agent π) : List BufferEntry :=
  (m.buffer.get a).filter fun e => !e.isWrite .nonTemporal

/-! ## Which interrupt is owed -/

/-- Fairness may demand that the event is taken. -/
def Processor.promises (c : Processor) : Accepted → Bool
  | .deliver (.external vector) => c.apic.promises vector
  | .diverted .interrupt => c.regs.interruptShadow == .none && c.maskedPending
  | .diverted .nmi => c.regs.interruptShadow == .none
  | .diverted .doorbell =>
    c.regs.virt.inSvmGuest || (c.regs.interruptShadow == .none && c.maskedPending)
  | .diverted .preemption => !c.regs.waitsDeeply
  | _ => true

/-- A promised interrupt can be taken now, under every profile. -/
def Processor.CanAccept (c : Processor) (e : Accepted) : Prop :=
  c.status.accepts e ∧ c.promises e ∧ ∃ a, Accept .strict c.regs c.apic e a

/-- The kinds of interrupt, most urgent first. Those that stay in a guest come after those that
its host may wait for, and a notification still precedes user interrupts. An exit may leave its
event pending, so it has a rank of its own. SDM 3A 7.9 and 9.4.2, 3C 28.2, APM 2 8.5. -/
def Accepted.rank : Accepted → Nat
  | .init | .ignoredInit => 0
  | .diverted .init => 1
  | .sipi _ | .diverted .sipi => 2
  | .diverted .preemption => 3
  | .deliver e => if e.isNmi then 4 else 6
  | .diverted .nmi => 5
  | .diverted .interrupt => 7
  | .diverted .virtualNmi => 8
  | .diverted .owed => 9
  | .diverted .doorbell => 10
  | .user | .diverted .user => 11

/-- `e` can be taken now, and nothing more urgent can. -/
def Processor.MostUrgent (c : Processor) (e : Accepted) : Prop :=
  c.CanAccept e ∧ ∀ other, c.CanAccept other → e.rank ≤ other.rank

/-- Some interrupt is most urgent, and all that are so are of this kind. -/
def Processor.MostUrgentIs (c : Processor) (kind : Accepted → Bool) : Prop :=
  (∃ e, c.MostUrgent e) ∧ ∀ e, c.MostUrgent e → kind e

/-- Processor `i`, in state `c`, takes an interrupt of this kind in its turn. -/
def Processor.Takes (c : Processor) (i : Fin n) (kind : Accepted → Bool) (l : Label n) : Prop :=
  ∃ e, kind e ∧ c.CanAccept e ∧ l = .processor i (.interrupt e)

/-! ## Fair runs -/

/-- `P` holds again and again. -/
def Often (P : Nat → Prop) : Prop := ∀ t, ∃ u, t ≤ u ∧ P u

/-- Processors that can run do run; `ordered` stores, messages, shootdowns, clocks and timers
advance; promised wake-ups and interrupts arrive. Stated for the machine states and labels of a
run, which may be a run of a larger system. -/
structure Fair (state : Nat → X86Machine n) (label : Nat → Label n) : Prop where
  executes : ∀ i, Often fun u =>
    ((state u).processors.get i).status.runnable = false ∨
      ∃ e, label u = .processor i e ∧ e.executes
  /-- The oldest `ordered` entry leaves, or there is none. -/
  drains : ∀ a, Often fun u => (state (u + 1)).mem.ordered a = ((state u).mem.ordered a).drop 1
  receives : ∀ i m, Often fun u =>
    ¬ (i, m) ∈ (state u).platform.inFlight ∨ label u = .processor i (.receive m)
  shootdowns : ∀ x, Often fun u => ¬ x ∈ (state u).platform.shootdowns ∨ label u = .shootdown x
  ticks : ∀ i, Often fun u => label u = .tick i
  timers : ∀ i which, Often fun u => label u = .timer i which
  wakesOnStore : ∀ t i, MonitorTriggered state label i t →
    ∃ u, t ≤ u ∧ ((state u).processors.get i).status.isWaiting = false
  wakesOnInterrupt : ∀ i, Often fun u => ((state u).processors.get i).wakeDue = false
  /-- A kind is taken if from some time on it is most urgent whenever the processor rests. -/
  interrupts : ∀ i kind, Often fun u =>
    (((state u).processors.get i).status.atRest ∧
      ¬ ((state u).processors.get i).MostUrgentIs kind) ∨
    ((state u).processors.get i).Takes i kind (label u)

end X86
