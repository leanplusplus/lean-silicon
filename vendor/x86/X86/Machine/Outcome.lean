-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Step

/-! Where a run has got to. `(x86 cfg).EndsIn s t .halted` says that some run from `s` reaches `t`,
where every processor has stopped, nothing under way can wake one, and no shootdown or processor's
store is pending. Even if devices then stay idle, accessed flags may be set, a store that a
device buffered may reach memory, and a processor may write memory that it leases or find it
changed. -/

@[expose] public section
namespace X86
variable {n : Nat}

inductive Outcome
  /-- A processor has not stopped or may wake, or its store or a shootdown is pending. A timer or a
  message on its way counts even if held off by its priority or an illegal vector. -/
  | running
  /-- Every processor has stopped, and only a device could wake one. -/
  | halted
  /-- As `halted`, and some processor stopped on a fault it could not deliver. -/
  | shutdown
  /-- Some processor has left what the model covers. -/
  | stuck (reason : Unmodelled)
  deriving DecidableEq

/-- An INIT, or an event for guest mode, can be taken. -/
def Processor.initOrDivertedReady (c : Processor) : Bool :=
  (c.regs.takes c.apic .init && c.apic.initPending) ||
    Arrival.all.any fun x => c.status.accepts (.diverted x) && c.regs.diverts c.apic x

/-- An NMI, INIT or event for guest mode can be taken. -/
def Processor.nmiOrInitReady (c : Processor) : Bool :=
  (c.regs.takesNmi c.apic && c.apic.nmiPending) || c.initOrDivertedReady

def Processor.interruptReady (c : Processor) : Bool :=
  c.regs.takesInterrupts c.apic && (c.apic.extIntPending.isSome || c.apic.raced ||
    c.apic.deliverable.any fun v => !c.regs.masks v)

/-- A wait may end at any time, so a waiting processor counts as running. -/
def Processor.outcome (c : Processor) : Outcome :=
  match c.status with
  | .running _ (.exit (.stuck reason)) => .stuck reason
  | .running _ _ | .ready | .stopped (.waiting _) => .running
  | .stopped .halted => if c.nmiOrInitReady || c.interruptReady then .running else .halted
  | .stopped .shutdown => if c.nmiOrInitReady then .running else .shutdown
  | .stopped .waitForSipi =>
    if c.initOrDivertedReady || (c.regs.takes c.apic .sipi && c.apic.sipiVector.isSome)
    then .running else .halted

/-- The outcome of two parts of a machine together. -/
def Outcome.join : Outcome → Outcome → Outcome
  | .stuck reason, _ | _, .stuck reason => .stuck reason
  | .running, _ | _, .running => .running
  | .shutdown, _ | _, .shutdown => .shutdown
  | .halted, .halted => .halted

/-- The signal would not wake a stopped processor. The error for an illegal vector might.
`ignoresTimer` covers what an expiry requests. -/
def Processor.ignores (c : Processor) : ApicSignal → Bool
  | .fixed vector _ =>
    legalVector vector && !(c.status.accepts (.deliver (.external vector)) &&
      (c.regs.takesInterrupts c.apic || c.regs.route c.apic.preemptionTimer .interrupt == .divert))
  | .timer => true
  | _ => false

def Processor.ignoresTimer (c : Processor) : Bool :=
  (c.apic.timer.silent || c.ignores (.fixed c.apic.timer.vector .edge)) &&
    c.apic.timerPending.all (fun vector => c.ignores (.fixed vector .edge)) &&
    [.stopped, .expired].contains c.apic.preemptionTimer

/-- Messages and timers are ignored, and no shootdown or processor's store is pending. -/
def Machine.quiescent (s : X86Machine n) : Bool :=
  s.platform.inFlight.all (fun x => (s.processors.get x.1).ignores x.2) &&
    s.platform.shootdowns.isEmpty &&
    (List.finRange n).all fun i => s.mem.drained (.processor i) && (s.processors.get i).ignoresTimer

def Machine.outcome (s : X86Machine n) : Outcome :=
  (List.finRange n).foldr (fun i rest => (s.processors.get i).outcome.join rest)
    (if s.quiescent then .halted else .running)

def Lts.EndsIn {L : Type} (S : Lts L (X86Machine n)) (s t : X86Machine n) (o : Outcome) : Prop :=
  S.Reachable s t ∧ t.outcome = o

/-- No processor is stuck. -/
def Machine.NotStuck {Mem : Type} (s : Machine n Mem) : Prop :=
  ∀ i reason, (s.processors.get i).outcome ≠ .stuck reason

/-- The machine never leaves what the model covers. It may still shut down. -/
def Lts.Defined {L Mem : Type} (S : Lts L (Machine n Mem)) (s : Machine n Mem) : Prop :=
  S.Always s Machine.NotStuck

end X86
