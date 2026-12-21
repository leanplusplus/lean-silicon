-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Processor

/-! State outside processors and memory: model-specific registers (MSRs), which processors may
share, a clock per processor, and interrupt messages and TLB shootdowns on their way. Port input and
output are left open for devices. -/

@[expose] public section
namespace X86

/-- The unit that holds a copy of a model-specific register. -/
inductive MsrOwner (n : Nat)
  | processor (i : Fin n)
  | core (k : Nat)
  | socket (k : Nat)
  deriving DecidableEq, Hashable

structure PendingShootdown (n : Nat) where
  (issuer target : Fin n)
  request : TlbFlush
  /-- Only stale pages are left to drop. -/
  expired : Bool

/-- What lets the shootdown pass the buffered stores of processor `i`. -/
def PendingShootdown.passing {n : Nat} (x : PendingShootdown n) (i : Fin n) : Choice :=
  if i == x.issuer then .invlpgbPassesIssuer else .invlpgbPassesTarget

structure Platform (n : Nat) where
  msr : Table (MsrOwner n) (Table (Bits 32) (Bits 64))
  time : Table (Fin n) Nat
  /-- Signals on their way, with their targets, oldest first. -/
  inFlight : List (Fin n × ApicSignal)
  shootdowns : List (PendingShootdown n)

namespace Platform
variable {n : Nat} (cfg : Config n) (s : Platform n)

def owner (i : Fin n) : MsrScope → MsrOwner n
  | .processor => .processor i
  | .core => .core (cfg.topology.core i)
  | .socket => .socket (cfg.topology.socket (cfg.topology.core i))

def getMsr (i : Fin n) (index : Bits 32) : Option (Bits 64) :=
  (cfg.msrScope index).map fun scope => (s.msr.get (owner cfg i scope)).get index

def setMsr (i : Fin n) (index : Bits 32) (v : Bits 64) : Platform n :=
  match cfg.msrScope index with
  | some scope =>
    let h := owner cfg i scope
    { s with msr := s.msr.set h ((s.msr.get h).set index v) }
  | none => s

def targets (m : ApicMessage) : List (Fin n × ApicSignal) :=
  ((List.finRange n).filter fun i => m.dest.includes (cfg.cpu i).apicId).map fun i => (i, m.signal)

def post (signals : List (Fin n × ApicSignal)) : Platform n :=
  { s with inFlight := s.inFlight ++ signals }

/-- Whether `m` may reach processor `i` ahead of the signals sent `before` it. INIT may always
pass a startup signal. -/
def mayArrive (before : List (Fin n × ApicSignal)) (i : Fin n) (m : ApicSignal) : Bool :=
  cfg.profile.allows .startupUnordered || !m.boots ||
    before.all fun x => x.1 != i || (m == .init && x.2.boots)

def startShootdown (i : Fin n) (f : TlbFlush) : Platform n :=
  { s with
    shootdowns := s.shootdowns ++ (List.finRange n).map fun j =>
      { issuer := i, target := j, request := f, expired := false } }

def shootdownPending (i : Fin n) : Bool := s.shootdowns.any (·.issuer == i)

def tick (i : Fin n) : Platform n := { s with time := s.time.set i (s.time.get i + 1) }

end Platform
end X86
