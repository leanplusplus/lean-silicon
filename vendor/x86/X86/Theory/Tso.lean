-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Ex86

/-! The x86-TSO storage machine as Sewell et al. give it (CACM 2010), and the accesses it covers.
Its locations are numbered; `Cells` says which bytes of memory make up each. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π]

inductive TsoEvent
  | read (a v : Nat)
  | write (a v : Nat)
  | fence
  | lock
  | unlock

structure Tso (π : Type) where
  mem : Nat → Nat
  /-- Oldest write first. -/
  buffer : Table (Agent π) (List (Nat × Nat))
  owner : Option (Agent π)

namespace Tso

def unblocked (s : Tso π) (i : Agent π) : Bool := s.owner.all (· == i)

inductive Step (s : Tso π) (i : Agent π) : Option TsoEvent → Tso π → Prop
  | readMemory {a : Nat} (free : s.unblocked i)
      (unbuffered : (s.buffer.get i).lookup a = none) : Step s i (some (.read a (s.mem a))) s
  | readBuffer {a v : Nat} (free : s.unblocked i)
      (newest : (s.buffer.get i).reverse.lookup a = some v) : Step s i (some (.read a v)) s
  | write {a v : Nat} :
      Step s i (some (.write a v)) { s with buffer := s.buffer.set i (s.buffer.get i ++ [(a, v)]) }
  | propagate {a v : Nat} {rest : List (Nat × Nat)} (free : s.unblocked i)
      (oldest : s.buffer.get i = (a, v) :: rest) :
      Step s i none
        { s with mem := fun x => if x == a then v else s.mem x, buffer := s.buffer.set i rest }
  | fence (empty : s.buffer.get i = []) : Step s i (some .fence) s
  | lock (free : s.owner = none) : Step s i (some .lock) { s with owner := some i }
  | unlock (held : s.owner = some i) (empty : s.buffer.get i = []) :
      Step s i (some .unlock) { s with owner := none }

def lts : Lts (Agent π × Option TsoEvent) (Tso π)
  | s, (i, e) => s.Step i e

end Tso

/-- The bytes of each location. Sizes may differ. -/
abbrev Cells := List Loc

def distinct : Loc → Bool
  | [] => true
  | a :: rest => !rest.contains a && distinct rest

/-- No byte appears twice. -/
def Cells.disjoint (cells : Cells) : Bool := distinct cells.flatten

/-- Locations past the end have no bytes and hold 0. -/
abbrev Cells.loc (cells : Cells) (a : Nat) : Loc := cells.getD a []

def Cells.values (cells : Cells) (contents : Contents) (a : Nat) : Nat :=
  (contents.read (8 * (cells.loc a).length) (cells.loc a)).toNat

/-- A plain or locked access to one whole cell, or a fence. -/
inductive CellAccess (cells : Cells)
  | read (a : Nat) (v : (cells.loc a).Value)
  | write (a : Nat) (v : (cells.loc a).Value)
  | rmw (a : Nat) (old new : (cells.loc a).Value)
  | fence
  | drain

variable {cells : Cells}

def CellAccess.toMemory : CellAccess cells → MemEvent
  | .read a v => .load ((cells.loc a).place v)
  | .write a v => .store .plain ((cells.loc a).place v)
  | .rmw a old new => .rmw .lock ((cells.loc a).change old new)
  | .fence => .fence (.buffered .mfence)
  | .drain => .fence .drain

def CellAccess.toTso : CellAccess cells → List TsoEvent
  | .read a v => [.read a v.toNat]
  | .write a v => [.write a v.toNat]
  | .rmw a old new => [.lock, .read a old.toNat, .write a new.toNat, .unlock]
  | .fence | .drain => [.fence]

/-- The weaker fences, and weaker stores of no bytes, which this machine lacks. -/
def MemEvent.idle : MemEvent → Bool
  | .fence (.buffered .sfence) | .fence (.buffered .endString) | .fence .lfence => true
  | .store .nonTemporal [] | .store .string [] => true
  | .load _ | .store _ _ | .rmw _ _ | .fence _ | .fetch _ _ | .prefetch _
  | .walkRead _ _ | .walkUpdate _ => false

/-- Each agent's events in `h` but the `idle` ones, with values read, are those in `accesses`. -/
def Performs (h : List (Agent π × MemEvent)) (accesses : Agent π → List (CellAccess cells)) :
    Prop :=
  ∀ i, (eventsOf i h).filter (!·.idle) = (accesses i).map CellAccess.toMemory

/-- The machine can make these accesses, taking memory from `initial` to `final`. -/
def TsoAllows (initial final : Nat → Nat) (accesses : Agent π → List (CellAccess cells)) :
    Prop :=
  ∃ h t, Tso.lts.Trace { mem := initial, buffer := Table.const [], owner := none } h t ∧
    t.mem = final ∧
    ∀ i, t.buffer.get i = [] ∧ eventsOf i h = (accesses i).flatMap CellAccess.toTso

end X86
