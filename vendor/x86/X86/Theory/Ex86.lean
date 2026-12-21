-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory

/-! The reference: x86-TSO (Sewell et al., CACM 2010) with non-temporal stores and SFENCE, as in the
storage machine of Ex86 (Raad et al., POPL 2022, Fig. 9) on write-back memory, where a locked
instruction is one step. Unlike the papers, a location is a byte and one access may name several,
there are no cache flushes, and there are string stores, which follow the profile (SDM 3A 11.2.4.1).
Events and contents are those of `Memory`. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π] (p : Profile)

inductive Ex86Entry
  | write (bytes : Bytes)
  | nonTemporal (bytes : Bytes)
  | string (bytes : Bytes)
  | sfence
  | endString

def Ex86Entry.bytes : Ex86Entry → Bytes
  | .write bytes | .nonTemporal bytes | .string bytes => bytes
  | .sfence | .endString => []

/-- `young` may leave the buffer before `old`. -/
def Ex86Entry.passes : (young old : Ex86Entry) → Bool
  | .sfence, _ | _, .sfence => false
  | .nonTemporal x, y => !overlap x.loc y.bytes.loc
  | x, .nonTemporal y => !overlap x.bytes.loc y.loc
  | .string x, .string y => p.allows .stringStoresReorder && !overlap x.loc y.loc
  | .write _, _ | _, .write _ | .endString, _ | _, .endString => false

/-- The event that puts an entry in the buffer. -/
def Ex86Entry.event : Ex86Entry → MemEvent
  | .write bytes => .store .plain bytes
  | .nonTemporal bytes => .store .nonTemporal bytes
  | .string bytes => .store .string bytes
  | .sfence => .fence (.buffered .sfence)
  | .endString => .fence (.buffered .endString)

structure Ex86 (π : Type) where
  contents : Contents
  /-- Oldest entry first. -/
  buffer : Table (Agent π) (List Ex86Entry)

namespace Ex86
variable (s : Ex86 π) (i : Agent π)

def idle (mem : Contents) : Ex86 π := { contents := mem, buffer := Table.const [] }

inductive Serve : MemEvent → Ex86 π → Prop
  | load (bytes : Bytes)
      (current : (s.contents.write ((s.buffer.get i).flatMap Ex86Entry.bytes)).holds bytes) :
      Serve (.load bytes) s
  | enqueue (x : Ex86Entry) :
      Serve x.event { s with buffer := s.buffer.set i (s.buffer.get i ++ [x]) }
  | rmw (changes : List ByteUpdate) (empty : s.buffer.get i = [])
      (current : s.contents.holds (oldBytes changes)) :
      Serve (.rmw .lock changes) { s with contents := s.contents.write (newBytes changes) }
  | mfence (empty : s.buffer.get i = []) : Serve (.fence (.buffered .mfence)) s
  | drain (empty : s.buffer.get i = []) : Serve (.fence .drain) s
  | lfence : Serve (.fence .lfence) s

inductive Internal : Ex86 π → Prop
  | propagate (older : List Ex86Entry) (x : Ex86Entry) (newer : List Ex86Entry)
      (held : s.buffer.get i = older ++ x :: newer) (ready : older.all (x.passes p)) :
      Internal { contents := s.contents.write x.bytes, buffer := s.buffer.set i (older ++ newer) }
  /-- A string store is written and stays in the buffer, to be written again. -/
  | repeatStore (older : List Ex86Entry) (bytes : Bytes) (newer : List Ex86Entry)
      (held : s.buffer.get i = older ++ .string bytes :: newer)
      (ready : older.all (Ex86Entry.passes p (.string bytes)))
      (allowed : p.allows .repeatedStores) : Internal { s with contents := s.contents.write bytes }

end Ex86

def ex86Memory (p : Profile) : MemorySystem π (Ex86 π)
  | s, (i, some e) => s.Serve i e
  | s, (i, none) => s.Internal p i

/-- The event that buffered an entry. -/
def BufferEntry.event : BufferEntry → MemEvent
  | .write kind bytes => .store kind bytes
  | .fence m => .fence (.buffered m)

def Memory.buffered (m : Memory π) (i : Agent π) : List MemEvent :=
  (m.buffer.get i).map BufferEntry.event

/-- The same contents, and the same stores and fences waiting. -/
def Memory.Mirrors (m : Memory π) (s : Ex86 π) : Prop :=
  m.contents = s.contents ∧ ∀ i, m.buffered i = (s.buffer.get i).map Ex86Entry.event

/-! ## Comparing a run with the reference on the bytes in `shared` -/

/-- An event that the reference knows, cut down to the shared bytes. -/
def MemEvent.within (shared : PAddr → Bool) : MemEvent → Option MemEvent
  | .load bytes => some (.load (bytes.filter (shared ·.1)))
  | .fence .discardPrefetch | .fence .discardRewritten => none
  | .store kind bytes => some (.store kind (bytes.filter (shared ·.1)))
  | .rmw .lock changes => some (.rmw .lock (changes.filter (shared ·.addr)))
  | .fence f => some (.fence f)
  | .rmw .implicit _ | .fetch _ _ | .prefetch _ | .walkRead _ _ | .walkUpdate _ => none

/-- What is written in a way that the reference does not know. -/
def MemEvent.foreign : MemEvent → Bytes
  | .rmw .implicit changes | .walkUpdate changes => newBytes changes
  | .load _ | .store _ _ | .rmw .lock _ | .fence _ | .fetch _ _ | .prefetch _
  | .walkRead _ _ => []

def Bytes.outside (shared : PAddr → Bool) (bytes : Bytes) : Bool := !bytes.loc.any shared

/-- The event takes effect at once, and does not join a buffer. -/
def MemEvent.immediate : MemEvent → Bool
  | .store _ _ | .fence (.buffered _) => false
  | .load _ | .rmw _ _ | .fence _ | .fetch _ _ | .prefetch _ | .walkRead _ _
  | .walkUpdate _ => true

def eventsOf {α : Type} (i : Agent π) (h : List (Agent π × α)) : List α :=
  (h.filter (·.1 == i)).map (·.2)

/-- Both hold the same shared bytes, and what memory has buffered for them is the reference's buffer
followed by `owed`, which it has not yet served. An idle reference may owe everything. -/
def Ex86.Trails (s : Ex86 π) (shared : PAddr → Bool) (m : Memory π)
    (owed : Agent π → List MemEvent) : Prop :=
  (∀ a, shared a → s.contents.get a = m.contents.get a) ∧
    ∀ i, (s.buffer.get i).map Ex86Entry.event ++ owed i = (m.buffered i).filterMap (·.within shared)

/-- From any state that trails `initial`, the reference serves what `h` does to the shared bytes,
except what is `late`, and then trails `final`. Each agent's events keep their order, after those
owed, and so do the `immediate` events of all agents. -/
def Ex86Follows (shared : PAddr → Bool) (initial final : Memory π)
    (h : List (Agent π × MemEvent)) : Prop :=
  let seen := h.filterMap fun x => (x.2.within shared).map fun e => (x.1, e)
  ∀ (s : Ex86 π) (owed : Agent π → List MemEvent), s.Trails shared initial owed →
    ∃ k last late, (ex86Memory p).Trace s k last ∧ last.Trails shared final late ∧
      (∀ i, eventsOf i k ++ late i = owed i ++ eventsOf i seen) ∧
      k.filter (·.2.immediate) = seen.filter (·.2.immediate)

end X86
