-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Request
public import X86.Machine.Mmu

/-! A processor may run later instructions while an access waits for its page walk. That shows
only if an entry on the path changes meanwhile. Here the processor watches one such entry and
reads bytes ahead; once the entry has changed, fetches and loads may take those bytes in order.
So loads keep their order, except that they may miss flags that walks set during the watch. -/

@[expose] public section
namespace X86

/-- Bytes read before the request for them. -/
structure EarlyRead where
  /-- `none` for a structure that controls a guest, whose address `la` is physical. -/
  walks : Option WalkPair
  la : Bits 64
  /-- They have passed a user access, so they may no longer serve a supervisor access, unless it is
  `implicit`. -/
  user : Bool
  /-- The present instruction has translated an access that they may serve. -/
  claimed : Bool
  /-- They were fetched, not loaded. -/
  code : Bool
  bytes : Bytes

/-- One watched page entry, and what was read while watching it. -/
structure ReadAhead where
  /-- The address of the watched entry. -/
  entry : PAddr
  /-- The values seen in it. -/
  (first last : PageEntry)
  /-- The bytes in which walks have since set flags, newest first. -/
  marked : List ByteUpdate
  /-- Oldest first. -/
  reads : List EarlyRead

/-- The access is in the same page and could use the same walks. If it also stores, the bytes start
within its first 16 bytes. If it is a fetch, they start in the same aligned 8 bytes. -/
def EarlyRead.serves (x : EarlyRead) (r : Paging) (la : Bits 64) (acc : Access) : Bool :=
  x.la >>> 12 == la >>> 12 && x.walks.any (·.permits r acc)
    && (acc.isUser || acc.privilege == .implicit || !x.user)
    && (!acc.stores || Bits.ult (x.la - la) 16#64) && (!acc.isFetch || x.la >>> 3 == la >>> 3)

def EarlyRead.claim (x : EarlyRead) (r : Paging) (la : Bits 64) (acc : Access) : EarlyRead :=
  { x with
    user := x.user || acc.isUser, claimed := (x.claimed && !acc.isFetch) || x.serves r la acc }

def EarlyRead.claimControl (x : EarlyRead) (a : PAddr) : EarlyRead :=
  { x with claimed := x.claimed || (x.walks.isNone && x.la.toNat == a) }

def EarlyRead.forward (x : EarlyRead) (stored : Bytes) : EarlyRead :=
  { x with bytes := x.bytes.map fun y => (y.1, byteAfter y.1 y.2 stored) }

def Bytes.from (a : PAddr) (values : List Byte) : Bytes := (List.range' a values.length).zip values

/-- A byte that still holds what a walk wrote goes back to what the walk found. -/
def Bytes.unmark (bytes : Bytes) (missed : List ByteUpdate) : Bytes :=
  bytes.map fun y =>
    (y.1, (missed.filter (·.addr == y.1)).foldl (fun b z => if b == z.new then z.old else b) y.2)

def Bytes.read (bytes : Bytes) : (code : Bool) → MemEvent
  | true => .fetch (Bytes.loc bytes.reverse) (some (bytes.reverse.map (·.2)))
  | false => .load bytes

/-- Where bytes at `la` may be read. -/
def Mmu.sources (m : Mmu) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) :
    List (Option WalkPair × PAddr) :=
  (m.targets isRam r la).map (fun x => (some x.1, x.2))
    ++ if r.inGuest && isRam la.toNat then [(none, la.toNat)] else []

namespace ReadAhead

/-- Look at the watched entry again, or start to watch another. -/
def see (entry : PAddr) (value : PageEntry) (old : Option ReadAhead) : ReadAhead :=
  match old.filter (·.entry == entry) with
  | some x => { x with last := value }
  | none => { entry := entry, first := value, last := value, marked := [], reads := [] }

def changed (x : ReadAhead) : Bool := x.first != x.last

/-- Drop what was read. Flags may still be missed. -/
abbrev unread (x : ReadAhead) : ReadAhead := { x with reads := [] }

/-- Forget the marks in bytes that the processor overwrites. -/
abbrev wrote (x : ReadAhead) (loc : Loc) : ReadAhead :=
  { x with marked := x.marked.filter (!loc.contains ·.addr) }

/-- What is left after an ordinary answer to a request. Nothing is left after a request that is not
listed, such as an empty load, or a translation that `marks` its page dirty. -/
def after (x : ReadAhead) (r : Paging) (marks : Bool) : Req → Option ReadAhead
  | .translate la acc =>
    if marks then none else some { x with reads := x.reads.map (·.claim r la acc) }
  | .store _ bytes => some { x.wrote bytes.loc with reads := x.reads.map (·.forward bytes) }
  | .rmw .lock loc _ => some (x.wrote loc).unread
  | .load (_ :: _) => some x.unread
  | .virt (.isRam a) => some { x with reads := x.reads.map (·.claimControl a) }
  | .readApic | .writeApic _ | .platform (.ipi _) | .platform (.eoi _) => some x
  | .any _ | .choice _ | .persist _ | .fence .lfence | .fence .discardPrefetch
  | .fence .discardRewritten => some x
  | .fence (.buffered .sfence) | .fence (.buffered .endString) => some x
  | .platform .clock | .platform .random | .platform (.invlpgb _) => some x
  | .platform (.readMsr _) | .platform (.writeMsr _ _) | .changeTlb _ | .virt _ => some x
  | _ => none

/-- The oldest bytes, if they may serve `loc`. -/
def oldest (x : ReadAhead) (code : Bool) (loc : Loc) : Option (List Byte) :=
  (x.reads[0]?.filter fun y => x.changed && y.claimed && y.code == code && y.bytes.loc == loc).map
    (·.bytes.map (·.2))

/-- The answer, and the access that it replaces. A fetch lists its last byte first. -/
def answer (x : ReadAhead) : (q : Req) → Option (q.Ans × MemEvent)
  | .fetch loc => (x.oldest (code := true) loc.reverse).map fun bytes =>
    (some bytes.reverse, .fetch loc (some bytes.reverse))
  | .load loc => (x.oldest (code := false) loc).map fun bytes =>
    let v := Bits.ofBytes (8 * loc.length) bytes
    (v, .load (loc.place v))
  | _ => none

def pop (x : ReadAhead) : ReadAhead := { x with reads := x.reads.drop 1 }

/-- Add a read, which misses the newest `missed` marks. -/
def push (x : ReadAhead) (y : EarlyRead) (missed : Nat) : ReadAhead :=
  { x with reads := x.reads ++ [{ y with bytes := y.bytes.unmark (x.marked.take missed) }] }

/-- Note the flags that a walk sets. -/
def note (x : ReadAhead) : MemEvent → ReadAhead
  | .walkUpdate changes => { x with marked := changes.filter (fun y => y.new != y.old) ++ x.marked }
  | _ => x

variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (waiting : Bits 64)
    (acc : Access) (m : Mmu) (old : Option ReadAhead) in
/-- Steps taken while an access to `waiting` has no translation yet. -/
inductive Step : MemEvent → Mmu → ReadAhead → Prop
  /-- Look at an entry on the path of the waiting access. -/
  | watch (a : PAddr) (level : PageLevel) (e : PageEntry)
      (next : (a, level) ∈ m.entries cpu r waiting acc) :
      Step (Tlb.read (faults := false) (List.range' a level.entryBytes) e) m
        (see a (e.trim level) old)
  /-- Walk for any address. -/
  | fill (x : ReadAhead) (e : MemEvent) (m' : Mmu)
      (watching : old = some x) (fill : m.Fill p cpu r e m') :
      Step e m' (x.note e)
  /-- Set a dirty flag in the second table for the waiting access. -/
  | dirty (x : ReadAhead) (e : MemEvent) (m' : Mmu)
      (watching : old = some x) (marked : m.SetDirty p cpu r (.linear waiting acc) true e m') :
      Step e m' (x.note e)
  | read (x : ReadAhead) (w : Option WalkPair) (la : Bits 64) (a : PAddr) (values : List Byte)
      (missed : Nat) (code : Bool) (watching : old = some x)
      (target : (w, a) ∈ m.sources isRam r la)
      (inPage : !values.isEmpty && la.toNat % pageBytes + values.length ≤ᵇ pageBytes) :
      Step ((Bytes.from a values).read code) m
        (x.push
          { walks := w, la := la, user := false, claimed := false, code := code
            bytes := .from a values } missed)

end ReadAhead
end X86
