-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestPaging

/-! The translations that a processor caches. The rules are those of `Tlb` outside guests, and of
`GuestTlb` inside them and for physical addresses. -/

@[expose] public section
namespace X86

/-- The host's walks change under a guest only by a flush that names them. -/
def Tlb.changeHost (t : Tlb) (r : Paging) (v : TlbOp) : Tlb :=
  match v, r.space with
  | .flush f, some s => if f.asids.has 0#32 then t.change (s.host.view r) v else t
  | .flush f, none => if f.asids.has 0#32 then t.change r v else t
  | _, some _ => t
  | _, none => t.change r v

def TlbFlush.dropsHost (f : TlbFlush) (r : Paging) (w : Walk) : Bool :=
  (Tlb.changeHost [w] r (.flush f)).isEmpty

structure Mmu where
  tlb : Tlb
  guestTlb : GuestTlb

namespace Mmu
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (m : Mmu)

def empty : Mmu := ⟨[], .empty⟩

def change (v : TlbOp) : Mmu := ⟨m.tlb.changeHost r v, m.guestTlb.change r v⟩

/-- Nothing that `f` names is held. -/
def spared (f : TlbFlush) : Bool :=
  !m.tlb.any (f.dropsHost r)
    && m.guestTlb.linear.all (fun x => !x.1.drops x.2 r (.flush f))
    && m.guestTlb.nested.all fun w => !w.droppedBy (.flush f)

/-- Carry out `f`, but keep the pages of linear addresses, marked stale. -/
def expire (f : TlbFlush) : Mmu :=
  let rest := m.change r (.flush f)
  let host := m.tlb.filter (f.dropsHost r)
  let guest := m.guestTlb.linear.filter fun x => x.1.drops x.2 r (.flush f)
  { rest with
    tlb := rest.tlb ++ host.filterMap Walk.lingering
    guestTlb.linear := rest.guestTlb.linear ++ guest.filterMap fun x => x.2.lingering.map (x.1, ·) }

/-- Drop the stale pages that `f` names. -/
def sweep (f : TlbFlush) : Mmu :=
  { m with
    tlb := m.tlb.filter fun w => !(w.stale && f.dropsHost r w)
    guestTlb.linear :=
      m.guestTlb.linear.filter fun x => !(x.2.stale && x.1.drops x.2 r (.flush f)) }

def stale : Mmu :=
  ⟨m.tlb.filter (·.stale), { GuestTlb.empty with linear := m.guestTlb.linear.filter (·.2.stale) }⟩

inductive Translate : Lookup → Option MemEvent → Translation → Mmu → Prop
  | host {la : Bits 64} {acc : Access} {e : Option MemEvent} {a : Translation} {t : Tlb}
      (answer : Tlb.Translate p cpu isRam r la acc m.tlb e a t) (outside : r.inGuest = false) :
      Translate (.linear la acc) e a { m with tlb := t }
  | guest {q : Lookup} {e : Option MemEvent} {a : Translation} {g : GuestTlb}
      (answer : GuestTlb.Translate p cpu isRam r m.guestTlb q e a g)
      (inside : r.inGuest || q.linear?.isNone) : Translate q e a { m with guestTlb := g }

inductive Fill (e : MemEvent) : Mmu → Prop
  | host {t : Tlb} (fill : Tlb.Fill p cpu r m.tlb e t) (outside : r.inGuest = false) :
      Fill e { m with tlb := t }
  | guest {g : GuestTlb} (fill : GuestTlb.Fill p cpu r m.guestTlb e g) (inside : r.inGuest) :
      Fill e { m with guestTlb := g }

/-- Dirty flags set while a write waits for its translation, in the second table if `nested`. -/
inductive SetDirty : Lookup → (nested : Bool) → MemEvent → Mmu → Prop
  | host {la : Bits 64} {acc : Access} {e : MemEvent} {t : Tlb}
      (marked : Tlb.SetDirty p cpu r la acc m.tlb e t) (outside : r.inGuest = false) :
      SetDirty (.linear la acc) false e { m with tlb := t }
  | guest {q : Lookup} {nested : Bool} {e : MemEvent} {g : GuestTlb}
      (marked : GuestTlb.SetDirty p cpu r m.guestTlb q nested e g) (inside : r.inGuest) :
      SetDirty q nested e { m with guestTlb := g }

inductive Evict : Mmu → Prop
  | host (before after : Tlb) (w : Walk) (held : m.tlb = before ++ w :: after) :
      Evict { m with tlb := before ++ after }
  | linear (k : Nat) (held : k < m.guestTlb.linear.length) :
      Evict { m with guestTlb.linear := m.guestTlb.linear.eraseIdx k }
  | nested (k : Nat) (held : k < m.guestTlb.nested.length) :
      Evict { m with guestTlb.nested := m.guestTlb.nested.eraseIdx k }

def executable (a : PAddr) : Bool :=
  if r.inGuest then m.guestTlb.executable isRam r a else m.tlb.executable isRam r a

/-- Under `patchUndefined` only serializing makes another's code safe to run. SDM 3A 11.1.3. -/
def mayHoldCode (a : PAddr) : Bool :=
  (p.allows .patchUndefined && isRam a) || m.executable isRam r a

def entries (la : Bits 64) (acc : Access) : List (PAddr × PageLevel) :=
  if r.inGuest then m.guestTlb.entries cpu r la acc else m.tlb.entries r la

def targets (la : Bits 64) : List (WalkPair × PAddr) :=
  let plain := (m.tlb.targets r la).map fun x => (WalkPair.mk (some x.1) none, x.2)
  (if r.inGuest then m.guestTlb.targets r la else plain).filter fun x => isRam x.2

end Mmu
end X86
