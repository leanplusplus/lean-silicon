-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Tso
public import X86.Proofs.Bytes

/-! A word-level machine with atomic updates, and its agreement with `Tso`. A locked sequence
happens at once when its read is made. -/

@[expose] public section
namespace X86.Words
variable {π : Type} [DecidableEq π]

/-- A `CellAccess` with its values as numbers. -/
inductive WordAccess
  | read (a v : Nat)
  | write (a v : Nat)
  | update (a old new : Nat)
  | fence

def WordAccess.toTso : WordAccess → List TsoEvent
  | .read a v => [.read a v]
  | .write a v => [.write a v]
  | .update a old new => [.lock, .read a old, .write a new, .unlock]
  | .fence => [.fence]

abbrev Write := Nat × Nat
abbrev Accesses (π : Type) := Agent π → List WordAccess

def put (mem : Nat → Nat) (w : Write) : Nat → Nat := fun x => if x == w.1 then w.2 else mem x
def flush (mem : Nat → Nat) (b : List Write) : Nat → Nat := b.foldl put mem
def upd {α : Type} (f : Agent π → α) (i : Agent π) (a : α) : Agent π → α :=
  fun j => if j = i then a else f j

abbrev Queues (π : Type) := Agent π → List Write

/-- The accesses take memory to `F` with empty buffers. -/
inductive Run (F : Nat → Nat) : (Nat → Nat) → Queues π → Accesses π → Prop
  | nil {q g} : (∀ i, q i = []) → (∀ i, g i = []) → Run F F q g
  | read {m q g i a r} : g i = .read a (flush m (q i) a) :: r → Run F m q (upd g i r) → Run F m q g
  | write {m q g i a v r} : g i = .write a v :: r →
      Run F m (upd q i (q i ++ [(a, v)])) (upd g i r) → Run F m q g
  | update {m q g i a v r} : g i = .update a (m a) v :: r → q i = [] →
      Run F (put m (a, v)) q (upd g i r) → Run F m q g
  | fence {m q g i r} : g i = .fence :: r → q i = [] → Run F m q (upd g i r) → Run F m q g
  | dequeue {m q g i x r} : q i = x :: r → Run F (put m x) (upd q i r) g → Run F m q g

theorem upd_self {α : Type} {f : Agent π → α} {i a} (h : f i = a) : upd f i a = f := by
  funext j; by_cases c : j = i <;> simp [upd, c, h]

theorem upd_upd {α : Type} (f : Agent π → α) (i a b) : upd (upd f i a) i b = upd f i b := by
  funext j; by_cases c : j = i <;> simp [upd, c]

theorem upd_cons {α : Type} (f : Agent π → List α) (i x l j) :
    upd f i (x :: l) j = if j = i then x :: upd f i l j else upd f i l j := by
  by_cases c : j = i <;> simp [upd, c]

theorem Run.drain {F m} {q : Queues π} {g} (i) (h : Run F (flush m (q i)) (upd q i []) g) :
    Run F m q g := by
  generalize e : q i = l at h
  induction l generalizing m q with
  | nil => simpa [flush, upd_self e] using h
  | cons x l ih => exact .dequeue e (ih (by simp [upd]) (by simpa [flush, upd_upd] using h))

theorem flush_lookup (m) (b : List Write) (a) : flush m b a = (b.reverse.lookup a).getD (m a) := by
  induction b generalizing m with
  | nil => rfl
  | cons w b ih =>
    have := ih (put m w)
    simp only [flush] at this
    simp only [flush, List.foldl_cons, this, List.reverse_cons, List.lookup_append]
    cases b.reverse.lookup a <;> cases c : a == w.1 <;> simp only [put, List.lookup, c] <;> rfl

theorem lookup_none {b : List Write} {a} : b.reverse.lookup a = none ↔ b.lookup a = none := by
  simp [List.lookup_eq_none_iff]

variable {F : Nat → Nat}

def Allows (F : Nat → Nat) (t : Tso π) (ev : Agent π → List TsoEvent) : Prop :=
  ∃ h u, Tso.lts.Trace t h u ∧ u.mem = F ∧ ∀ i, u.buffer.get i = [] ∧ eventsOf i h = ev i

theorem eventsOf_cons {α : Type} (i j : Agent π) (e : α) (h) :
    eventsOf j ((i, e) :: h) = if j = i then e :: eventsOf j h else eventsOf j h := by
  by_cases c : j = i
  · simp [eventsOf, c]
  · simp [eventsOf, c, Ne.symm c]

theorem Allows.event {t t' : Tso π} {i e ev ev'} (s : t.Step i (some e) t') (h : Allows F t' ev')
    (eq : ∀ j, ev j = if j = i then e :: ev' j else ev' j) : Allows F t ev := by
  obtain ⟨h, u, tr, hm, hh⟩ := h
  exact ⟨_, u, .event s tr, hm, fun j => by simp [eventsOf_cons, hh, eq]⟩

theorem Allows.silent {t t' : Tso π} {i ev} (s : Tso.Step t i none t') (h : Allows F t' ev) :
    Allows F t ev := h.imp fun _ x => x.imp fun _ x => ⟨.silent s x.1, x.2⟩

theorem readStep (t : Tso π) (i a) (u : t.unblocked i = true) :
    Tso.Step t i (some (.read a (flush t.mem (t.buffer.get i) a))) t := by
  rw [flush_lookup]
  cases h : (t.buffer.get i).reverse.lookup a
  · exact .readMemory u (lookup_none.1 h)
  · exact .readBuffer u h

def events (g : Accesses π) (i : Agent π) : List TsoEvent := (g i).flatMap WordAccess.toTso

theorem Allows.access {t t' : Tso π} {g : Accesses π} {i e x r} (s : t.Step i (some e) t')
    (hg : g i = x :: r) (one : x.toTso = [e]) (h : Allows F t' (events (upd g i r))) :
    Allows F t (events g) :=
  h.event s fun j => by by_cases c : j = i <;> simp [events, upd, c, hg, one]

theorem Run.toTso {m} {q : Queues π} {g} (h : Run F m q g) (b : Table (Agent π) (List Write))
    (hq : ∀ i, q i = b.get i) : Allows F ⟨m, b, none⟩ (events g) := by
  have set {q : Queues π} {b : Table (Agent π) (List Write)} (hq : ∀ i, q i = b.get i) (i l j) :
      upd q i l j = (b.set i l).get j := by simp [upd, Table.get_set', hq]
  induction h generalizing b with
  | nil e hg => exact ⟨[], _, .nil, rfl, fun i => ⟨hq i ▸ e i, by simp [eventsOf, events, hg]⟩⟩
  | read hg _ ih => exact (ih b hq).access (readStep _ _ _ rfl) (hq _ ▸ hg) rfl
  | write hg _ ih => exact (ih _ (hq _ ▸ set hq _ _)).access .write hg rfl
  | fence hg e _ ih => exact (ih b hq).access (.fence (hq _ ▸ e)) hg rfl
  | dequeue e _ ih => exact (ih _ (set hq _ _)).silent (.propagate rfl (hq _ ▸ e))
  | @update m q g i a v r hg e _ ih =>
    have hb : b.get i = [] := hq i ▸ e
    have own {m b} : Tso.unblocked ⟨m, b, some i⟩ i = true := by simp [Tso.unblocked]
    let E := events (upd g i r)
    refine .event (ev' := upd E i (.read a (m a) :: .write a v :: .unlock :: E i)) (i := i)
      (.lock rfl) ?_ fun j => by
        by_cases c : j = i <;> simp [E, events, upd, c, hg, WordAccess.toTso]
    refine .event (.readMemory own (by simp [hb])) ?_ (upd_cons E i _ _)
    refine .event .write ?_ (upd_cons E i _ _)
    refine .silent (.propagate (a := a) (v := v) (rest := []) own (by simp [Table.get_set', hb])) ?_
    refine .event (ev' := E) (i := i) (.unlock rfl (by simp [Table.get_set'])) ?_
      fun j => by by_cases c : j = i <;> simp [upd, c]
    exact ih _ fun j => by by_cases c : j = i <;> simp [Table.get_set', c, hq j, e]

/-- How far the lock holder has got, as its remaining events, program and unissued write. -/
inductive Phase : List TsoEvent → List WordAccess → List Write → Prop
  | locked {a o v r} : Phase (.read a o :: .write a v :: .unlock :: r.flatMap WordAccess.toTso)
      (.update a o v :: r) []
  | read {a v r} : Phase (.write a v :: .unlock :: r.flatMap WordAccess.toTso) r [(a, v)]
  | written {r} : Phase (.unlock :: r.flatMap WordAccess.toTso) r []

structure Ahead (t : Tso π) (h : List (Agent π × TsoEvent)) (m : Nat → Nat) (q : Queues π)
    (g : Accesses π) : Prop where
  others : ∀ i, t.owner ≠ some i →
    q i = t.buffer.get i ∧ eventsOf i h = (g i).flatMap WordAccess.toTso
  free : t.owner = none → m = t.mem
  held : ∀ i, t.owner = some i →
    q i = [] ∧ ∃ x, Phase (eventsOf i h) (g i) x ∧ m = flush t.mem (t.buffer.get i ++ x)

/-- Agents other than `i` are unchanged. -/
def Frame (i : Agent π) (t t' : Tso π) (h h' : List (Agent π × TsoEvent)) (q q' : Queues π)
    (g g' : Accesses π) : Prop :=
  ∀ j, j ≠ i → t'.buffer.get j = t.buffer.get j ∧ eventsOf j h' = eventsOf j h ∧ q' j = q j ∧
    g' j = g j

namespace Ahead
variable {t t' : Tso π} {h h' m m' q q' g g'} {i : Agent π} (inv : Ahead t h m q g)
  (frame : Frame i t t' h h' q q' g g')
include inv frame

theorem other {j} (ne : j ≠ i) (o : t.owner ≠ some j) :
    q' j = t'.buffer.get j ∧ eventsOf j h' = (g' j).flatMap WordAccess.toTso := by
  obtain ⟨a, b, c, d⟩ := frame j ne
  rw [a, b, c, d]
  exact inv.others j o

/-- A step that leaves memory and the lock alone, by an agent without the lock. -/
theorem beside (o : t.owner ≠ some i) (owner : t'.owner = t.owner) (mem : t'.mem = t.mem)
    (own : q' i = t'.buffer.get i ∧ eventsOf i h' = (g' i).flatMap WordAccess.toTso) :
    Ahead t' h' m q' g' := by
  refine ⟨fun j oj => if c : j = i then c ▸ own else inv.other frame c (owner ▸ oj),
    fun f => mem ▸ inv.free (owner ▸ f), fun j oj => ?_⟩
  obtain ⟨a, b, c, d⟩ := frame j fun e => o (owner ▸ e ▸ oj)
  rw [a, b, c, d, mem]
  exact inv.held j (owner ▸ oj)

theorem unlocked (o : ∀ j, t.owner = some j → j = i) (owner : t'.owner = none) (mem : m' = t'.mem)
    (own : q' i = t'.buffer.get i ∧ eventsOf i h' = (g' i).flatMap WordAccess.toTso) :
    Ahead t' h' m' q' g' :=
  ⟨fun j _ => if c : j = i then c ▸ own else inv.other frame c fun e => c (o j e),
   fun _ => mem, fun _ oj => nomatch owner.symm.trans oj⟩

theorem locked (o : ∀ j, t.owner = some j → j = i) (owner : t'.owner = some i) (empty : q' i = [])
    {x} (phase : Phase (eventsOf i h') (g' i) x) (mem : m' = flush t'.mem (t'.buffer.get i ++ x)) :
    Ahead t' h' m' q' g' :=
  ⟨fun j oj => inv.other frame (fun c => oj (c ▸ owner)) fun e => oj (o j e ▸ owner),
   fun f => (nomatch owner.symm.trans f),
   fun _ oj => Option.some.inj (owner.symm.trans oj) ▸ ⟨empty, x, phase, mem⟩⟩

end Ahead

theorem head_toTso {e l} {g : List WordAccess} (h : e :: l = g.flatMap WordAccess.toTso) :
    ∃ x r, g = x :: r ∧ e :: l = x.toTso ++ r.flatMap WordAccess.toTso := by
  cases g
  · simp at h
  · exact ⟨_, _, rfl, h⟩

theorem ofTso {t u : Tso π} {h} (tr : Tso.lts.Trace t h u)
    (done : ∀ i, u.buffer.get i = []) {m q g} (inv : Ahead t h m q g) : Run u.mem m q g := by
  induction tr generalizing m q g with
  | @nil t =>
    have o : ∀ i, t.owner ≠ some i := fun i o => by obtain ⟨_, _, p, _⟩ := inv.held i o; cases p
    rw [inv.free (Option.eq_none_iff_forall_ne_some.2 o)]
    refine .nil (fun i => by simp [(inv.others i (o i)).1, done]) fun i => ?_
    have := (inv.others i (o i)).2
    cases e : g i with
    | nil => rfl
    | cons x r => cases x <;> simp [e, eventsOf, WordAccess.toTso] at this
  | @silent t _ _ i h s _ ih =>
    replace ih := @ih done
    cases s with
    | @propagate a v rest u hb =>
      have only : ∀ j, t.owner = some j → j = i := fun j o => by simpa [Tso.unblocked, o] using u
      cases o : t.owner with
      | none =>
        have ⟨hq, hev⟩ := inv.others i (o ▸ nofun)
        refine .dequeue (i := i) (hq.trans hb)
          (ih (inv.unlocked (fun j c => by simp [upd, Table.get_set', c]) only o
            (by rw [inv.free o]; rfl) ⟨by simp [upd, Table.get_set'], hev⟩))
      | some k =>
        obtain rfl := only k o
        obtain ⟨e, x, p, hm⟩ := inv.held k o
        exact ih (inv.locked (fun j c => by simp [Table.get_set', c]) only o e p
          (by rw [hm, hb, Table.get_set', if_pos rfl]; rfl))
  | @event t t' _ i e h s _ ih =>
    replace ih := @ih done
    have rd : ∀ a v, e = .read a v →
        t' = t ∧ t.unblocked i = true ∧ v = flush t.mem (t.buffer.get i) a := by
      rintro a v rfl
      cases s with
      | readMemory u l => exact ⟨rfl, u, by simp [flush_lookup, lookup_none.2 l]⟩
      | readBuffer u l => exact ⟨rfl, u, by simp [flush_lookup, l]⟩
    by_cases o : t.owner = some i
    · have only : ∀ j, t.owner = some j → j = i := fun j oj => Option.some.inj (oj.symm.trans o)
      obtain ⟨e0, x, p, hm⟩ := inv.held i o
      simp only [eventsOf_cons, if_true] at p
      generalize hev : eventsOf i h = ev at p
      generalize hg : g i = gi at p
      cases p with
      | @locked a old v r =>
        obtain ⟨rfl, _, rfl⟩ := rd _ _ rfl
        simp only [List.append_nil] at hm
        exact .update (hm ▸ hg) e0 (ih (inv.locked (fun j c => by simp [upd, eventsOf_cons, c])
          only o e0 (x := [(a, v)]) (by simpa [hev, upd] using Phase.read) (by simp [hm, flush])))
      | read =>
        cases s
        exact ih (inv.locked (fun j c => by simp [eventsOf_cons, Table.get_set', c]) only o e0
          (by rw [hev, hg]; exact .written) (by simpa [Table.get_set'] using hm))
      | written =>
        cases s with
        | unlock _ hb =>
          exact ih (inv.unlocked (fun j c => by simp [eventsOf_cons, c]) only rfl
            (by simpa [hb, flush] using hm) ⟨by simp [e0, hb], hg ▸ hev⟩)
    · obtain ⟨hq, hev⟩ := inv.others i o
      simp only [eventsOf_cons, if_true] at hev
      obtain ⟨x, r, hg, hx⟩ := head_toTso hev
      have still (hx : eventsOf i h = r.flatMap WordAccess.toTso) : Ahead t h m q (upd g i r) :=
        inv.beside (fun j c => by simp [upd, eventsOf_cons, c]) o rfl rfl ⟨hq, by simp [upd, hx]⟩
      cases x <;> simp only [WordAccess.toTso, List.cons_append, List.nil_append,
        List.cons.injEq] at hx <;> obtain ⟨rfl, hx⟩ := hx
      · obtain ⟨rfl, u, rfl⟩ := rd _ _ rfl
        have : t'.owner = none := by cases c : t'.owner <;> simp_all [Tso.unblocked]
        exact .read (hq ▸ inv.free this ▸ hg) (ih (still hx))
      · cases s
        exact .write hg (ih (inv.beside (fun j c => by simp [upd, eventsOf_cons, Table.get_set', c])
          o rfl rfl (by simp [upd, Table.get_set', hq, hx])))
      · cases s with
        | lock f =>
          exact .drain i (ih (inv.locked (fun j c => by simp [upd, eventsOf_cons, c]) (f ▸ nofun)
            rfl (by simp [upd]) (hx ▸ hg ▸ Phase.locked) (by simp [hq, inv.free f])))
      · cases s with
        | fence hb => exact .fence hg (hq.trans hb) (ih (still hx))

end X86.Words
