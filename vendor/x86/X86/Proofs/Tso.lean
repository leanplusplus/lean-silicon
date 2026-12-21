-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Words
public import X86.Theory.Theorems

/-! The reference, read cell by cell, is the machine of `Words`. -/

@[expose] public section
namespace X86
open Words
variable {π : Type} [DecidableEq π] {cells : Cells} {F : Nat → Nat} {p : Profile}

theorem distinct_iff {loc : Loc} : distinct loc = true ↔ loc.Nodup := by
  induction loc <;> simp_all [distinct]

theorem Cells.mem_flatten {a x} (h : x ∈ cells.loc a) : x ∈ cells.flatten := by
  induction cells generalizing a with
  | nil => cases h
  | cons c _ ih =>
    cases a
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (ih h)

theorem Cells.apart (d : cells.disjoint = true) (a) :
    (cells.loc a).Nodup ∧ ∀ b x, x ∈ cells.loc a → x ∈ cells.loc b → a = b := by
  induction cells generalizing a with
  | nil => exact ⟨.nil, nofun⟩
  | cons c cells ih =>
    obtain ⟨first, rest, both⟩ := List.nodup_append.1 (distinct_iff.1 d)
    replace ih := ih (distinct_iff.2 rest)
    cases a with
    | zero =>
      refine ⟨first, fun b x h k => ?_⟩
      cases b
      · rfl
      · exact absurd rfl (both x h x (mem_flatten (cells := cells) k))
    | succ a =>
      refine ⟨(ih a).1, fun b x h k => ?_⟩
      cases b
      · exact absurd rfl (both x k x (mem_flatten (cells := cells) h))
      · exact congrArg _ ((ih a).2 _ x h k)

theorem Cells.holds_iff {t : Contents} {a} {v : (cells.loc a).Value} :
    t.holds ((cells.loc a).place v) = true ↔ v.toNat = cells.values t a :=
  (Contents.holds_place rfl).trans BitVec.toNat_eq

theorem Cells.value_outside (t : Contents) {bytes : Bytes} {a}
    (h : ∀ x ∈ cells.loc a, x ∉ bytes.loc) : cells.values (t.write bytes) a = cells.values t a :=
  congrArg BitVec.toNat <| Contents.read_congr _ fun x hx => by
    rw [Contents.get_write, written_outside (h x hx)]

theorem Cells.values_write (d : cells.disjoint = true) (t : Contents) (a)
    (v : (cells.loc a).Value) :
    cells.values (t.write ((cells.loc a).place v)) = put (cells.values t) (a, v.toNat) := by
  funext b
  by_cases e : b = a
  · subst e
    simp only [put, values, t.read_write_place rfl (apart d b).1 v, beq_self_eq_true, if_true]
  · rw [value_outside t fun x hx hb => e ((apart d b).2 a x hx (by rwa [Loc.place_loc] at hb))]
    simp [put, e]

namespace Words

/-- A buffer and its word-level form. If `B`, it may also hold entries without bytes. -/
inductive Lines (cells : Cells) (B : Prop) : List Ex86Entry → List Write → Prop
  | nil : Lines cells B [] []
  | cons {l q} (a) (v : (cells.loc a).Value) : Lines cells B l q →
      Lines cells B (.write ((cells.loc a).place v) :: l) ((a, v.toNat) :: q)
  | other {e l q} : B → e.bytes = [] → Lines cells B l q → Lines cells B (e :: l) q

variable {B : Prop} {l : List Ex86Entry} {w : List Write}

theorem Lines.append {l' w'} (h : Lines cells B l w) (h' : Lines cells B l' w') :
    Lines cells B (l ++ l') (w ++ w') := by
  induction h with
  | nil => exact h'
  | cons a v _ ih => exact .cons a v ih
  | other b o _ ih => exact .other b o ih

theorem Lines.values (d : cells.disjoint = true) (h : Lines cells B l w) (t : Contents) :
    cells.values (t.write (l.flatMap Ex86Entry.bytes)) = flush (cells.values t) w := by
  induction h generalizing t with
  | nil => rfl
  | cons a v _ ih =>
    exact (congrArg _ List.foldl_append).trans ((ih _).trans (Cells.values_write d t a v ▸ rfl))
  | other _ o _ ih => rw [List.flatMap_cons, o]; exact ih t

/-- An entry that leaves has no bytes or is first in the word-level buffer. -/
theorem Lines.remove {older newer : List Ex86Entry} {e} (h : Lines cells B (older ++ e :: newer) w)
    (ready : older.all (e.passes p) = true) : (e.bytes = [] ∧ Lines cells B (older ++ newer) w) ∨
      ∃ a, ∃ v : (cells.loc a).Value, ∃ r, w = (a, v.toNat) :: r ∧
        e = .write ((cells.loc a).place v) ∧ Lines cells B (older ++ newer) r := by
  induction older generalizing w with
  | nil =>
    cases h with
    | cons a v h => exact .inr ⟨a, v, _, rfl, rfl, h⟩
    | other _ o h => exact .inl ⟨o, h⟩
  | cons o older ih =>
    have ⟨passes, rest⟩ := Bool.and_eq_true_iff.1 ready
    cases h with
    | cons a v h =>
      obtain ⟨o, h⟩ | ⟨_, _, _, _, x, _⟩ := ih h rest
      · exact .inl ⟨o, .cons a v h⟩
      · cases x ▸ passes
    | other b y h =>
      obtain ⟨o, h⟩ | ⟨_, _, _, e, x, h⟩ := ih h rest
      · exact .inl ⟨o, .other b y h⟩
      · exact .inr ⟨_, _, _, e, x, .other b y h⟩

abbrev Program (π : Type) (cells : Cells) := Agent π → List (CellAccess cells)

def word : CellAccess cells → WordAccess
  | .read a v => .read a v.toNat
  | .write a v => .write a v.toNat
  | .rmw a old new => .update a old.toNat new.toNat
  | .fence | .drain => .fence

def words (g : Program π cells) : Accesses π := fun i => (g i).map word

variable {g : Program π cells} {s t : Ex86 π} {q : Queues π} {i : Agent π} {e : MemEvent}
  {h : List (Agent π × MemEvent)}

theorem words_upd {r} : words (upd g i r) = upd (words g) i (r.map word) := by
  funext j
  by_cases c : j = i <;> simp [words, upd, c]

omit [DecidableEq π] in
theorem events_words : events (words g) i = (g i).flatMap CellAccess.toTso := by
  rw [events, words, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun x => by cases x <;> rfl)

def Queued (cells : Cells) (B : Prop) (b : Table (Agent π) (List Ex86Entry)) (q : Queues π) :
    Prop :=
  ∀ i, Lines cells B (b.get i) (q i)

theorem Queued.set {b} (h : Queued cells B b q) (x : Lines cells B l w) :
    Queued cells B (b.set i l) (upd q i w) := fun j => by
  by_cases c : j = i <;> simp [upd, Table.get_set', c, h j, x]

theorem Lines.empty (h : Lines cells B l w) (e : l = []) : w = [] := by
  cases h <;> first | rfl | cases e

theorem Lines.drained (h : Lines cells False l w) (e : w = []) : l = [] := by
  cases h <;> first | rfl | contradiction

/-- The word-level machine can run `g` from `s` and end with `F`. -/
def Runs (F : Nat → Nat) (g : Program π cells) (s : Ex86 π) : Prop :=
  ∀ q, Queued cells True s.buffer q → Run F (cells.values s.contents) q (words g)

theorem Runs.idle (step : s.Serve i e t) (idle : e.idle = true) (ih : Runs F g t) : Runs F g s := by
  cases step with
  | enqueue x =>
    have none : x.bytes = [] := by
      rcases x with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ <;> first | rfl | cases idle
    intro q hq
    have := hq.set (i := i) ((hq i).append (.other trivial none .nil))
    exact ih q (by rwa [upd_self (List.append_nil _).symm] at this)
  | rmw => cases idle
  | _ => exact ih

variable (d : cells.disjoint = true)
include d

theorem Runs.internal (step : s.Internal p i t) (ih : Runs F g t) : Runs F g s := fun q hq => by
  obtain ⟨older, e, newer, a, b⟩ | ⟨older, e, newer, a, b⟩ := step
  · obtain ⟨o, h⟩ | ⟨_, _, _, hx, rfl, h⟩ := (a ▸ hq i).remove b <;> have := ih _ (hq.set h)
    · rwa [o, upd_self rfl] at this
    · exact .dequeue hx (Cells.values_write d .. ▸ this)
  · obtain ⟨⟨⟩, -⟩ | ⟨_, _, _, _, ⟨⟩, _⟩ := (a ▸ hq i).remove b
    exact ih q hq

theorem Runs.access {x r} (hx : g i = x :: r) (step : s.Serve i x.toMemory t)
    (ih : Runs F (upd g i r) t) : Runs F g s := fun q hq => by
  replace hx : words g i = word x :: r.map word := congrArg _ hx
  rw [Runs, words_upd] at ih
  generalize he : x.toMemory = e at step
  cases step with
  | load _ cur =>
    cases x <;> cases he
    rw [Cells.holds_iff, (hq i).values d] at cur
    exact .read (by rw [← cur]; exact hx) (ih q hq)
  | enqueue y =>
    cases x <;> cases y <;> cases he
    exact .write hx (ih _ (hq.set ((hq i).append (.cons _ _ .nil))))
  | rmw _ empty cur =>
    cases x <;> cases he
    rw [Loc.oldBytes_change, Cells.holds_iff] at cur
    rw [Loc.newBytes_change] at ih
    exact .update (cur ▸ hx) ((hq i).empty empty) (Cells.values_write d .. ▸ ih q hq)
  | mfence empty | drain empty =>
    cases x <;> cases he
    exact .fence hx ((hq i).empty empty) (ih q hq)
  | lfence => cases x <;> cases he

theorem toWords (trace : (ex86Memory p).Trace s h t) (done : ∀ i, t.buffer.get i = [])
    (hg : Performs h g) : Runs (cells.values t.contents) g s := by
  induction trace generalizing g with
  | nil =>
    exact fun q hq => .nil (fun i => (hq i).empty (done i)) fun i => by
      simpa [eventsOf, words] using hg i
  | silent step _ ih => exact (ih done hg).internal d step
  | @event _ _ _ i e _ step _ ih =>
    cases idle : e.idle
    · have := hg i
      simp only [eventsOf_cons, if_true, List.filter_cons, idle, Bool.not_false] at this
      obtain ⟨x, r, hx, rfl, hr⟩ := List.map_eq_cons_iff.1 this.symm
      refine (ih done fun j => ?_).access d hx step
      by_cases c : j = i
      · simp [upd, c, hr]
      · simpa [eventsOf_cons, upd, c] using hg j
    · refine (ih done fun j => ?_).idle step idle
      by_cases c : j = i <;> simpa [eventsOf_cons, c, idle] using hg j

omit d

/-- The reference can make the accesses `g` and end idle with the values `F`. -/
def Reaches (p : Profile) (F : Nat → Nat) (s : Ex86 π) (g : Program π cells) : Prop :=
  ∃ h last, (ex86Memory p).Trace s h (.idle last) ∧ cells.values last = F ∧ Performs h g

theorem Reaches.access {x r} (hg : g i = x :: r) (step : s.Serve i x.toMemory t)
    (h : Reaches p F t (upd g i r)) : Reaches p F s g := by
  obtain ⟨h, u, trace, a, ph⟩ := h
  have : x.toMemory.idle = false := by cases x <;> rfl
  refine ⟨_, u, .event step trace, a, fun j => ?_⟩
  by_cases c : j = i <;> simpa [eventsOf_cons, upd, c, hg, this] using ph j

theorem ofWords (d : cells.disjoint = true) {m G} (r : Run F m q G) (hG : words g = G)
    (hm : cells.values s.contents = m) (hq : Queued cells False s.buffer q) : Reaches p F s g := by
  induction r generalizing s g with
  | nil e hg =>
    obtain ⟨mem, buffer⟩ := s
    cases Table.ext buffer (.const []) fun i => (hq i).drained (e i)
    refine ⟨[], mem, .nil, hm, fun i => ?_⟩
    rw [List.map_eq_nil_iff.1 ((congrFun hG i).trans (hg i))]
    rfl
  | @dequeue _ q _ i x r e _ ih =>
    have := e ▸ hq i
    generalize a : s.buffer.get i = l at this
    cases this with
    | other b => cases b
    | cons _ _ rest =>
      obtain ⟨h, u, trace, ph⟩ := ih (s := ⟨_, _⟩) hG (hm ▸ Cells.values_write d ..) (hq.set rest)
      exact ⟨h, u, .silent (Ex86.Internal.propagate [] _ _ a rfl) trace, ph⟩
  | read hg _ ih =>
    subst hm hG
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    cases x <;> injection e
    rename_i a v
    subst a
    exact .access hx (.load _ (by rw [Cells.holds_iff, (hq _).values d, v])) (ih words_upd rfl hq)
  | write hg _ ih =>
    subst hG
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    cases x <;> cases e
    exact .access hx (.enqueue (.write _))
      (ih words_upd hm (hq.set ((hq _).append (.cons _ _ .nil))))
  | fence hg empty _ ih =>
    subst hG
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    cases x <;> cases e
    · exact .access hx (.mfence ((hq _).drained empty)) (ih words_upd hm hq)
    · exact .access hx (.drain ((hq _).drained empty)) (ih words_upd hm hq)
  | update hg empty _ ih =>
    subst hm hG
    obtain ⟨x, r, hx, e, rfl⟩ := List.map_eq_cons_iff.1 hg
    cases x <;> injection e
    rename_i a old new
    subst a new
    refine .access hx (.rmw _ ((hq _).drained empty) ?_) (ih words_upd ?_ hq)
    · rwa [Loc.oldBytes_change, Cells.holds_iff]
    · rw [Loc.newBytes_change]; exact Cells.values_write d ..

end Words

theorem ex86IsTso : Theorems.Ex86IsTso := by
  refine fun _ _ _ cells g initial _ d => ⟨?_, ?_⟩
  · rintro ⟨_, _, trace, rfl, ph⟩
    obtain ⟨h, u, t, mem, ev⟩ :=
      (toWords d trace (fun _ => rfl) ph _ fun _ => .nil).toTso (.const []) fun _ => rfl
    exact ⟨h, u, t, mem, fun i => ⟨(ev i).1, (ev i).2.trans events_words⟩⟩
  · rintro ⟨h, u, t, rfl, ph⟩
    exact ofWords d (ofTso t (fun i => (ph i).1)
      ⟨fun i _ => ⟨rfl, (ph i).2.trans events_words.symm⟩, fun _ => rfl, nofun⟩)
      rfl rfl fun _ => .nil

end X86
