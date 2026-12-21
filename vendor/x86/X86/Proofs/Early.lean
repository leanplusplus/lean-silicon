-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.GuestPaging
public import X86.Proofs.Ex86

/-! Going back through a run, the events of a processor up to its last use of bytes that it already
holds are set aside. The reference makes them when the bytes are read. -/

@[expose] public section
namespace X86
open Ex86
variable {n : Nat} {p : Profile} {shared : PAddr → Bool}

namespace Reordered
variable {α : Type} {ok : α → α → Bool} {xs ys a b : List α} {x : α}

theorem cons (h : Reordered ok xs ys) : Reordered ok (x :: xs) (x :: ys) := by
  induction h with
  | same => exact .same
  | swap _ _ _ _ _ k ih => exact .swap (_ :: _) _ _ _ ih k

theorem move (h : Reordered ok xs (a ++ x :: (ys ++ b))) (k : ∀ y ∈ ys, ok y x = true) :
    Reordered ok xs (a ++ (ys ++ x :: b)) := by
  induction ys generalizing a with
  | nil => exact h
  | cons y ys ih =>
    have := ih (a := a ++ [y]) (by simpa using h.swap _ _ _ _ (k y (.head _)))
      fun z m => k z (.tail _ m)
    simpa using this

theorem sort {β : Type} {f : β → α} {c : β → Bool} {P : List β}
    (k : ∀ y ∈ P, ∀ z, c y = false → c z = true → ok (f y) (f z) = true)
    (h : Reordered ok xs (a ++ (P.map f ++ b))) :
    Reordered ok xs (a ++ ((P.filter (!c ·)).map f ++ ((P.filter c).map f ++ b))) := by
  induction P generalizing a with
  | nil => exact h
  | cons z P ih =>
    have := ih (a := a ++ [f z]) (fun y m => k y (.tail _ m)) (by simpa using h)
    rw [List.append_assoc, List.singleton_append] at this
    cases e : c z
    · simpa [e] using this
    · simpa [e] using this.move (List.forall_mem_map.2 fun y m =>
        k y (.tail _ (List.mem_filter.1 m).1) z (by simpa using (List.mem_filter.1 m).2) e)

end Reordered

namespace EarlyRead

def entries : MemEvent → List BufferEntry
  | .store kind bytes => [.write kind bytes]
  | .fence (.buffered m) => [.fence m]
  | _ => []

def passed : MemEvent → Bool
  | .fence .drain | .fence (.buffered .mfence) => false
  | .store _ _ | .fence _ => true
  | _ => false

def after (e : MemEvent) (bytes : Bytes) : Bytes :=
  bytes.map fun y => (y.1, ((entries e).map BufferEntry.bytes).foldl (byteAfter y.1) y.2)

inductive Takes (bytes : Bytes) : MemEvent → Prop
  | load : Takes bytes (.load bytes)
  | fetch {loc v} : Takes bytes (.fetch loc v)

/-- Events to come, while some of these bytes are held. -/
inductive Uses : List Bytes → List MemEvent → Prop
  | nil {rs} : Uses rs []
  | take {r rs e es} (takes : Takes r e) (rest : Uses rs es) : Uses (r :: rs) (e :: es)
  | pass {r rs e es} (ok : passed e = true) (rest : Uses ((r :: rs).map (after e)) es) :
      Uses (r :: rs) (e :: es)
  | skip {r rs loc v es} (rest : Uses (r :: rs) es) : Uses (r :: rs) (.fetch loc v :: es)

/-! What one step of a processor does to the bytes it holds. -/

def loaded (rs : List EarlyRead) : List Bytes := (rs.filter (!·.code)).map (·.bytes)

def reads (x : Option ReadAhead) : List Bytes := (x.map (loaded ·.reads)).getD []

def Clean (shared : PAddr → Bool) (x : Option ReadAhead) : Prop :=
  ∀ y ∈ x, ∀ a ∈ y.marked, shared a.addr = false

/-- The step asks nothing and leaves the buffers alone. -/
def quiet : ProcessorEvent → Bool
  | .speculative (.load _) | .speculative (.rmw .implicit _) => true
  | .memory e | .speculative e | .early e => !e.isData
  | _ => true

inductive Effect (shared : PAddr → Bool) : List Bytes → ProcessorEvent → List Bytes → Prop
  | drop {rs e} (ok : quiet e = true) : Effect shared rs e []
  | keep {rs e} (ok : quiet e = true) (free : e.blocks = false) : Effect shared rs e rs
  | ask {rs e} : Effect shared rs (.memory e) []
  | pass {r rs e} (ok : passed e = true) :
      Effect shared (r :: rs) (.memory e) ((r :: rs).map (after e))
  | take {r rs e} (takes : Takes r e) : Effect shared (r :: rs) (.early e) rs
  | skip {r rs loc v} : Effect shared (r :: rs) (.early (.fetch loc v)) (r :: rs)
  | read {rs b y} (same : ∀ z ∈ y, shared z.1 = true → z ∈ b) :
      Effect shared rs (.speculative (.load b)) (rs ++ [y])

variable {c : Contents} {q : List BufferEntry} {y : Bytes} {e : MemEvent} {rs : List Bytes}
  {es : List MemEvent}

theorem sees (h : Sees shared c q y) (ok : passed e = true) :
    Sees shared c (q ++ entries e) (after e y) := by
  refine ⟨?_, List.forall_mem_map.2 fun z m s => ?_⟩
  · rw [List.any_append, h.1]
    rcases e with _ | _ | _ | ⟨(_ | _ | _) | _ | _ | _⟩ | _ | _ | _ | _ <;> first | rfl | cases ok
  · rw [List.map_append, List.foldl_append, ← h.2 z m s]
    exact (List.foldl_hom (fun t : Contents => t.get z.1) fun t b => (t.get_write b _).symm).symm

theorem Uses.split (h : Uses (rs ++ [y]) es) (k : Sees shared c q y) : ∃ a b z, es = a ++ b ∧
    Uses rs a ∧ Uses [z] b ∧ Sees shared c (q ++ a.flatMap entries) z := by
  induction es generalizing rs q y with
  | nil => exact ⟨[], [], y, rfl, .nil, .nil, by simpa using k⟩
  | cons e es ih =>
    cases rs with
    | nil => exact ⟨[], _, y, rfl, .nil, h, by simpa using k⟩
    | cons r rs =>
      cases h with
      | take t h =>
        obtain ⟨a, b, z, rfl, u, v, w⟩ := ih h k
        exact ⟨e :: a, b, z, rfl, .take t u, v, by cases t <;> exact w⟩
      | pass ok h =>
        obtain ⟨a, b, z, rfl, u, v, w⟩ :=
          ih (rs := (r :: rs).map (after e)) (by simpa using h) (sees k ok)
        exact ⟨e :: a, b, z, rfl, .pass ok u, v, by simpa using w⟩
      | skip h =>
        obtain ⟨a, b, z, rfl, u, v, w⟩ := ih (rs := r :: rs) h k
        exact ⟨_ :: a, b, z, rfl, .skip u, v, w⟩

def event : MemEvent → ProcessorEvent
  | .store kind bytes => .memory (.store kind bytes)
  | .fence f => .memory (.fence f)
  | e => .early e

def label (x : Fin n × MemEvent) : Label n := .processor x.1 (event x.2)

def seen (shared : PAddr → Bool) (ks : List (Label n)) : History (Fin n) :=
  cut shared (ks.filterMap Label.dataAccess)

theorem seen_cons (l) (ks : List (Label n)) :
    seen shared (l :: ks) = cut shared l.dataAccess.toList ++ seen shared ks := by
  rw [seen, List.filterMap_cons]
  cases l.dataAccess
  · rfl
  · exact List.filterMap_append (l := [_])

theorem Uses.serve {final : Memory (Fin n)} {i Q ks} (h : Uses [y] es)
    (k : Sees shared c (Q.get (.processor i)) y) (rest : Rest p shared final c
      (Q.set (.processor i) (Q.get (.processor i) ++ es.flatMap entries)) (seen shared ks)) :
    Rest p shared final c Q (seen shared ((es.map (i, ·)).map label ++ ks)) := by
  induction es generalizing y Q with
  | nil => simpa [Table.set_get] using rest
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, seen_cons]
    cases h with
    | take t h =>
      cases h
      cases t <;>
        simp only [List.flatMap_singleton, entries, List.append_nil, Table.set_get] at rest
      · exact rest.load k
      · exact rest
    | pass ok h =>
      have := ih (Q := Q.set (.processor i) (Q.get (.processor i) ++ entries e)) h
        (by simpa only [Table.get_set_self] using sees k ok)
        (by simpa [Table.get_set_self, Table.set_set] using rest)
      rcases e with _ | _ | _ | ⟨_ | _ | _ | _ | _⟩ | _ | _ | _ | _ <;> try cases ok
      · exact this.enqueue
      · exact this.enqueue
      all_goals simp only [entries, List.append_nil, Table.set_get] at this
      · exact this.lfence k.1
      all_goals exact this
    | skip h => exact ih h k rest

theorem Uses.moves (h : Uses rs es) : ∀ e ∈ es, (event e).moves = true := by
  induction h with
  | nil => exact nofun
  | take t _ ih => exact List.forall_mem_cons.2 ⟨by cases t <;> rfl, ih⟩
  | skip _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih⟩
  | @pass _ _ e _ ok _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    rcases e with _ | _ | _ | ⟨_ | _ | _ | _⟩ | _ | _ | _ | _ <;> first | rfl | cases ok

theorem Effect.passes (ok : passed e = true) :
    Effect shared rs (.memory e) (rs.map (after e)) := by
  cases rs
  · exact .ask
  · exact .pass ok

theorem Effect.skips {loc v} : Effect shared rs (.early (.fetch loc v)) rs := by
  cases rs
  · exact .drop rfl
  · exact .skip

theorem Effect.fence {f} (ok : passed (.fence f) = true) :
    Effect shared rs (.memory (.fence f)) rs := by
  have : after (.fence f) = id :=
    funext fun _ => by cases f <;> simp [after, entries, BufferEntry.bytes, byteAfter]
  simpa [this] using passes (rs := rs) ok

theorem place_values (b : Bytes) :
    b.loc.place (Bits.ofBytes (8 * b.loc.length) (b.map (·.2))) = b := by
  have := (Contents.holds_place (t := .ofFn fun k => (b.getD k (0, 0)).2)
    (loc := List.range b.length) rfl).2 rfl
  rw [Contents.read,
    show List.map _ _ = b.map (·.2) from List.ext_getElem (by simp) (by simp +contextual),
    Contents.holds_iff, Loc.place, List.forall_mem_map] at this
  rw [show b.loc.length = b.length from List.length_map _]
  refine List.ext_getElem (by simp [Loc.place, Bytes.loc]) fun k _ h => ?_
  have := this (k, k) (by simp [List.mem_zipIdx_iff_getElem?, h])
  rw [List.length_range] at this
  dsimp only at this
  simp [Loc.place, Bytes.loc, ← this, h]

theorem quiet_paging (h : e.paging = true) : quiet (.speculative e) = true := by
  cases e <;> cases h <;> rfl

theorem effect {isa cpu ram e} {c d : Processor} (step : Processor.Step isa p cpu ram c e d)
    (clean : Clean shared c.readAhead) (out : ∀ x ∈ e.access, x.foreign.outside shared = true) :
    Effect shared (reads c.readAhead) e (reads d.readAhead) ∧ Clean shared d.readAhead := by
  cases step with
  | answer _ a =>
    show Effect _ _ _ (reads (c.readAhead.bind _)) ∧ Clean _ (c.readAhead.bind _)
    rcases h : c.readAhead with _ | x <;> rw [h] at clean
    · refine ⟨?_, clean⟩
      cases a with
      | @translate _ _ e | @translatePhysical _ _ e => cases e <;> first | exact .ask | exact .drop rfl
      | _ => first | exact .ask | exact .drop rfl
    have kept {rs} : Clean shared (some { x with reads := rs }) := by
      rintro _ ⟨⟩
      exact clean x rfl
    have unread : Clean shared (some x.unread) := by
      rintro _ ⟨⟩
      exact clean x rfl
    cases a with
    | @load loc => cases loc <;> first | exact ⟨.ask, unread⟩ | exact ⟨.ask, nofun⟩
    | @virt q =>
      cases q <;> first
        | exact ⟨.keep rfl rfl, clean⟩
        | exact ⟨by simpa [reads, loaded, List.filter_map, ReadAhead.after, EarlyRead.claimControl,
            Function.comp_def] using .keep rfl rfl, kept⟩
    | @translatePhysical _ _ e => cases e <;> first | exact ⟨.ask, nofun⟩ | exact ⟨.drop rfl, nofun⟩
    | @translate _ _ e _ _ a =>
      rcases e with _ | e <;> (try (have := a.paging; cases e <;> cases this)) <;> first
        | exact ⟨.drop rfl, nofun⟩
        | exact ⟨by simpa [reads, loaded, List.filter_map, ReadAhead.after,
            ProcessorEvent.isWalkUpdate, ProcessorEvent.ofTranslation, Tlb.read, EarlyRead.claim,
            Function.comp_def] using .keep rfl rfl, kept⟩
    | @store k b =>
      have := Effect.passes (shared := shared) (rs := loaded x.reads) (e := .store k b) rfl
      rw [loaded, List.map_map] at this
      simp only [reads, loaded, List.filter_map, ReadAhead.after, Option.bind_some, Option.map_some,
        List.map_map]
      exact ⟨this, by rintro _ ⟨⟩ a m; exact clean x rfl a (List.mem_filter.1 m).1⟩
    | @rmw k =>
      cases k
      · exact ⟨.ask, by rintro _ ⟨⟩ a m; exact clean x rfl a (List.mem_filter.1 m).1⟩
      · exact ⟨.ask, nofun⟩
    | @fence f =>
      rcases f with (_ | _ | _) | _ | _ | _ <;>
        first | exact ⟨.ask, nofun⟩ | exact ⟨.fence rfl, clean⟩
    | @platform q => cases q <;> first | exact ⟨.drop rfl, nofun⟩ | exact ⟨.keep rfl rfl, clean⟩
    | _ => first | exact ⟨.ask, nofun⟩ | exact ⟨.drop rfl, nofun⟩ | exact ⟨.keep rfl rfl, clean⟩
  | @answerEarly _ q _ _ _ x _ held a =>
    rw [held] at clean ⊢
    refine ⟨?_, by rintro _ ⟨⟩; exact clean x rfl⟩
    obtain ⟨_, _, _, _, rs⟩ := x
    cases q <;> try cases a
    · obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 a
      rcases rs with _ | ⟨⟨_, _, _, _, _ | _, _⟩, _⟩
      · exact .drop rfl
      · exact .take .fetch
      · exact .skips
    · obtain ⟨_, b, ⟨⟩⟩ := Option.map_eq_some_iff.1 a
      obtain ⟨⟨_, _, _, _, _, _⟩, u, rfl⟩ := Option.map_eq_some_iff.1 b
      obtain ⟨v, w⟩ := Option.filter_eq_some_iff.1 u
      cases rs <;> cases v
      simp only [Bool.and_eq_true, beq_iff_eq] at w
      obtain ⟨⟨-, rfl⟩, rfl⟩ := w
      rw [place_values]
      exact .take .load
  | raise | interrupt | resume => exact ⟨.drop rfl, nofun⟩
  | walk f => exact ⟨.keep (quiet_paging f.paging) rfl, clean⟩
  | setDirty _ f =>
    dsimp only
    split
    · exact ⟨.keep (quiet_paging f.paging) rfl, clean⟩
    · exact ⟨.drop (quiet_paging f.paging), nofun⟩
  | lease u =>
    unfold Processor.useLease at u
    split at u <;> try simp only [Option.ite_none_right_eq_some, Option.some.injEq] at u
    · exact u.2 ▸ ⟨.keep rfl rfl, clean⟩
    · exact u.2 ▸ ⟨.keep rfl rfl, clean⟩
    · cases u
  | readAhead _ _ f =>
    cases f with
    | watch =>
      unfold ReadAhead.see
      split
      · next x h =>
        rw [(Option.filter_eq_some_iff.1 h).1] at clean ⊢
        exact ⟨.keep rfl rfl, by rintro _ ⟨⟩; exact clean x rfl⟩
      · exact ⟨.drop rfl, by rintro _ ⟨⟩; exact nofun⟩
    | fill x _ _ h f | dirty x _ _ h f =>
      rw [h] at clean ⊢
      have := f.paging
      cases ‹MemEvent› <;> cases this <;> refine ⟨.keep rfl rfl, ?_⟩ <;>
        rintro _ ⟨⟩ <;> try exact clean x rfl
      refine List.forall_mem_append.2 ⟨fun z m => ?_, clean x rfl⟩
      have := out _ rfl
      simp only [MemEvent.foreign, Bytes.outside, newBytes_loc, Bool.not_eq_true',
        List.any_eq_false] at this
      exact Bool.eq_false_iff.2 (this _ (List.mem_map_of_mem (List.mem_filter.1 m).1))
    | read x _ _ _ _ _ code h =>
      rw [h] at clean ⊢
      refine ⟨?_, by rintro _ ⟨⟩; exact clean x rfl⟩
      simp only [reads, loaded, ReadAhead.push, Option.map_some, Option.getD_some,
        List.filter_append, List.map_append]
      cases code
      case true => exact (List.append_nil _).symm ▸ .keep rfl rfl
      refine .read (List.forall_mem_map.2 fun z m s => ?_)
      rwa [(List.filter_eq_nil_iff (p := (·.addr == z.1))).2 fun y k e => Bool.eq_false_iff.1
        (clean x rfl _ (List.mem_of_mem_take k)) (eq_of_beq e ▸ s)]
  | _ => exact ⟨.keep rfl rfl, clean⟩

/-! The whole run. -/

abbrev Aside (n : Nat) := List (Fin n × MemEvent)

def mine (P : Aside n) (i : Fin n) : List MemEvent := (P.filter (·.1 == i)).map (·.2)

def future (P : Aside n) : Agent (Fin n) → List BufferEntry
  | .processor i => (mine P i).flatMap entries
  | .device _ => []

/-- `Rest`, with the stores and fences of `P` already buffered. -/
def Ext (p : Profile) (shared : PAddr → Bool) (final : Memory (Fin n)) (P : Aside n)
    (m : Memory (Fin n)) (h : History (Fin n)) : Prop :=
  ∀ Q : Queues (Fin n), (∀ a, Q.get a = m.buffer.get a ++ future P a) →
    Rest p shared final m.contents Q h

variable {final m t : Memory (Fin n)} {P : Aside n} {h : History (Fin n)}
  {a : Agent (Fin n)} {i j : Fin n}

theorem queue_serve {π : Type} [DecidableEq π] {m t : Memory π} {a} (step : m.Serve p a e t) (b) :
    t.buffer.get b = if b = a then m.buffer.get a ++ entries e else m.buffer.get b := by
  cases step <;> first | exact Table.get_set' .. | (split <;> (try simp [*, entries]) <;> rfl)

theorem Ext.serve (step : m.Serve p a e t) (out : e.foreign.outside shared = true)
    (none : future P a = []) (rest : Ext p shared final P t h) :
    Ext p shared final P m (cut shared [(a, e)] ++ h) := fun Q k =>
  .serve step out (by simp [k, none]) (rest _ fun b => by
    rw [Table.get_set', queue_serve step b]
    split <;> simp [*, queue_serve step])

theorem Ext.quiet (step : m.Serve p a e t) (out : e.foreign.outside shared = true)
    (ok : EarlyRead.quiet (.speculative e) = true ∨ e = .fence .discardPrefetch)
      (rest : Ext p shared final P t h) :
    Ext p shared final P m h := by
  cases step <;> (try cases ‹RmwKind›) <;> first
    | exact rest | exact fun Q k => (rest Q k).skip out | (rcases ok with ⟨⟨⟩⟩ | ⟨⟨⟩⟩)

theorem Ext.internal (step : m.Internal p a t) (rest : Ext p shared final P t h) :
    Ext p shared final P m h := fun Q k =>
  .internal step (k a) (rest _ fun b => by
    rw [Table.get_set']
    split
    · simp [*]
    · cases step <;> simp [*, Memory.setBuffer, Memory.land, Memory.overwrite, Table.get_set'])

theorem mine_cons : mine ((j, e) :: P) i = if i = j then e :: mine P i else mine P i := by
  by_cases c : i = j <;> simp [mine, c, Ne.symm]

theorem mem_mine {x} (k : x ∈ P) : x.2 ∈ mine P x.1 :=
  List.mem_map_of_mem (List.mem_filter.2 ⟨k, beq_self_eq_true _⟩)

/-- The events set aside, and the others in their new order. -/
structure Plan (p : Profile) (shared : PAddr → Bool) (final : Memory (Fin n)) (s : X86Machine n)
    (ls : List (Label n)) (P : Aside n) (ks : List (Label n)) : Prop where
  order : Reordered Label.passes ls (P.map label ++ ks)
  uses : ∀ i, Uses (reads (s.processors.get i).readAhead) (mine P i)
  rest : Ext p shared final P s.mem (seen shared ks)

variable {isa : Isa} {cfg : Config n} {s u : X86Machine n} {l : Label n}
  {ls ks : List (Label n)}

theorem behind {held : Fin n → List Bytes} (order : Reordered Label.passes ls (P.map label ++ ks))
    (uses : ∀ i, Uses (held i) (mine P i))
    (ok : ∀ i e, mine P i ≠ [] → e.moves = true → Label.passes (.processor i e) l = true) :
    Reordered Label.passes (l :: ls) (P.map label ++ l :: ks) :=
  order.cons.move (a := []) (List.forall_mem_map.2 fun _ k =>
    ok _ _ (List.ne_nil_of_mem (mem_mine k)) ((uses _).moves _ (mem_mine k)))

theorem Plan.core {e c} (served : Machine.Serve cfg (x86Memory p) s j e u)
    (out : ∀ x ∈ e.access, x.foreign.outside shared = true)
    (effect : Effect shared (reads (s.processors.get j).readAhead) e (reads c.readAhead))
    (x : Plan p shared final { u with processors := s.processors.set j c } ls P ks) :
    ∃ P ks, Plan p shared final s (.processor j e :: ls) P ks := by
  have own := x.uses j
  have uses {P'} (k : Uses (reads (s.processors.get j).readAhead) (mine P' j))
      (same : ∀ i, i ≠ j → mine P' i = mine P i) (i) :
      Uses (reads (s.processors.get i).readAhead) (mine P' i) := by
    by_cases c : i = j
    · exact c ▸ k
    · simpa [Table.get_set', c, same] using x.uses i
  have silent (ok : quiet e = true) :
      Ext p shared final P s.mem (seen shared (.processor j e :: ks)) := by
    have : Label.dataAccess (.processor j e) = none := by
      cases e <;> first | rfl | exact if_neg (by simpa [quiet] using ok)
    rw [seen_cons, this]
    cases served with
    | @memory _ y _ is served =>
      refine x.rest.quiet served (out _ is) (.inl ?_)
      cases e <;> cases is
      · cases y <;> first | rfl | exact ok | cases ok
      · exact ok
    | _ => exact x.rest
  have aside {y} (is : e = event y)
    (k : Uses (reads (s.processors.get j).readAhead) (y :: mine P j))
      (mem : u.mem.contents = s.mem.contents) (queue : ∀ b, u.mem.buffer.get b =
        if b = .processor j then s.mem.buffer.get (.processor j) ++ entries y
        else s.mem.buffer.get b) :
      Plan p shared final s (.processor j e :: ls) ((j, y) :: P) ks := by
    refine ⟨is ▸ x.order.cons, uses (by simpa [mine_cons]) (by simp +contextual [mine_cons]),
      fun Q k => mem ▸ x.rest Q fun b => ?_⟩
    rw [k, queue]
    rcases b with i | _
    · by_cases c : i = j <;> simp [future, mine_cons, c]
    · simp [future]
  rw [Table.get_set_self] at own
  have none (k : Uses [] (mine P j)) : mine P j = [] := by
    generalize mine P j = z at k
    cases k
    rfl
  have apart (k : mine P j = []) i f (z : mine P i ≠ []) (w : f.moves = true) :
      Label.passes (.processor i f) (.processor j e) = true := by
    have : i ≠ j := fun c => z (c ▸ k)
    simp [Label.passes, w, this]
  generalize reads (s.processors.get j).readAhead =
      rs, reads c.readAhead = rs' at effect own uses aside
  cases effect with
  | drop ok =>
    exact ⟨P, _, behind x.order x.uses (apart (none own)),
      uses (none own ▸ .nil) fun _ _ => rfl, silent ok⟩
  | keep ok free =>
    exact ⟨P, _, behind x.order x.uses (by simp +contextual [Label.passes, free]),
      uses own fun _ _ => rfl, silent ok⟩
  | @ask _ y =>
    refine ⟨P, _, behind x.order x.uses (apart (none own)),
      uses (none own ▸ .nil) fun _ _ => rfl, ?_⟩
    cases data : y.isData
    · exact silent (by simp [quiet, data])
    rcases served with ⟨⟨⟩⟩ | ⟨⟨⟩, served⟩
    rw [seen_cons, Label.dataAccess, if_pos data]
    exact x.rest.serve served (out _ rfl) (by simp [future, none own])
  | @pass _ _ y ok =>
    rcases served with ⟨⟨⟩⟩ | ⟨⟨⟩, served⟩
    refine ⟨_, _, aside ?_ (.pass ok own) ?_ (queue_serve served)⟩ <;>
      cases served <;> first | rfl | cases ok
  | take takes =>
    rcases served with _ | ⟨⟨⟩⟩
    refine ⟨_, _, aside ?_ (.take takes own) rfl fun b => ?_⟩ <;> cases takes <;>
      first | rfl | (split <;> simp [*, entries])
  | skip =>
    rcases served with _ | ⟨⟨⟩⟩
    exact ⟨_, _, aside rfl (.skip own) rfl fun b => by split <;> simp [*, entries]⟩
  | read same =>
    rcases served with ⟨⟨⟩⟩ | ⟨⟨⟩, served⟩
    have k := Sees.served (shared := shared) served
    obtain ⟨a, b, z, split, first, last, sees⟩ := own.split ⟨k.1, fun z m s => k.2 z (same z m s) s⟩
    have parts (i) : mine (P.filter (!·.1 == j) ++ a.map (j, ·)) i =
        if i = j then a else mine P i := by
      by_cases c : i = j <;>
        simp [mine, c, Ne.symm, List.filter_map, Function.comp_def, List.filter_eq_nil_iff.2]
      exact congrArg _ (List.filter_congr (by simp +contextual [c]))
    have now := uses ((parts j).trans (if_pos rfl) ▸ first) (by simp +contextual [parts])
    refine ⟨_, _, behind (ks := (b.map (j, ·)).map label ++ ks) ?_ now
      (by simp +contextual [Label.passes, ProcessorEvent.blocks]), now, fun Q k => ?_⟩
    · have := x.order.sort (a := []) (c := (·.1 == j)) fun y m z v w => by
        simp_all [label, Label.passes, (x.uses _).moves _ (mem_mine m)]
      rw [show P.filter (·.1 == j) = (mine P j).map (j, ·) by
        rw [mine, List.map_map, List.map_congr_left (g := id) (by simp +contextual), List.map_id],
        split] at this
      simpa using this
    · cases served
      refine last.serve (by simpa [k, future, parts]) (x.rest _ fun d => ?_)
      rw [Table.get_set', k, k]
      rcases d with i | _
      · by_cases c : i = j <;> simp [future, parts, c, split]
      · simp [future]

theorem plan {t} (run : (machine isa cfg).Steps s ls t)
    (clean : ∀ i, Clean shared (s.processors.get i).readAhead)
    (out : (ls.filterMap Label.access).all (·.2.foreign.outside shared) = true) :
    ∃ P ks, Plan cfg.profile shared t.mem s ls P ks := by
  induction run with
  | nil => exact ⟨[], [], .same, fun _ => .nil, fun Q k =>
      Table.ext Q _ (fun a => (k a).trans (by cases a <;> exact List.append_nil _)) ▸ .nil⟩
  | @cons s _ _ l ls step _ ih =>
    replace out : (∀ x ∈ l.access, x.2.foreign.outside shared = true) ∧
        (ls.filterMap Label.access).all (·.2.foreign.outside shared) = true := by
      rw [List.filterMap_cons] at out
      cases e : l.access <;> simpa [e] using out
    obtain ⟨first, out⟩ := out
    cases step with
    | processor step served =>
      have out' x (k : x ∈ _) := first (_, x) (Option.mem_map_of_mem _ k)
      have ⟨effect, now⟩ := effect step (clean _) out'
      obtain ⟨P, ks, x⟩ := ih (fun i => by rw [Table.get_set']; split; exact now; exact clean i) out
      exact x.core served out' effect
    | memory step =>
      obtain ⟨P, ks, x⟩ := ih clean out
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, x.uses, x.rest.internal step⟩
    | device served =>
      obtain ⟨P, ks, x⟩ := ih clean out
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, x.uses,
        seen_cons .. ▸ x.rest.serve served (first _ rfl) rfl⟩
    | deviceInterrupt | tick | skipShootdown =>
      obtain ⟨P, ks, x⟩ := ih clean out
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, x.uses, x.rest⟩
    | @timer j w =>
      have same i : ((s.timerStep j w).processors.get i).readAhead =
          (s.processors.get i).readAhead := by
        simp only [Machine.timerStep, Table.get_set']
        split <;> simp [*]
      obtain ⟨P, ks, x⟩ := ih (fun i => same i ▸ clean i) out
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, fun i => same i ▸ x.uses i, x.rest⟩
    | @splitShootdown before after y =>
      have same i : ((s.splitShootdown y (before ++ after)).processors.get i).readAhead =
          (s.processors.get i).readAhead := by
        simp only [Machine.splitShootdown, Table.get_set']
        split <;> simp [*]
      obtain ⟨P, ks, x⟩ := ih (fun i => same i ▸ clean i) out
      exact ⟨P, _, behind x.order x.uses fun _ _ _ => id, fun i => same i ▸ x.uses i, x.rest⟩
    | shootdown _ _ _ _ _ _ code =>
      obtain ⟨P, ks, x⟩ := ih (fun i => by
        simp only [Machine.shootdown, Table.get_set']; split; exact nofun; exact clean i) out
      refine ⟨P, _, behind x.order x.uses fun _ _ _ => id, fun i => ?_, ?_⟩
      · have := x.uses i
        simp only [Machine.shootdown, Table.get_set'] at this
        generalize mine P i = z at this
        split at this
        · cases this
          exact .nil
        · exact this
      · cases code with
        | dropped served => exact x.rest.quiet served rfl (.inr rfl)
        | kept => exact x.rest

end EarlyRead

theorem runsAreEx86 : Theorems.RunsAreEx86 := by
  intro n _ _ s _ _ shared start run out
  replace start i : EarlyRead.reads (s.processors.get i).readAhead = [] ∧
      EarlyRead.Clean shared (s.processors.get i).readAhead := by
    have := start i
    cases e : (s.processors.get i).readAhead <;> simp_all
      [EarlyRead.reads, EarlyRead.loaded, EarlyRead.Clean, ReadAhead.unused]
  obtain ⟨_ | ⟨y, P⟩, ks, x⟩ := EarlyRead.plan run (fun i => (start i).2) out
  · exact ⟨ks, x.order, (x.rest _ fun a => by cases a <;> exact (List.append_nil _).symm).follows⟩
  · have := (start y.1).1 ▸ x.uses y.1
    rw [EarlyRead.mine_cons, if_pos rfl] at this
    cases this

end X86
