-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.EarlyReads
public import X86.Proofs.Paging

/-! The paging rules for guests: monotone in the profile, and equal to their interpreter. -/

@[expose] public section
namespace X86.GuestTlb

variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {g g' : GuestTlb}
  {site : GuestUse} {t t' : Tlb} {x : GuestAccess} {l : Lookup} {m : MemEvent} {e : Option MemEvent} {a : Translation}

theorem Resolve.mono (le : p.Le q) (h : Resolve p cpu isRam r g site x e a) :
    Resolve q cpu isRam r g site x e a := by
  cases h with
  | unnested h => exact .unnested h
  | beyond _ h1 h2 => exact .beyond _ h1 h2
  | misplacedTable _ _ h1 h2 h3 => exact .misplacedTable _ _ h1 h2 h3
  | hit _ _ h1 h2 h3 =>
    exact .hit _ _ h1 h2 (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h3).imp_right (le _ _)))
  | fault _ _ _ _ h1 h2 h3 => exact .fault _ _ _ _ h1 h2 h3
  | stale w _ h0 h1 h2 =>
    exact .stale _ _ (by have := le .spuriousPageFault true; cases h : w.failed <;> simp_all) h1 h2
  | logFull _ h1 h2 => exact .logFull _ h1 h2
  | largeApic h => exact .largeApic h
  | wideTable h => exact .wideTable h

theorem Translate.mono (le : p.Le q) (h : Translate p cpu isRam r g l e a g') :
    Translate q cpu isRam r g l e a g' := by
  cases h with
  | markRefused => apply Translate.markRefused <;> assumption
  | pageFault h1 h2 => exact .pageFault (h1.mono le) h2
  | nested _ h1 h2 h3 => exact .nested _ h1 (h2.mono le) h3

theorem SetNestedDirty.mono (le : p.Le q) (h : SetNestedDirty p cpu r g x m g') :
    SetNestedDirty q cpu r g x m g' := by
  cases h with
  | mark => apply SetNestedDirty.mark <;> assumption
  | apart old _ _ page _ _ h =>
    have := le _ _ h; apply SetNestedDirty.apart old (page := page) <;> assumption

theorem Fill.mono (le : p.Le q) (h : Fill p cpu r g m g') : Fill q cpu r g m g' := by
  cases h with
  | guest h1 h2 => exact .guest (h1.mono le) h2
  | extend _ _ _ _ h1 h2 h3 => 
    exact .extend _ _ _ _ h1 h2 (by simpa using (Bool.or_eq_true_iff.1 h3).imp (by simp) (le _ _))
  | setAccessed _ _ _ _ h1 h2 h3 h4 h5 => exact .setAccessed _ _ _ _ h1 h2 h3 h4 h5
  | tableDirty _ _ h1 h2 h3 => exact .tableDirty _ _ h1 h2 (h3.mono le)

theorem SetDirty.mono {n} (le : p.Le q) (h : SetDirty p cpu r g l n m g') :
    SetDirty q cpu r g l n m g' := by
  cases h with
  | guest h1 h2 h3 => exact .guest (h1.mono le) h2 h3
  | apart h1 h2 => exact .apart (h1.mono le) h2
  | nested _ h1 h2 => exact .nested _ h1 (h2.mono le)

theorem linear?_some {y} : l.linear? = some y ↔ l = .linear y.1 y.2 := by
  cases l <;> simp [Lookup.linear?, Prod.ext_iff]

theorem serves_some {w : NestedWalk} {page} (h : w.serves x = some page) :
    w.result = .page page ∧ w.faultCause x site = none := by
  unfold NestedWalk.serves at h
  split at h
  next f =>
    split at h <;> cases h
    simp_all [NestedWalk.faultCause]
  next => cases h

theorem resolve_iff : Resolve p cpu isRam r g site x e a ↔
    ∃ y c, resolve p cpu isRam r g y site x c = some (e, a) := by
  constructor
  · intro h
    cases h with
    | unnested h => exact ⟨0, .noWalk, by simp [resolve, unwalked, h]⟩
    | beyond _ h1 h2 => exact ⟨0, .noWalk, by simp [resolve, unwalked, guardThen, h1, h2]⟩
    | misplacedTable w tb h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      refine ⟨0, .cached k, ?_⟩
      simp only
        [resolve, consult, NestedWalk.faultCause, bind, hk, Option.bind_some, h2, h3, ite_self]
      rfl
    | hit w pg h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨0, .cached k, by
        simp only [resolve, consult, bind, Option.bind_some, serves_some (site := site) h2, *]; rfl⟩
    | fault w tb y cause h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨y, .fault k, by simp [resolve, WalkResult.table?, *]⟩
    | stale w cause h0 h1 h2 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨0, .cached k, by simp only [resolve, consult, bind, Option.bind_some, *]; rfl⟩
    | logFull w h1 h2 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨0, .logFull k, by simp only [resolve, bind, Option.bind_some, *]; rfl⟩
    | largeApic h => exact ⟨0, .largeApic, by simp only [resolve, h]; rfl⟩
    | wideTable h => exact ⟨0, .wideTable, by simp only [resolve, h]; rfl⟩
  · rintro ⟨y, c, h⟩
    cases c <;> simp only [resolve, bind, pure, Option.bind_eq_some_iff, Prod.mk.injEq,
      Option.some.injEq, WalkResult.table?_some, reduceCtorEq] at h
    · obtain ⟨b, h, rfl, rfl⟩ := h
      unfold unwalked at h
      split at h
      · cases h; exact .unnested ‹_›
      · obtain ⟨wide, rfl⟩ := provided_some.1 h
        exact .beyond _ ‹_› (by simpa using wide)
    · obtain ⟨w, hw, b, h, rfl, rfl⟩ := h
      have hw := List.mem_of_getElem? hw
      unfold consult at h
      split at h <;> simp only [provided_some, Bool.not_eq_true', Option.bind_eq_some_iff] at h
      · obtain ⟨h, rfl⟩ := h; exact .stale _ _ h hw ‹_›
      · obtain ⟨h, rfl⟩ := h; exact .misplacedTable _ _ hw ‹_› h
      · obtain ⟨_, h, k, rfl⟩ := h; exact .hit _ _ hw h k
    · obtain ⟨w, hw, tb, h1, cause, h2, rfl, rfl⟩ := h
      exact .fault _ _ _ _ (List.mem_of_getElem? hw) h1 h2
    · obtain ⟨w, hw, h⟩ := h
      obtain ⟨holds, same⟩ := provided_some.1 h
      cases same
      exact .logFull _ (List.mem_of_getElem? hw) holds
    · obtain ⟨holds, same⟩ := provided_some.1 h
      cases same
      exact .largeApic holds
    · obtain ⟨holds, same⟩ := provided_some.1 h
      cases same
      exact .wideTable holds

theorem translate_iff : Translate p cpu isRam r g l e a g' ↔
    ∃ y c, translate p cpu isRam r g y l c = some (e, a, g') := by
  constructor
  · intro h
    cases h with
    | markRefused w tb y v pg _ _ h1 h2 h3 h4 h5 =>
      subst h4
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h5
      refine ⟨y, .markRefused j k, ?_⟩
      simp only [translate, Lookup.linear?, WalkResult.table?, bind, Option.bind_some, *]
      rfl
    | pageFault h1 h2 =>
      obtain ⟨y, c, hc⟩ := Tlb.translate_complete h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .placed c k,
        by simp [translate, Lookup.linear?, guardThen, Translation.isPageFault, hc, hk]⟩
    | nested _ h1 h2 h3 =>
      obtain ⟨y, c, hc⟩ := resolve_iff.1 h2
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      refine ⟨y, .nested k c, ?_⟩
      simp only [translate, bind, hk, hc, Option.bind_some, h3]
      rfl
  · rintro ⟨y, c, h⟩
    cases c <;> simp only [translate, bind, Option.bind_eq_some_iff, Prod.mk.injEq, provided_some,
      linear?_some, reduceCtorEq, WalkResult.table?_some] at h
    · obtain ⟨_, rfl, ⟨_, b, _⟩, h1, _, h2, h3, rfl, rfl, rfl⟩ := h
      cases b <;> cases h3
      exact .pageFault (Tlb.translate_sound h1) (List.mem_of_getElem? h2)
    · obtain ⟨_, h1, _, h2, h3, rfl, rfl, rfl⟩ := h
      exact .nested _ (List.mem_of_getElem? h1) (resolve_iff.2 ⟨_, _, h2⟩) h3
    · obtain ⟨_, rfl, _, h1, _, h2, _, h3, _, h4, _, h5, h6, rfl, rfl, rfl⟩ := h
      exact .markRefused _ _ _ _ _ _ _ (List.mem_of_getElem? h1) h2 h6 rfl
        (List.mem_of_getElem? h3) h4 h5

theorem dirty_iff : SetNestedDirty p cpu r g x m g' ↔ ∃ y k, setNestedDirty p cpu r g y x k =
    some (m, g') := by
  constructor
  · intro h
    cases h with
    | mark w tb pg y h1 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact
        ⟨y, .mark k, by simp [setNestedDirty, guardThen, WalkResult.table?, WalkResult.page?, *]⟩
    | apart o w tb pg now y _ h1 _ _ _ h2 =>
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .apart j k, by
        simp_all [setNestedDirty, guardThen, WalkResult.table?, WalkResult.page?]⟩
  · rintro ⟨y, c, h⟩
    cases c <;> simp only
      [setNestedDirty, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      WalkResult.table?_some, WalkResult.page?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    · obtain ⟨w, hk, tb, h2, pg, h5, ⟨⟨⟨h3, h4⟩, h6⟩, h7⟩, rfl, rfl⟩ := h
      exact .mark _ _ _ _ (List.mem_of_getElem? hk) h2 h3 h4 h5 h6 h7
    · obtain ⟨_, ho, _, h1, _, hw, _, h2, _, h3, ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, rfl, rfl⟩ := h
      exact .apart _ _ _ _ _ _ h4 (List.mem_of_getElem? ho) h1 h5 h6 (List.mem_of_getElem? hw) h2 h7
        h8 h3

theorem fill_iff : Fill p cpu r g m g' ↔ ∃ y c, fill p cpu r g y c = some (m, g') := by
  constructor
  · intro h
    cases h with
    | guest h1 h2 =>
      obtain ⟨y, c, hc⟩ := Tlb.fill_iff.1 h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .guest c k, by simp [fill, hc, hk]⟩
    | extend w tb b y h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨y, .extend k b, by simp only [fill, WalkResult.table?, bind, Option.bind_some, *]; rfl⟩
    | setAccessed w tb b y h1 h2 h3 h4 h5 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨y, .setAccessed k b, by simp [fill, provided_some, WalkResult.table?, *]⟩
    | tableDirty l _ h1 h2 h3 =>
      obtain ⟨y, k, hk⟩ := dirty_iff.1 h3
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      exact ⟨y, .tableDirty l j k, by simp [fill, provided_some, *]⟩
  · rintro ⟨y, c, h⟩
    cases c <;> simp only [fill, bind, pure, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      Option.some.injEq, WalkResult.table?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    · obtain ⟨_, h1, _, h2, rfl, rfl⟩ := h
      exact .guest (Tlb.fill_iff.2 ⟨_, _, h1⟩) (List.mem_of_getElem? h2)
    · obtain ⟨w, hw, tb, h1, h2, rfl, rfl⟩ := h
      exact .extend _ _ _ _ (List.mem_of_getElem? hw) h1 h2
    · obtain ⟨w, hw, tb, h1, ⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
      exact .setAccessed _ _ _ _ (List.mem_of_getElem? hw) h1 h2 h3 h4
    · obtain ⟨_, h1, _, h2, h3, rfl⟩ := h
      exact .tableDirty _ _ (List.mem_of_getElem? h1) h3 (dirty_iff.2 ⟨_, _, h2⟩)

theorem mark_iff {n} : SetDirty p cpu r g l n m g' ↔
    ∃ y c, c.isNested = n ∧ setDirty p cpu r g y l c = some (m, g') := by
  constructor
  · intro h
    cases h with
    | guest h1 h2 h3 =>
      obtain ⟨y, c, hc⟩ := Tlb.translate_complete h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .guest c k, rfl,
        by simp [setDirty, Lookup.linear?, guardThen, h3, hc, hk]⟩
    | apart h1 h2 =>
      obtain ⟨y, i, j, hc⟩ := Tlb.mark_iff.1 h1
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
      exact ⟨y, .apart i j k, rfl, by simp [setDirty, Lookup.linear?, hc, hk]⟩
    | nested _ h1 h2 =>
      obtain ⟨y, k, hk⟩ := dirty_iff.1 h2
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      exact ⟨y, .nested j k, rfl, by simp [setDirty, *]⟩
  · rintro ⟨y, c, rfl, h⟩
    cases c <;> simp only
      [setDirty, bind, pure, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      Option.some.injEq, linear?_some] at h
    · obtain ⟨_, rfl, ⟨_, b, _⟩, h1, _, rfl, _, h2, h3, rfl, rfl⟩ := h
      exact .guest (Tlb.translate_sound h1) (List.mem_of_getElem? h2) (by simpa using h3)
    · obtain ⟨_, rfl, _, h1, _, h2, rfl, rfl⟩ := h
      exact .apart (Tlb.mark_iff.2 ⟨_, _, _, h1⟩) (List.mem_of_getElem? h2)
    · obtain ⟨_, h1, h2⟩ := h
      exact .nested _ (List.mem_of_getElem? h1) (dirty_iff.2 ⟨_, _, h2⟩)

end X86.GuestTlb

namespace X86.Mmu
variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {u u' : Mmu}
  {l : Lookup} {m : MemEvent} {e : Option MemEvent} {a : Translation}

theorem Translate.mono (le : p.Le q) : Translate p cpu isRam r u l e a u' →
    Translate q cpu isRam r u l e a u'
  | .host h o => .host (h.mono le) o
  | .guest h i => .guest (h.mono le) i

theorem Fill.mono (le : p.Le q) : Fill p cpu r u m u' → Fill q cpu r u m u'
  | .host h o => .host (h.mono le) o
  | .guest h i => .guest (h.mono le) i

theorem SetDirty.mono {n} (le : p.Le q) : SetDirty p cpu r u l n m u' → SetDirty q cpu r u l n m u'
  | .host h o => .host (h.mono le) o
  | .guest h i => .guest (h.mono le) i

/-! Outside guests these are the rules of `Tlb`. -/

theorem Translate.bare {la acc} (h : Translate p cpu isRam r u (.linear la acc) e a u')
    (o : r.inGuest = false) :
    ∃ t, Tlb.Translate p cpu isRam r la acc u.tlb e a t ∧ u' = { u with tlb := t } := by
  cases h with
  | host h => exact ⟨_, h, rfl⟩
  | guest _ i => simp [o, Lookup.linear?] at i

theorem Fill.bare (h : Fill p cpu r u m u') (o : r.inGuest = false) :
    ∃ t, Tlb.Fill p cpu r u.tlb m t ∧ u' = { u with tlb := t } := by
  cases h with
  | host h => exact ⟨_, h, rfl⟩
  | guest _ i => simp [o] at i

theorem SetDirty.bare {n} (h : SetDirty p cpu r u l n m u') (o : r.inGuest = false) :
    ∃ la acc t, Tlb.SetDirty p cpu r la acc u.tlb m t ∧ u' = { u with tlb := t } := by
  cases h with
  | host h => exact ⟨_, _, _, h, rfl⟩
  | guest _ i => simp [o] at i

theorem Evict.subset (h : Evict u u') : ∀ w ∈ u'.tlb, w ∈ u.tlb := by
  cases h with
  | host _ _ _ held => exact fun _ m => held ▸ List.mem_append.2 ((List.mem_append.1 m).imp_right (.tail _))
  | _ => exact fun _ => id

theorem entries_bare {la acc b level} (h : (b, level) ∈ u.entries cpu r la acc)
    (o : r.inGuest = false) : ∃ w ∈ u.tlb.lookup r la, ∃ table, w.result = .table table ∧
      b = w.entryAddress table la ∧ level = w.level := by
  simp only [entries, o, Tlb.entries, Bool.false_eq_true, if_false, List.mem_filterMap] at h
  obtain ⟨w, held, h⟩ := h
  split at h <;> cases h
  exact ⟨w, held, _, ‹_›, rfl, rfl⟩

theorem _root_.X86.ReadAhead.Step.mono (le : p.Le q) {la acc old x}
    (h : ReadAhead.Step p cpu isRam r la acc u old m u' x) :
    ReadAhead.Step q cpu isRam r la acc u old m u' x := by
  cases h with
  | watch _ _ _ h => exact .watch _ _ _ h
  | fill _ _ _ h1 h2 => exact .fill _ _ _ h1 (h2.mono le)
  | dirty _ _ _ h1 h2 => exact .dirty _ _ _ h1 (h2.mono le)
  | read _ _ _ _ _ _ _ h1 h2 h3 => exact .read _ _ _ _ _ _ _ h1 h2 h3

theorem _root_.X86.ReadAhead.step_iff {la acc old x} :
    ReadAhead.Step p cpu isRam r la acc u old m u' x ↔
    ∃ c, ReadAhead.step p cpu isRam r la acc u old c = some (m, u', x) := by
  constructor
  · intro h
    cases h with
    | watch b level e h =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h
      exact ⟨.watch k e, by simp [ReadAhead.step, *]⟩
    | fill y _ _ h1 h2 =>
      cases h2 with
      | host h2 =>
        obtain ⟨e, a, h⟩ := Tlb.fill_iff.1 h2
        exact ⟨.fill e a, by simp [ReadAhead.step, guardThen, *]⟩
      | guest h2 =>
        obtain ⟨e, a, h⟩ := GuestTlb.fill_iff.1 h2
        exact ⟨.guestFill e a, by simp [ReadAhead.step, guardThen, *]⟩
    | dirty y _ _ h1 h2 =>
      cases h2 with | guest h2 =>
      obtain ⟨e, a, _, h⟩ := GuestTlb.mark_iff.1 h2
      exact ⟨.dirty e a, by simp [ReadAhead.step, guardThen, *]⟩
    | read y w la b values missed code h0 h1 h2 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨.read k la values missed code, by simp [ReadAhead.step, provided_some, *]⟩
  · rintro ⟨c, h⟩
    cases c <;> simp only [ReadAhead.step, bind, pure, Option.bind_eq_some_iff, provided_some,
      Prod.mk.injEq, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true', leb_iff] at h
    · obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      exact .watch _ _ _ (List.mem_of_getElem? hw)
    · obtain ⟨y, h0, z, h1, g, rfl, rfl, rfl⟩ := h
      exact .fill _ _ _ h0 (.host (Tlb.fill_iff.2 ⟨_, _, h1⟩) g)
    · obtain ⟨y, h0, z, h1, g, rfl, rfl, rfl⟩ := h
      exact .fill _ _ _ h0 (.guest (GuestTlb.fill_iff.2 ⟨_, _, h1⟩) g)
    · obtain ⟨y, h0, z, h1, g, rfl, rfl, rfl⟩ := h
      exact .dirty _ _ _ h0 (.guest (GuestTlb.mark_iff.2 ⟨_, _, g.2, h1⟩) g.1)
    · obtain ⟨y, h0, w, hw, h2, rfl, rfl, rfl⟩ := h
      exact .read _ _ _ _ _ _ _ h0 (List.mem_of_getElem? hw) (by simp [h2])

def _root_.X86.MemEvent.paging : MemEvent → Bool
  | .walkRead _ _ | .walkUpdate _ => true
  | _ => false

theorem placed_paging {g : GuestTlb} {r e e'} (h : e' ∈ g.places r e) :
    e'.paging = e.paging := by
  simp only [GuestTlb.places] at h
  split at h
  · cases List.mem_singleton.1 h; rfl
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    cases e <;> rfl

theorem guest_paging {p cpu ram r g l e a g'}
    (h : GuestTlb.Translate p cpu ram r g l (some e) a g') :
    e.paging = true := by
  cases h with
  | nested _ _ h => cases h; rfl
  | markRefused => rfl
  | @pageFault _ _ x _ _ _ h placed =>
    cases x <;> simp only [GuestTlb.placesOf, List.mem_map, Option.some.injEq, exists_eq_right,
      List.mem_singleton, reduceCtorEq, List.mem_ite_nil_right] at placed
    replace placed := placed.2
    generalize Translation.pageFault _ = a at h
    cases h <;> exact placed_paging placed

theorem Translate.paging {l a} (h : Translate p cpu isRam r u l (some m) a u') :
    m.paging = true := by
  obtain ⟨h⟩ | ⟨h⟩ := h
  · cases h <;> rfl
  · exact guest_paging h

theorem Fill.paging (h : Fill p cpu r u m u') : m.paging = true := by
  obtain ⟨h⟩ | ⟨h⟩ := h
  · cases h <;> rfl
  cases h with
  | guest h placed => cases h <;> exact placed_paging placed
  | tableDirty _ _ _ _ h => cases h <;> rfl
  | _ => rfl

theorem SetDirty.paging {l b} (h : SetDirty p cpu r u l b m u') : m.paging = true := by
  obtain ⟨h⟩ | ⟨h⟩ := h
  · cases h; rfl
  cases h with
  | guest h placed => cases h <;> exact placed_paging placed
  | apart h placed => cases h; exact placed_paging placed
  | nested _ _ h => cases h <;> rfl

end X86.Mmu
