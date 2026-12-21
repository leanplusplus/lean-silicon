-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Paging

/-! The rules of paging and interrupts: monotone in the profile, and equal to their interpreter. -/

@[expose] public section
namespace X86

theorem provided_some {α : Type} {b : Bool} {a c : α} :
    guardThen b a = some c ↔ b = true ∧ a = c := by
  cases b <;> simp [guardThen]

theorem WalkResult.table?_some {f : WalkResult} {x : PhysFrame} : f.table? =
    some x ↔ f = .table x := by
  cases f <;> simp [WalkResult.table?]

theorem WalkResult.page?_some {f : WalkResult} {x : Page} : f.page? = some x ↔ f = .page x := by
  cases f <;> simp [WalkResult.page?]

variable {p q : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {la : Bits 64}
  {acc : Access} {t t' : Tlb} {m : MemEvent} {e : Option MemEvent} {a : Translation}

theorem Tlb.Fill.mono (le : p.Le q) (h : Tlb.Fill p cpu r t m t') : Tlb.Fill q cpu r t m t' := by
  cases h with
  | extend => apply Tlb.Fill.extend <;> assumption
  | setAccessed => apply Tlb.Fill.setAccessed <;> assumption
  | failEarly _ _ _ _ h a b c =>
    exact .failEarly _ _ _ _
      (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_left (le _ _))) a b c

theorem Tlb.Translate.mono (le : p.Le q) (h : Tlb.Translate p cpu isRam r la acc t e a t') :
    Tlb.Translate q cpu isRam r la acc t e a t' := by
  cases h with
  | unpaged h => exact .unpaged h
  | tableOutsideRam _ _ _ h1 h2 h3 => exact .tableOutsideRam _ _ _ h1 h2 h3
  | hit _ _ h1 h2 h3 h4 h5 => exact .hit _ _ h1 h2 h3 h4 h5
  | setDirty _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 => exact .setDirty _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7
  | fault _ _ _ _ h1 h2 h3 => exact .fault _ _ _ _ h1 h2 h3
  | stalePermissions _ _ h0 h1 h2 h3 h4 => exact .stalePermissions _ _ (le _ _ h0) h1 h2 h3 h4
  | staleFailure _ _ h1 h2 h3 h4 => exact .staleFailure _ _ h1 h2 h3 h4

theorem Tlb.SetDirty.mono (le : p.Le q) :
    Tlb.SetDirty p cpu r la acc t m t' → Tlb.SetDirty q cpu r la acc t m t'
  | .dirty _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    .dirty _ _ _ _ _ _ (le _ _ h0) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

theorem Tlb.fill_iff : Tlb.Fill p cpu r t m t' ↔ ∃ x c, Tlb.fill p cpu r t x c = some (m, t') := by
  constructor
  · intro h
    cases h with
    | extend w tb la x h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨x, .extend k la, by simp [Tlb.fill, provided_some, WalkResult.table?, *]⟩
    | setAccessed w tb la x h1 h2 h3 h4 h5 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨x, .setAccessed k la, by simp [Tlb.fill, provided_some, WalkResult.table?, *]⟩
    | failEarly w tb la x h0 h1 h2 h3 =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
      exact ⟨x, .extend k la, by simp only [Tlb.fill, bind, hk, Option.bind_some, h0, h2, h3]; rfl⟩
  · rintro ⟨x, c, h⟩
    cases c <;> simp only [Tlb.fill, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
      WalkResult.table?_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    · obtain ⟨w, hw, tb, h1, h2, rfl, rfl⟩ := h
      cases hf : (w.next cpu r _ x).failed
      · exact .extend _ _ _ _ (List.mem_of_getElem? hw) h1 hf
      · exact .failEarly _ _ _ _ (by simpa [hf] using h2) (List.mem_of_getElem? hw) h1 hf
    · obtain ⟨w, hw, tb, h1, ⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
      exact .setAccessed _ _ _ _ (List.mem_of_getElem? hw) h1 h2 h3 h4

theorem Tlb.translate_sound {x : PageEntry} {c : TranslateOracle}
    (h : Tlb.translate p cpu isRam r la acc t x c = some (e, a, t')) :
    Tlb.Translate p cpu isRam r la acc t e a t' := by
  cases c <;> simp only [Tlb.translate, bind, pure, Option.bind_eq_some_iff, provided_some,
    Prod.mk.injEq, Option.some.injEq, WalkResult.table?_some, WalkResult.page?_some,
    Bool.and_eq_true,
    Bool.not_eq_true'] at h
  · obtain ⟨h, rfl, rfl, rfl⟩ := h; exact .unpaged h
  · obtain ⟨w, hw, y, h, rfl, rfl, rfl⟩ := h
    have hw := List.mem_of_getElem? hw
    unfold Tlb.consult at h
    split at h <;> simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', reduceCtorEq] at h
    · obtain ⟨h, rfl⟩ := h
      cases hf : w.failed
      · simp only [hf, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
        exact .stalePermissions _ _ h.1 hw hf h.2 ‹_›
      · exact .staleFailure _ _ hw hf (by simpa [hf] using h) ‹_›
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, rfl⟩ := h; exact .hit _ _ hw ‹_› h0 h1 h2
    · obtain ⟨h, rfl⟩ := h; exact .tableOutsideRam _ _ _ hw ‹_› h
  · obtain ⟨w, hw, tb, h1, pg, h2, ⟨⟨h3, h4⟩, h5⟩, rfl, rfl, rfl⟩ := h
    exact .setDirty _ _ _ _ _ (List.mem_of_getElem? hw) h1 h3 h4 rfl h2 h5
  · obtain ⟨w, hw, tb, h1, cause, h2, rfl, rfl, rfl⟩ := h
    exact .fault _ _ _ _ (List.mem_of_getElem? hw) h1 h2
  · obtain ⟨w, hw, tb, h1, h2, rfl, rfl, rfl⟩ := h
    exact .tableOutsideRam _ _ _ (List.mem_of_getElem? hw) h1 h2
  all_goals cases h

theorem Tlb.translate_complete (h : Tlb.Translate p cpu isRam r la acc t e a t') :
    ∃ x c, Tlb.translate p cpu isRam r la acc t x c = some (e, a, t') := by
  cases h with
  | unpaged h => exact ⟨0, .noWalk, by simp [Tlb.translate, provided_some, h]⟩
  | tableOutsideRam w tb other h1 h2 h3 =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    refine ⟨0, .outsideRam k other, ?_⟩
    simp only [Tlb.translate, WalkResult.table?, bind, hk, Option.bind_some, h2, h3]
    rfl
  | hit w pg h1 h2 h0 h3 h4 =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    have hf : w.faultCause r acc = none := by
      simp only [Walk.permits, Bool.and_eq_true, Option.isNone_iff_eq_none] at h3; exact h3.2
    refine ⟨0, .cached k, ?_⟩
    simp only [Tlb.translate, Tlb.consult, bind, hk, Option.bind_some, hf, h0, h2, h3, h4]
    rfl
  | setDirty w _ tb pg x h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    subst h5
    exact ⟨x, .setDirty k, by
      simp [Tlb.translate, provided_some, WalkResult.table?, WalkResult.page?, *]⟩
  | fault w tb x cause h1 h2 h3 =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    exact ⟨x, .fault k, by simp [Tlb.translate, WalkResult.table?, *]⟩
  | stalePermissions w cause h0 h1 h2 h3 h4 =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    exact ⟨0, .cached k, by simp [Tlb.translate, Tlb.consult, guardThen, *]⟩
  | staleFailure w cause h1 h2 h3 h4 =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    refine ⟨0, .cached k, ?_⟩
    simp only [Tlb.translate, Tlb.consult, bind, hk, Option.bind_some, h2, h3, h4]
    rfl

theorem Tlb.mark_iff : Tlb.SetDirty p cpu r la acc t m t' ↔
    ∃ x j k, Tlb.setDirty p cpu r la acc t x j k = some (m, t') := by
  simp only [Tlb.setDirty, bind, Option.bind_eq_some_iff, provided_some, Prod.mk.injEq,
    WalkResult.table?_some, WalkResult.page?_some, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨o, w, tb, pg, now, x, h0, h1, h2, h3, h4, hp, h5, h6, h7, h8, h9, h10⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h6
    exact ⟨x, j, k, o, hj, pg, h2, w, hk, tb, h7, now, h9,
      ⟨⟨⟨⟨⟨⟨h0, h3⟩, h4⟩, hp⟩, h5⟩, h8⟩, h10⟩, rfl, rfl⟩
  · rintro ⟨x, j, k, o, ho, pg, h2, w, hw, tb, h7, now, h9,
      ⟨⟨⟨⟨⟨⟨h0, h3⟩, h4⟩, hp⟩, h5⟩, h8⟩, h10⟩, rfl, rfl⟩
    exact .dirty _ _ _ _ _ _ h0 (List.mem_of_getElem? ho) h2 h3 h4 hp h5 (List.mem_of_getElem? hw)
      h7 h8 h9 h10

theorem accept_iff {p : Profile} {r : Regs} {a a' : Apic} {ev : Accepted} :
    Accept p r a ev a' ↔ ∃ x, accept p r a x = some (ev, a') := by
  constructor
  · intro h
    cases h with
    | external => exact ⟨.vector, by simp [accept, provided_some, *]⟩
    | earlier _ v => exact ⟨.earlier v, by simp_all [accept, provided_some]⟩
    | spurious => exact ⟨.vector, by simp [accept, provided_some, *]⟩
    | extInt => exact ⟨.extInt, by simp [accept, provided_some, *]⟩
    | nmi => exact ⟨.nmi, by simp [accept, provided_some, *]⟩
    | user => exact ⟨.user, by simp [accept, provided_some, *]⟩
    | init => exact ⟨.init, by simp [accept, provided_some, *]⟩
    | ignoredInit => exact ⟨.ignoredInit, by simp [accept, provided_some, *]⟩
    | sipi => exact ⟨.sipi, by simp [accept, provided_some, *]⟩
    | diverted x => exact ⟨.diverted x, by simp [accept, provided_some, *]⟩
  · rintro ⟨x, h⟩
    cases x <;> simp only [accept, bind, Option.bind_eq_some_iff, provided_some, Bool.and_eq_true,
      Bool.not_eq_true', Prod.mk.injEq] at h
    · obtain ⟨⟨h0, h1⟩, rfl, rfl⟩ := h; exact .init h0 h1
    · obtain ⟨⟨⟨h0, h1⟩, h2⟩, rfl, rfl⟩ := h; exact .ignoredInit h0.1 h0.2 h1 h2
    · obtain ⟨v, h1, ⟨h0, h2⟩, rfl, rfl⟩ := h; exact .sipi v h0 h1 h2
    · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h; exact .nmi h1 h2
    · obtain ⟨v, hv, h1, rfl, rfl⟩ := h; exact .extInt v h1 hv
    · split at h <;>
        simp only [Option.bind_eq_some_iff, provided_some, Bool.and_eq_true, Prod.mk.injEq] at h
      · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h; exact .spurious h1 ‹_› h2
      · obtain ⟨v, hv, h1, rfl, rfl⟩ := h; exact .external v h1 hv (by simp_all)
    · obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h; exact .user h1 h2
    · obtain ⟨v, hv, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, rfl, rfl⟩ := h
      exact .earlier v _ h0 h1 hv h2 h3 h4
    · obtain ⟨h1, rfl, rfl⟩ := h; exact .diverted _ h1

theorem Accept.mono {p q : Profile} {r a e b}
    (le : p.allows .earlierVectorFirst → q.allows .earlierVectorFirst) (h : Accept p r a e b) :
    Accept q r a e b := by
  cases h with
  | earlier top v x a b c d e => exact .earlier top v (le x) a b c d e
  | _ => constructor <;> assumption

end X86
