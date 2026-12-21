-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Portable
public import X86.Proofs.Encode.Sound

/-! More features keep a form valid, and some form is valid in every variation. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {c d : Dialect} {f : Form}

theorem long_eq (e : d.mode.codeSize = c.mode.codeSize) : d.is64Bit = c.is64Bit := by
  unfold Dialect.is64Bit
  revert e; cases d.mode <;> cases c.mode <;> decide

/-- The form does not ask for Intel. -/
def Form.Neutral (f : Form) : Prop :=
  f.variant.conditions.all (· != .intel) ∧ ∃ E, f.operands.needs.all (Need.steady E)

structure Above (f : Form) (d c : Dialect) : Prop where
  more : d.Extends c
  vendor : d.cpu.vendor = c.cpu.vendor ∨ c.cpu.vendor = .intel ∧ f.Neutral
  segments : d.allSegments = c.allSegments ∨ c.allSegments = false ∧ f.operands.noTrack = false

namespace Above
variable (a : Above f d c)
include a

theorem long : d.is64Bit = c.is64Bit := long_eq a.more.codeSize

theorem head : f.head d = f.head c := by
  rcases a.segments with e | ⟨-, e⟩ <;> simp only [Form.head, a.more.codeSize, e, a.long] <;> rfl

theorem apx : c.apx = true → d.apx = true := by
  have := a.more.features .apx
  have := a.more.apx
  simp only [Dialect.apx, a.long]
  grind

theorem meets (x : When) (k : d.cpu.vendor = c.cpu.vendor ∨ c.cpu.vendor = .intel ∧ x ≠ .intel) :
    f.meets c x = true → f.meets d x = true := by
  have := a.more.features
  have := a.more.avx10
  have := a.apx
  have wide (w b) : wAllows d w b = wAllows c w b := by cases b <;> simp only [wAllows, a.long]
  cases x <;>
    simp only [Form.meets, a.head, a.long, CpuModel.hasQuirk, Quirk.vendor, Bool.or_eq_true,
      leb_iff] <;> grind

theorem grants (n : Need)
    (k : d.cpu.vendor = c.cpu.vendor ∨ c.cpu.vendor = .intel ∧ ∃ E, n.steady E) :
    n.lasts = true → f.grants c n = true → f.grants d n = true := by
  have := a.meets
  have : stable .intel = false := rfl
  cases n <;> simp only [Form.grants, Need.lasts, Need.steady, a.head] at * <;> grind

theorem fits (h : Head) (r : RegField) : r.fits c h = true → r.fits d h = true := by
  have := a.apx
  cases r <;> simp only [RegField.fits] <;> grind

theorem headValid (h : Head) : headValid c h = true → headValid d h = true := by
  have := a.apx
  have := a.more.features .avx512f
  have := a.more.vex
  have := a.segments
  simp only [Encode.headValid, escapeValid, a.long]
  cases h.encoding <;> grind

theorem valid (l : f.operands.needs.all Need.lasts = true) :
    f.valid c = true → f.valid d = true := by
  simp only [Form.valid, a.head, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at l ⊢
  exact fun ⟨⟨⟨⟨⟨⟨⟨p, q⟩, r⟩, s⟩, t⟩, u⟩, v⟩, w⟩ =>
    ⟨⟨⟨⟨⟨⟨⟨a.headValid _ p, fun x m => a.meets x (a.vendor.imp_right (.imp_right fun k =>
        bne_iff_ne.1 (List.all_eq_true.1 k.1 x m))) (q x m)⟩,
      fun x m => a.grants x (a.vendor.imp_right (.imp_right fun k =>
        k.2.imp fun _ k => List.all_eq_true.1 k x m)) (l x m) (r x m)⟩,
      fun x m => a.fits _ x (s x m)⟩, fun x m => a.fits _ x (t x m)⟩, u⟩, v⟩, w⟩

end Above

theorem valid_of_bytes {n bs} (e : f.bytes n c = some bs) : f.valid c = true := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  grind

theorem bytes_of_valid (mode : d.mode.codeSize = c.mode.codeSize) (v : f.valid d = true) {n bs}
    (e : f.bytes n c = some bs) : f.bytes n d = some bs := by
  have head : headBytes (f.head d) = headBytes (f.head c) := by
    cases n : f.operands.noTrack <;> simp only [Form.head, mode, n] <;> rfl
  have same : f.operandBytes n d = f.operandBytes n c := by
    simp only [Form.operandBytes, long_eq mode, mode]; rfl
  rw [Form.bytes, valid_of_bytes e] at e
  rw [Form.bytes, v, head, same]
  exact e

theorem lastingNeeds {n i bs} (a : Above f d c) (m : f ∈ lastingForms i)
    (v : f.valid c = true) {b : Dialect}
    (mode : d.mode.codeSize = b.mode.codeSize) (e : f.bytes n b = some bs) :
    bs ∈ (forms i).filterMap (Form.bytes n d) :=
  List.mem_filterMap.2
    ⟨f, (List.mem_filter.1 m).1, bytes_of_valid mode (a.valid (List.mem_filter.1 m).2 v) e⟩

abbrev vary (base : Dialect) (v : Vendor) (s : Bool) : Dialect :=
  { base with cpu.vendor := v, allSegments := s }

theorem above_variation {base} (x : d.Extends base) : ∃ c ∈ variations base, ∀ f, Above f d c :=
  ⟨vary base d.cpu.vendor d.allSegments,
    by cases d.cpu.vendor <;> cases d.allSegments <;> simp [variations],
    fun _ => ⟨⟨x.1, x.2, x.3, x.4, x.5⟩, .inl rfl, .inl rfl⟩⟩

theorem encodings_of_portable {base i bs} (x : d.Extends base) (m : bs ∈ portableEncodings base i) :
    bs ∈ encodings d i := by
  obtain ⟨n, width, m⟩ := List.mem_flatMap.1 m
  refine List.mem_flatMap.2 ⟨n, width, ?_⟩
  obtain ⟨f, m, e⟩ := List.mem_filterMap.1 m
  obtain ⟨e, all⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨c, k, a⟩ := above_variation x
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 all c k) with v | o
  · exact lastingNeeds (a f) m v x.codeSize e
  · obtain ⟨g, m, e⟩ := List.mem_filterMap.1 (List.contains_iff_mem.1 o)
    exact lastingNeeds (a g) m (valid_of_bytes e) (a g).more.codeSize e

theorem portable_of_valid {base i n bs} (width : n ∈ [0, 1, 2]) (m : f ∈ lastingForms i)
    (v : (variations base).all (f.valid ·) = true) (e : f.bytes n base = some bs) :
    bs ∈ portableEncodings base i :=
  List.mem_flatMap.2 ⟨n, width, List.mem_filterMap.2 ⟨f, m, Option.filter_eq_some_iff.2
    ⟨e, List.all_eq_true.2 fun c k => Bool.or_eq_true_iff.2 (.inl (List.all_eq_true.1 v c k))⟩⟩⟩

theorem extends_baseline {features} (e : features.all d.cpu.has = true) :
    d.Extends (baseline d.mode features) :=
  have more : ∀ x, (baseline d.mode features).cpu.has x = true → d.cpu.has x = true :=
    fun x m => List.all_eq_true.1 e x (List.contains_iff_mem.1 m)
  ⟨rfl, id, more, by
    unfold CpuModel.avx10Version
    split
    · split
      · rw [more .avx10v2 ‹_›, more .avx10 ‹_›]; exact Nat.le_max_right _ _
      · exact Nat.zero_le _
    · exact Nat.zero_le _, nofun⟩

/-! Portable bytes exist -/

variable {base : Dialect} {i : Instr} {bs : List Byte} {E : Slots}

theorem extends_vary {v s w t} : (vary base v s).Extends (vary base w t) :=
  ⟨rfl, id, fun _ => id, Nat.le_refl _, id⟩

def Everywhere (base : Dialect) (i : Instr) : Prop :=
  ∃ bs, ∀ v s, ∃ f ∈ forms i, f.operands.needs.all Need.lasts ∧ f.bytes 0 (vary base v s) = some bs

theorem Everywhere.portable : Everywhere base i →
    ∃ f ∈ lastingForms i, (portableBytes base i 0 f).isSome := fun ⟨bs, h⟩ => by
  obtain ⟨f, m, l, e⟩ := h base.cpu.vendor base.allSegments
  refine ⟨f, List.mem_filter.2 ⟨m, l⟩, Option.isSome_iff_exists.2 ⟨bs, Option.filter_eq_some_iff.2
    ⟨e, List.all_eq_true.2 fun c k => Bool.or_eq_true_iff.2 (.inr ?_)⟩⟩⟩
  obtain ⟨v, -, k⟩ := List.mem_flatMap.1 k
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 k
  obtain ⟨g, m, l, e⟩ := h v s
  exact List.contains_iff_mem.2 (List.mem_filterMap.2 ⟨g, List.mem_filter.2 ⟨m, l⟩, e⟩)

theorem Only.steady (l : Only E f.operands) (e : f.bytes 0 c = some bs) :
    f.operands.needs.all (Need.steady E) := by
  have := valid_of_bytes e
  have : Encode.marked E f.operands := (Bool.or_eq_true_iff.1 l.marked).resolve_left fun k => by
    obtain ⟨x, m, k⟩ := List.any_eq_true.1 k
    have : f.grants c x := by simp_all [Form.valid]
    cases x <;> first | cases k; done | cases this
  simp_all [Encode.marked]

theorem Only.lasts (l : Only E f.operands) (e : f.bytes 0 c = some bs) (k : !E.contains .fails) :
    f.operands.needs.all Need.lasts :=
  List.all_eq_true.2 fun x m => by
    have := List.all_eq_true.1 (l.steady e) x m
    cases x <;> simp_all [Need.steady, Need.lasts]

/-- Intel with few segments allows the least. -/
theorem spread (l : Only E f.operands) (k : !E.contains .fails && !E.contains .noTrack)
    (n : f.variant.conditions.all (· != .intel)) (e : f.bytes 0 (vary base .intel false) = some bs)
    (v s) : f.operands.needs.all Need.lasts ∧ f.bytes 0 (vary base v s) = some bs :=
  have ⟨k, t⟩ := Bool.and_eq_true_iff.1 k
  ⟨l.lasts e k, bytes_of_valid extends_vary.codeSize (Above.valid ⟨extends_vary,
    .inr ⟨rfl, n, E, l.steady e⟩, .inr ⟨rfl, l.clear (s := .noTrack) (·.noTrack) false rfl
      ((Bool.not_eq_true' _).mp t)⟩⟩ (l.lasts e k) (valid_of_bytes e)) e⟩

theorem Everywhere.of (m : f ∈ forms i) (l : Only E f.operands)
    (k : !E.contains .fails && !E.contains .noTrack) (n : f.variant.conditions.all (· != .intel))
    (e : f.bytes 0 (vary base .intel false) = some bs) : Everywhere base i :=
  ⟨bs, fun v s => ⟨f, m, spread l k n e v s⟩⟩

/-- Each extension has a form. -/
def Somewhere (base : Dialect) (i : Instr) : Prop :=
  ∀ d : Dialect, d.Extends base → ∃ f ∈ forms i, ∃ bs, f.bytes 0 d = some bs

theorem Somewhere.single (h : Somewhere base i) {g} (one : forms i = [g]) (m : f ∈ forms i)
    (l : f.operands.needs.all Need.lasts) (e : f.bytes 0 (vary base .intel false) = some bs) :
    Everywhere base i := by
  refine ⟨bs, fun v s => ⟨f, m, l, ?_⟩⟩
  obtain ⟨_, k, _, x⟩ := h (vary base v s) extends_vary
  rw [one, List.mem_singleton] at m k
  exact bytes_of_valid extends_vary.codeSize (m ▸ k ▸ valid_of_bytes x) e

theorem Somewhere.skinit (h : Somewhere base (.svm .skinit)) : Everywhere base (.svm .skinit) := by
  obtain ⟨f, m, _, e⟩ := h
    { vary base .intel false with cpu.features := fun x => x == .svmLock || base.cpu.has x }
    ⟨rfl, id, fun _ e => Bool.or_eq_true_iff.2 (.inr e), Nat.le_refl _, id⟩
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · exact .of (.head _) .blank rfl rfl e
  · simpa [Form.valid, join, Operands.merge, needing, Form.grants, Form.meets, CpuModel.has]
      using valid_of_bytes e

theorem Somewhere.tdcall : ¬Somewhere base (.confidential .tdcall) := fun h => by
  obtain ⟨f, m, _, e⟩ := h
    { vary base .intel false with cpu.features := fun x => x == .hypervisor || base.cpu.has x }
    ⟨rfl, id, fun _ e => Bool.or_eq_true_iff.2 (.inr e), Nat.le_refl _, id⟩
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
    simpa [Form.valid, join, Operands.merge, needing, Form.grants, Form.meets, CpuModel.has,
      CpuModel.hasQuirk, Quirk.vendor] using valid_of_bytes e

def wordForm (cs : List When) (o : Operands) : Form :=
  ⟨0x63, ⟨.legacy, cs ++ [.only64, .w .w0, .memory], .unscaled⟩, o⟩

/-- The two vendors' forms of MOVSXD have the same bytes. -/
theorem Everywhere.twins {o} (m : wordForm [.intel] o ∈ forms i) (n : wordForm [.amd] o ∈ forms i)
    (l : Only E o) (k : !E.contains .fails && !E.contains .noTrack)
    (e : (wordForm [.intel] o).bytes 0 (vary base .intel false) = some bs) : Everywhere base i :=
  ⟨bs, fun
    | .intel, s => ⟨_, m, spread (f := wordForm [] o) l k rfl e .intel s⟩
    | .amd, s => ⟨_, n, spread (f := wordForm [] o) l k rfl e .amd s⟩⟩

theorem neutral_extendRax {sz dst half src} :
    (extendRax sz dst half src).all (·.variant.conditions.all (· != .intel)) := by
  unfold extendRax onlyIf
  split <;> first | rfl | split <;> rfl

theorem Somewhere.extend {sz dst half src} (good : Good i (forms i)) (h : Somewhere base i)
    (is : i = .move (.extend .signed sz dst half src)) : Everywhere base i := by
  subst is
  obtain ⟨f, m, bs, e⟩ := h (vary base .intel false) extends_vary
  obtain ⟨E, l, k⟩ := good.slots f m
  cases n : f.variant.conditions.all (· != .intel); rotate_left; · exact .of m l k n e
  have own := (List.mem_append.1 m).resolve_left fun x =>
    nomatch n.symm.trans (List.all_eq_true.1 neutral_extendRax f x)
  have same : f = wordForm [.intel] (join [opSize sz, regGpr dst, rm src]) ∧
      (wordForm [.amd] f.operands ∈ extend sz [regGpr dst, rm src] .signed half ∨
        sz = .b16 ∧ half = .b16) := by
    cases sz <;> cases half <;> simp [Encode.extend, extendDouble, movsxd, op, onlyIf] at own <;>
      rcases own with rfl | rfl | rfl | rfl <;>
      simp [Encode.extend, extendDouble, movsxd, op, onlyIf, wordForm] at n ⊢
  obtain ⟨rfl, twin | ⟨rfl, rfl⟩⟩ := same
  · exact .twins m (List.mem_append_right _ twin) l k e
  obtain ⟨g, m, bs, e⟩ := h (vary base .amd false) extends_vary
  obtain ⟨E, l, k⟩ := good.slots g m
  have v := valid_of_bytes e
  have m' := m
  rcases src with ⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ <;> rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;>
    first
    | exact .of m' l k rfl e
    | simp [Form.valid, Form.meets, CpuModel.hasQuirk, Quirk.vendor] at v

theorem Somewhere.everywhere (good : Good i (forms i)) (h : Somewhere base i) :
    Everywhere base i := by
  obtain ⟨f, m, bs, e⟩ := h (vary base .intel false) extends_vary
  obtain ⟨E, l, k⟩ := good.slots f m
  unfold Encode.portable at k
  split at k
  · exact h.skinit
  · exact nomatch h.tdcall
  · exact h.single rfl m (l.lasts e k) e
  · exact h.single rfl m (l.lasts e k) e
  · exact h.extend good rfl
  · exact .of m l (Bool.and_eq_true_iff.1 k).1 (Bool.and_eq_true_iff.1 k).2 e

end X86.Encode
