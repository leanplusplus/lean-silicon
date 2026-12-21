-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Complete

/-! From a selected line and its reader to the whole decoder. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {f : Form} {c : Ctx f} {p : Pos} {E : Slots}
attribute [local simp] Form.segmentFits Form.broadcastFits Form.roundingFits

def shapeOf (E : Slots) (v : Variant) : Shape :=
  if E.contains .operand then .operand else if (rmOf v).isSome then .fixed else .bare

/-- LES, LDS and BOUND. -/
def isFarLoad (E : Slots) (key : Nat) (v : Variant) : Bool :=
  [0xC4, 0xC5, 0x62].contains key && v.encoding == .legacy && v.conditions.contains .not64 &&
    E.contains .notReg

def noLength (E : Slots) (v : Variant) : Bool :=
  !E.contains .length && !E.contains .static && firstLength v == .v128

def scalarOpcodes (p : MandatoryPrefix) : List Nat :=
  if p.rep == .none then [0x2E, 0x2F] else
    [0x10, 0x11, 0x2A, 0x2C, 0x2D, 0x51, 0x58, 0x59, 0x5A, 0x5C, 0x5D, 0x5E, 0x5F, 0xC2]

def opcodeOk (E : Slots) (key : Nat) (v : Variant) : Bool :=
  let map := mapOf key
  let p := prefixIn v.conditions
  256 * [0, 0x0F, 0x0F38, 0x0F3A].getD map map + key % 256 == key && map <ᵇ 8 &&
    (v.encoding != .legacy || map <ᵇ 4) && (v.encoding != .vex || map != 4) &&
    (startsOpcode (v.conditions.contains .not64) v.encoding map (key % 256) || isFarLoad E key v) &&
    ![0x0FB9, 0x0FFF].contains key && (key != 0x0FAE || v.encoding == .legacy || p != .p66) &&
    (v.encoding != .vex || map != 1 || !(scalarOpcodes p).contains (key % 256) ||
      !E.contains .length && firstLength v == .v128)

def suits (E : Slots) (code low : Nat) (v : Variant) : Bool :=
  (!E.contains .modrm || shapeOf E v != .bare) && !(E.contains .immFirst && E.contains .operand) &&
    (!E.contains .rm || shapeOf E v != .fixed) &&
    (!E.contains .size || plainSize (mapOf (code + low)) v) && code % align E == 0 &&
    (!E.contains .rep || v.encoding == .legacy) && (!E.contains .noLength || noLength E v) &&
    (!E.contains .vsib || !E.contains .vvvv || v.encoding != .evex) &&
    (!E.contains .long || longOnly v)

def factIf (b : Bool) (c : When) (value : Bool) : Facts := if b then [(c, value)] else []

/-- What holds whatever the prefixes. -/
def plainFacts (E : Slots) (v : Variant) : Facts :=
  (v.conditions.filter (!isPrefix ·)).map (·, true) ++
    factIf (!E.contains .w && !v.conditions.any setsW) (.w .w0) true ++
    factIf (!E.contains .lock) .locked false ++ factIf (!E.contains .rm) .rexB false ++
    factIf (!E.contains .memory) .register true ++ factIf (E.contains .notReg) .memory true ++
    factIf (!E.contains .reg) (.digit (digitOf v % 8)) true

def factsOf (E : Slots) (v : Variant) : Facts :=
  v.conditions.map (·, true) ++ plainFacts E v ++
    factIf (!E.contains .rep && !E.contains .size) (.mandatory (prefixIn v.conditions)) true ++
    factIf (!E.contains .rep && (prefixIn v.conditions).rep == .none) .noRep true

def select (E : Slots) (extra : Nat → Facts) :
    Row → (low : Nat) → Option (List (TupleType × DecodeM Instr))
  | (code, v), low =>
    if opcodeOk E (code + low) v && suits E code low v then
      possible (factsOf E v ++ extra low) (v.encoding != .legacy && mapOf (code + low) != 4)
        (E.contains .size) (shapeOf E v) (linesAt (code + low) v.encoding)
    else none

def fill (x : α) (xs : Option (List α)) : Option (List α) := some ((xs.getD []).map fun _ => x)

/-- Every line that can fit has this reader. Proved by evaluation. -/
structure Selects (E : Slots) (extra : Nat → Facts) (read : DecodeM Instr) (rows : List Row) :
    Prop where
  eq : rows.map (fun r => (lows E).map (select E extra r)) =
    rows.map fun r => (lows E).map fun low => fill (r.2.tuple, read) (select E extra r low)

/-- Some AMD processors ignore EVEX.b or prefixes of `0F 01`. That reading cannot end early if it
is not tried, if ModRM is the last byte, or if no line fits. -/
def calm (E : Slots) (r : Row) : Bool :=
  (!E.contains .rounding || !E.contains .imm || r.2.encoding != .evex) &&
    (0x0F01 <ᵇ r.1 || r.1 + 15 <ᵇ 0x0F01 || !E.contains .low && r.2.encoding == .legacy &&
      (r.1 != 0x0F01 || !E.contains .memory && !E.contains .imm ||
        !E.contains .size && !E.contains .rep && (prefixIn r.2.conditions == .np ||
          E.contains .operand && (linesAt 0x0F01 .legacy).all fun x =>
            x.1.conditions.any (never false ((.mandatory .np, true) :: plainFacts E r.2)))))

def aboutLength : When → Bool
  | .lengthIn _ | .hasUnless512 _ => true
  | _ => false

/-- Whatever the length, no other line fits. -/
def alone (r : Row) : Bool :=
  (linesAt r.1 r.2.encoding).all fun x => x.1.conditions == r.2.conditions ||
    x.1.conditions.any (never true ((r.2.conditions.filter (!aboutLength ·)).map (·, true)))

/-- Such a processor reads the relaxed form, or finds no line. -/
def relaxes (E : Slots) (r : Row) : Bool :=
  if r.1 == 0x0F01 then
    !E.contains .low && !E.contains .rounding && !E.contains .rep && !E.contains .split &&
      r.2.encoding == .legacy && !r.2.conditions.any isPrefix && !E.contains .length
  else (0x0F01 <ᵇ r.1 || r.1 + 15 <ᵇ 0x0F01) && !E.contains .size && !E.contains .static &&
    !E.contains .low && firstLength r.2 == .v128 && alone r

/-! The form and its bytes -/

theorem Ctx.rounds (c : Ctx f) (e : f.operands.rounding.isSome) : f.rm.isRegister := by
  have := c.valid
  cases k : f.operands.rounding <;> simp_all [Form.valid]

theorem Ctx.broadcasts (c : Ctx f) (e : f.operands.broadcast) : f.rm.isMemory := by
  have := c.valid
  simp_all [Form.valid]

theorem notMemory {x : RmField} (e : x.isRegister) : x.isMemory = false := by
  cases x <;> first | rfl | cases e

theorem Ctx.evexB (c : Ctx f) (e : c.h.evexB) : f.rm.bare = false := by
  rcases Bool.or_eq_true_iff.1 e with e | e
  · simp [RmField.bare, c.broadcasts e]
  · simp [RmField.bare, c.rounds e]

theorem Ctx.length (c : Ctx f) : lengthOf c.h c.m = f.shownLength.code := by
  unfold lengthOf Form.shownLength
  cases k : f.operands.rounding
  · have : c.h.ll.toNat = f.length.code := by
      simp only [Form.head, Form.lengthBits, k]; cases f.length <;> rfl
    cases b : f.operands.broadcast
    · simp [this]; simp [Form.head, b, k]
    · simp [this, c.notReg (c.broadcasts b)]
  · simp [c.notMem (notMemory (c.rounds (by simp [k]))), Form.head, k]

theorem meets_test {x} (e : f.meets c.d x) : test c.d c.h c.m x := by
  have := c.digit
  have := c.m.isLt
  cases x <;> simp only [test, c.length] <;> try exact e
  all_goals simp only [Form.meets] at e
  · rwa [c.digit]
  · have := c.notMem (by simp_all)
    simp_all [field_eq, Bits.toNat]; omega
  · simp [c.notMem (by simpa using e)]
  · simp [c.notReg e]
  · simpa using ⟨_, by simpa using e, rfl⟩
  · cases h : f.shownLength <;> simp_all

theorem tidy_head {d} (ok : opcodeOk E f.opcodeKey f.variant) : Tidy (f.head d) := by
  simp [opcodeOk] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, _⟩, _⟩, _⟩, -⟩, -⟩, -⟩, -⟩ := ok
  constructor <;> simp [Form.head, upper, bit3, bit4, leb_false] <;> grind (splits := 20)

theorem key_head {d} (ok : opcodeOk E f.opcodeKey f.variant) :
    (f.head d).opcodeKey = f.opcodeKey := by
  simp only [opcodeOk, Bool.and_eq_true] at ok
  simpa [Form.head, Head.opcodeKey, byte] using ok.1.1.1.1.1.1.1

theorem context {n d ops} (v : f.valid d) (e : f.operandBytes n d = some ops)
    (r : f.operands.recorded.all (· == (f.head d).opcode.zext 3 ++ ops.headD 0#8)) :
    ∃ c : Ctx f, c.d = d ∧ ∀ xs, c.bytes ⟨.start, [], xs⟩ = ops ++ xs := by
  have hold : ∀ rb : RmBytes, Holds (byte (64 * rb.modBits + 8 * (f.reg.number % 8) + rb.rm)) rb :=
    fun _ _ _ => by simp only [field_byte]; omega
  have rec' : ∀ rb, ops = modrmBytes f.reg.number rb → ∀ x, f.operands.recorded = some x →
      (f.head d).opcode.zext 3 ++ byte (64 * rb.modBits + 8 * (f.reg.number % 8) + rb.rm) = x := by
    rintro _ rfl x k; rw [k] at r; exact (eq_of_beq r).symm
  unfold Form.operandBytes at e
  split at e <;> rename_i h
  iterate 2
   ·cases e
    refine ⟨⟨d, byte (64 * 3 + 8 * (f.reg.number % 8) + f.rm.register.number % 8), [], none, v, ?_,
      fun b => ?_, fun _ => ⟨?_, ?_, rfl, rfl⟩, by simp [h, RmField.isMemory], by simp [h],
      by simp [h]⟩, rfl, fun xs => by simp only [Ctx.bytes, h]; rfl⟩
    rotate_left
    · first | (rw [h] at b; cases b; done) | (rw [h]; exact rec' ⟨3, _, []⟩ rfl)
    all_goals rw [field_byte]; omega
  all_goals
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨rb, e, rfl⟩ := e
  · obtain ⟨a, b, sb, A, o, ba, dp, k⟩ := address_sound (h := { f.head d with modrm := some _ }) rfl
      (hold rb) e (by rw [← h]; rfl) (by rw [← h]; rfl) (by rw [← h]; rfl)
    have := hold rb (by omega) a
    refine ⟨⟨d, _, rb.rest, some A, v, by rw [field_byte]; omega, fun _ => rec' rb rfl,
      by simp [h, RmField.isMemory], fun _ => by omega, fun _ _ _ e' => ?_, by simp [h]⟩, rfl,
      fun xs => by simp only [Ctx.bytes, h]; rfl⟩
    cases h.symm.trans e'
    exact ⟨fun s t => this.2.trans (sb s (by simp [Form.writing, t])), A, rfl, o, ba, dp,
      fun _ _ _ => k _ _ _ _ rfl⟩
  · rename_i ba ix sc dp
    obtain ⟨a, b, k⟩ :=
      vsib_sound (d := d) (size := .b32) (h := { f.head d with modrm := some _ }) rfl
      (hold rb) nofun e (by rw [← h]; rfl)
      (by simp only [Form.head, h, RmField.indexNumber, bit3]; omega)
    have := hold rb (by omega) (by omega)
    refine ⟨⟨d, _, rb.rest, some ⟨false, ba, some (ix % 16), sc, dp⟩, v,
      by rw [field_byte]; omega, fun _ => rec' rb rfl,
      by simp [h, RmField.isMemory], fun _ => by omega, by simp [h], fun _ _ _ _ e' => ?_⟩, rfl,
      fun xs => by simp only [Ctx.bytes, h]; rfl⟩
    cases h.symm.trans e'
    exact ⟨by omega, rfl, fun _ _ _ => k _ _ _ _ rfl⟩

/-! Selection -/

theorem allHold_run {t xs} : (cs : List When) → ∀ ph,
    (f.rm.bare = true → cs.any (readsModrm false) = false) →
    ∃ ph', run (allHold cs) (c.stateWith t ⟨ph, [], xs⟩) (c.bytes ⟨ph, [], xs⟩) =
      some ((cs.all (test c.d c.h c.m), c.stateWith t ⟨ph', [], xs⟩), c.bytes ⟨ph', [], xs⟩) ∧
      (ph ≠ .start ∨ cs.all (test c.d c.h c.m) ∧ cs.any (readsModrm false) → ph' ≠ .start)
  | [], ph, _ => ⟨ph, run_pure _, by simp⟩
  | x :: cs, ph, e => by
    have : ∃ ph', run x.holds (c.stateWith t ⟨ph, [], xs⟩) (c.bytes ⟨ph, [], xs⟩) =
        some ((test c.d c.h c.m x, c.stateWith t ⟨ph', [], xs⟩), c.bytes ⟨ph', [], xs⟩) ∧
        (ph ≠ .start ∨ readsModrm false x → ph' ≠ .start) := by
      rw [run_holds]
      split <;> rename_i r
      · have : f.rm.bare = false := by
          cases b : c.h.evexB
          · cases h : f.rm.bare <;> simp_all [Ctx.stateWith]
          · exact c.evexB b
        exact ⟨_, by rw [modrm_any this]; cases x <;> rfl, fun _ => by cases ph <;> nofun⟩
      · exact ⟨ph, by rw [test_free (m := c.m) (by simpa using r)]; cases x <;> rfl,
          by cases x <;> simp_all [readsModrm]⟩
    obtain ⟨ph', h, k⟩ := this
    simp only [allHold, run_bind, h, Option.bind_some, List.all_cons]
    cases test c.d c.h c.m x
    · exact ⟨_, run_pure _, by simp_all⟩
    · obtain ⟨q, a, b⟩ := allHold_run cs ph' (by simp_all)
      exact ⟨q, a, by simp only [List.any_cons]; grind⟩

theorem refuted {d h m facts vex} {cs : List When} (hf : ∀ x ∈ facts, test d h m x.1 = x.2)
    (pp : vex = false → h.rep = .none → h.pp.rep = .none) (e : cs.any (never vex facts)) :
    cs.all (test d h m) = false := by
  simp only [List.all_eq_false, List.any_eq_true, never] at *
  obtain ⟨x, a, ⟨y, b⟩, m, k⟩ := e
  refine ⟨x, a, fun _ => ?_⟩
  have := hf _ m
  cases b <;> simp at k
  · simp_all
  · rcases k with k | k <;> exact absurd ⟨‹_›, ‹_›⟩ (test_excludes pp k)

/-- The reader takes all the bytes and uses all the fields. -/
def Ends' (c : Ctx f) (read : DecodeM Instr) (P : Instr → Prop) (p : Pos) : Prop :=
  ∃ i q, P i ∧ Reads c read p i q ∧ c.bytes q = [] ∧ (c.state q).unused = []

theorem firstFit_run {facts vex one shape read P xs} (hf : ∀ x ∈ facts, test c.d c.h c.m x.1 = x.2)
    (pp : vex = false → c.h.rep = .none → c.h.pp.rep = .none)
    (two : one = true → ∀ cs, twoSizes cs → cs.all (test c.d c.h c.m) = false)
    (bare : f.rm.bare → shape = .bare)
    (rd : ∀ ph, (shape = .fixed → ph ≠ .start) → Ends' c read P ⟨ph, [], xs⟩) (cands) : ∀ {ys ph},
    possible facts vex one shape cands = some ys → (∀ y ∈ ys, y = (f.variant.tuple, read)) →
    ∃ i q, P i ∧ run (firstFit cands) (c.stateWith .unscaled ⟨ph, [], xs⟩) (c.bytes ⟨ph, [], xs⟩) =
      some ((i, c.state q), []) := by
  induction cands with
  | nil => intro _ _ e; cases e
  | cons x rest ih =>
    intro ys ph e all
    obtain ⟨v, r⟩ := x
    simp only [possible] at e
    split at e; · cases e
    obtain ⟨ph', h, seen⟩ := allHold_run (c := c) (t := .unscaled) (xs := xs) v.conditions ph
      (fun b => by simp_all)
    simp only [firstFit, run_bind, h, Option.bind_some]
    split at e
    · have : v.conditions.all (test c.d c.h c.m) = false := by
        rename_i k
        rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).2 with k | k
        · exact refuted hf pp k
        · exact two (Bool.and_eq_true_iff.1 k).1 _ (Bool.and_eq_true_iff.1 k).2
      rw [this]; exact ih e all
    split at e; · cases e
    cases ok : v.conditions.all (test c.d c.h c.m)
    · split at e
      · simp only [List.all_eq_true, List.all_eq_false, surely, List.contains_iff_mem] at *
        rename_i k
        obtain ⟨x, a, b⟩ := ok
        exact absurd (hf _ (k x a)) b
      · obtain ⟨zs, e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact ih e' fun y hy => all y (.tail _ hy)
    · have : (v.tuple, r) ∈ ys := by
        split at e; · cases e; simp
        obtain ⟨zs, e, rfl⟩ := Option.map_eq_some_iff.1 e
        simp
      obtain ⟨t, rfl⟩ := Prod.mk.inj (all _ this)
      obtain ⟨i, q, a, x, dn⟩ := rd ph' fun s => seen (.inr ⟨ok, by simp_all⟩)
      refine ⟨i, q, a, ?_⟩
      simp only [run_bind, run_change, Option.bind_some, t]
      erw [show run r _ _ = _ from x]
      simp [allUsed, run_bind, run_state, dn, run_require, run_pure]

theorem Ctx.marked (c : Ctx f) (l : Only E f.operands) : marked E f.operands := by
  refine (Bool.or_eq_true_iff.1 l.marked).resolve_left fun n => ?_
  obtain ⟨x, m, n⟩ := List.any_eq_true.1 n
  have : f.grants c.d x := by have := c.valid; simp_all [Form.valid]
  cases x <;> first | cases n; done | cases this

/-- What the shape says of the operand. -/
theorem Ctx.shape (c : Ctx f) (l : Only E f.operands)
    (s : E.contains .rm → shapeOf E f.variant ≠ .fixed) :
    (f.rm.bare = true ↔ shapeOf E f.variant = .bare) ∧
    (E.contains .rm = false → f.rm.baseNumber < 8) ∧
    (shapeOf E f.variant = .fixed → f.rm.isMemory = false ∧ f.rm.indexNumber = 0) ∧
    (E.contains .memory = false → f.rm.isMemory = false) ∧ (E.contains .notReg → f.rm.isMemory) ∧
    f.rm.vectorIndex.isSome = f.operands.rm.any (·.vectorIndex.isSome) := by
  have m := c.marked l
  have n := l.clear (s := .rm) (·.rm) none rfl
  have r := @rmOf_eq f.variant
  have : f.rm = (f.operands.rm.or (rmOf f.variant)).getD (.inOpcode (.plain 0)) := rfl
  simp only [Encode.marked, Bool.and_eq_true, shapeOf, this] at *
  cases a : f.operands.rm <;> cases b : rmOf f.variant <;>
    (try obtain ⟨_, _, rfl⟩ := r b) <;> cases k : E.contains .operand <;>
    simp_all [RmField.bare, RmField.isMemory, RmField.isRegister, RmField.baseNumber,
      RmField.indexNumber, RegField.number, RmField.vectorIndex] <;> grind

theorem plainFacts_hold (l : Only E f.operands)
    (s : E.contains .rm → shapeOf E f.variant ≠ .fixed) :
    ∀ x ∈ plainFacts E f.variant, isPrefix x.1 = false ∧ test c.d c.h c.m x.1 = x.2 := by
  have mt : ∀ x ∈ f.variant.conditions, f.meets c.d x := by have := c.valid; simp_all [Form.valid]
  obtain ⟨-, a, -, b, e, -⟩ := c.shape l s
  simp only [plainFacts, factIf, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_ite_nil_right, List.mem_singleton, Bool.not_eq_true', Bool.and_eq_true]
  rintro _ ((((((⟨y, hy, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) |
    ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · exact ⟨hy.2, meets_test (mt y hy.1)⟩
  · simp [isPrefix, test, wAllows, Form.head, k.2, l.clear (·.w) false rfl k.1]
  · exact ⟨rfl, l.clear (·.lock) false rfl k⟩
  · have := a k
    simp [isPrefix, test, Form.head, upper, bit3, bit4]; omega
  · exact ⟨rfl, meets_test (by simp [Form.meets, b k])⟩
  · exact ⟨rfl, meets_test (e k)⟩
  · exact ⟨rfl, meets_test (by simp [Form.meets, Form.reg, digitOf, l.clear (·.reg) none rfl k])⟩

theorem facts_hold (l : Only E f.operands) (s : E.contains .rm → shapeOf E f.variant ≠ .fixed) :
    ∀ x ∈ factsOf E f.variant, test c.d c.h c.m x.1 = x.2 := by
  have mt : ∀ x ∈ f.variant.conditions, f.meets c.d x := by have := c.valid; simp_all [Form.valid]
  simp only [factsOf, factIf, List.mem_append, List.mem_map, List.mem_ite_nil_right,
    List.mem_singleton, Bool.not_eq_true', Bool.and_eq_true]
  rintro _ (((⟨y, hy, rfl⟩ | k) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · exact meets_test (mt y hy)
  · exact (plainFacts_hold l s _ k).2
  · simp only [test, Head.mandatory, Form.head, l.clear (·.rep) none rfl k.1,
      l.clear (·.size) none rfl k.2]
    cases prefixIn _ <;> cases f.variant.encoding == .legacy <;>
      cases mapOf f.opcodeKey == 4 <;> rfl
  · have := k.2
    simp only [test, Form.head, l.clear (·.rep) none rfl k.1]
    grind [MandatoryPrefix.rep]

theorem Ctx.settle (c : Ctx f) {ph xs t} (e : f.rm.isMemory = false ∧ f.rm.indexNumber = 0)
    (s : ph ≠ .start) : c.stateWith t ⟨ph, [], xs⟩ = c.stateWith t ⟨.address, [], xs⟩ ∧
      c.bytes ⟨ph, [], xs⟩ = c.bytes ⟨.address, [], xs⟩ := by
  obtain ⟨-, -, r, n⟩ := c.notMem e.1
  cases ph; · exact absurd rfl s
  · refine ⟨?_, by simp [Ctx.bytes, r]; rfl⟩
    have : .x4 ∉ c.h.setFields := by simp [Head.setFields, Form.head, e.2, bit4]
    simp only [Ctx.stateWith, n]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have : (x == .x4) = false := by simpa using fun (h : x = .x4) => this (h ▸ hx)
    simp [Pos.uses, this]
  · exact ⟨rfl, rfl⟩

theorem Ctx.spent (c : Ctx f) {q} (r : Ready f q) (u : ∀ g, setBy f.operands g → q.uses g)
    (v : f.rm.vectorIndex.isSome = f.operands.rm.any (·.vectorIndex.isSome)) :
    (c.state q).unused = [] := by
  have x4 : q.uses .x4 = true ∨ f.rm.indexNumber = 0 := by
    cases h : f.rm <;> simp_all [Ready, Pos.uses, RmField.bare, RmField.indexNumber,
      RmField.isRegister, RmField.isMemory]
  have vv : (f.operands.vvvv = none → f.vvvv.number % 16 = 0) ∧
      (f.operands.vvvv = none → f.rm.vectorIndex = none → f.vvvv.number = 0) := by
    unfold Form.vvvv
    cases f.rm <;> simp +contextual [RmField.vectorIndex, RegField.number]
  simp only [Ctx.stateWith, List.filter_eq_nil_iff]
  intro g
  have := u g
  cases g <;> simp [Head.setFields, Form.head, bit4, setBy, ← v] at * <;>
    grind [Option.isSome_iff_ne_none]

theorem byLine_run {extra read P ph} (l : Only E f.operands) (h : Finds E read P f.operands)
    (sel : select E extra (f.opcode, f.variant) f.operands.low =
      fill (f.variant.tuple, read) (select E extra (f.opcode, f.variant) f.operands.low))
    (ex : ∀ x ∈ extra f.operands.low, test c.d c.h c.m x.1 = x.2) :
    opcodeOk E f.opcodeKey f.variant ∧ suits E f.opcode f.operands.low f.variant ∧
    ∃ i q, P i ∧ run byLine (c.stateWith .unscaled ⟨ph, [], f.operands.imm⟩)
      (c.bytes ⟨ph, [], f.operands.imm⟩) = some ((i, c.state q), []) := by
  simp only [select] at sel
  split at sel; rotate_left; · cases sel
  rename_i ok
  obtain ⟨ok, su⟩ := Bool.and_eq_true_iff.1 ok
  refine ⟨ok, su, ?_⟩
  simp only [suits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
    noLength] at su
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩ := su
  have s3 : E.contains .rm → _ := fun e => s3.resolve_left (by simp only [e]; nofun)
  obtain ⟨b1, -, b3, -, -, b6⟩ := c.shape l s3
  have mk := c.marked l
  have car : Carries c E f.operands := by
    refine ⟨rfl, by have := c.valid; simp_all [Form.valid], by grind, fun e => ?_, s5, by grind,
      fun e => ?_, fun e => ?_, fun e => s9.resolve_left (by simp only [e]; nofun),
      fun _ => form_base⟩
    · exact s4.resolve_left (by simp only [e]; nofun)
    · obtain ⟨⟨a, b⟩, k⟩ := s7.resolve_left (by simp only [e]; nofun)
      have : f.length = .v128 := by
        simpa [Form.length, firstLength, l.clear (·.length) none rfl a] using k
      unfold Form.lengthBits
      split
      · simp_all [Encode.marked, isStatic]
      · rfl
      · rw [this]
    · rcases s8 with (k | k) | k
      · cases e.symm.trans k
      · exact .inl (l.clear (·.vvvv) none rfl k)
      · exact .inr k
  have := firstFit_run (c := c) (ph := ph) (P := P) (xs := f.operands.imm)
    (List.forall_mem_append.2 ⟨facts_hold l s3, ex⟩)
    (by simp [Form.head, Form.opcodeKey]; grind [MandatoryPrefix.rep]) (fun e cs k => ?_) b1.1
    (fun ph fx => ?_) _ sel (fun y hy => let ⟨_, _, e⟩ := List.mem_map.1 hy; e.symm)
  · rwa [← Form.opcodeKey, ← key_head (d := c.d) ok,
      show f.variant.encoding = c.h.encoding from rfl,
      ← candidates_eq] at this
  · have := car.size e
    simp only [twoSizes, Bool.and_eq_true, List.contains_iff_mem, plainSize, Encode.marked] at *
    refine Bool.eq_false_iff.2 fun a => ?_
    have x := List.all_eq_true.1 a _ k.1
    have y := List.all_eq_true.1 a _ k.2
    have z := mk.2
    simp only [test, wAllows, Head.mandatory, Form.head] at x y
    cases s : f.operands.size <;> simp_all <;> grind
  · have go : ∀ ph, (shapeOf E f.variant = .fixed → ph = .address) →
        Ends' c read P ⟨ph, [], f.operands.imm⟩ := fun ph fx => by
      have rdy : E.contains .operand = false → Ready f ⟨ph, [], f.operands.imm⟩ := by
        simp only [Ready, shapeOf] at *; grind
      obtain ⟨i, q, a, x, y⟩ := h f c ⟨ph, [], _⟩ [] car (fun e => rdy (by simp_all))
        (List.append_nil _).symm
      have r : Ready f q := by have := y.phase; simp only [Ready] at *; grind
      exact ⟨i, q, a, x, (ready r).trans y.imm, c.spent r (fun g e => y.uses g (by simp [e])) b6⟩
    by_cases k : shapeOf E f.variant = .fixed
    · have := c.settle (t := f.variant.tuple) (xs := f.operands.imm) (b3 k) (fx k)
      simpa only [Ends', Reads, Ctx.state, this] using go .address fun _ => rfl
    · exact go ph fun e => absurd e k

/-- Only the listed instructions have forms that need Intel, NOTRACK or a missing feature. -/
def portable (E : Slots) (v : Variant) : Instr → Bool
  | .svm .skinit | .confidential .tdcall => true
  | .branch (.jmpIndirect ..) | .branch (.callIndirect ..) => !E.contains .fails
  | .move (.extend .signed ..) => !E.contains .fails && !E.contains .noTrack
  | _ => !E.contains .fails && !E.contains .noTrack && v.conditions.all (· != .intel)

structure Good (i : Instr) (fs : List Form) : Prop where
  all : ∀ f ∈ fs, ∀ n d bs, f.bytes n d = some bs → decodeBytes d bs = some i
  slots : ∀ f ∈ fs, ∃ E, Only E f.operands ∧ portable E f.variant i

variable {i : Instr} {fs gs : List Form} {read rows o}

theorem Good.nil : Good i [] := ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
theorem Good.append (x : Good i fs) (y : Good i gs) : Good i (fs ++ gs) :=
  ⟨fun f h => (List.mem_append.1 h).elim (x.all f) (y.all f),
    fun f h => (List.mem_append.1 h).elim (x.slots f) (y.slots f)⟩
theorem Good.onlyIf {b} (x : b = true → Good i fs) : Good i (onlyIf b fs) := by
  cases b; exact .nil; exact x rfl

theorem Good.onlyIfAnd {a b} (h : Good i (Encode.onlyIf a (Encode.onlyIf b fs))) :
    Good i (Encode.onlyIf (a && b) fs) := by cases a <;> exact h

theorem Good.onlyIfEq [DecidableEq α] {g : α → Instr} {forms : α → List Form} {a b}
    (h : Good (g b) (forms b)) : Good (g a) (Encode.onlyIf (a == b) (forms a)) :=
  .onlyIf fun e => eq_of_beq e ▸ h

/-! Lenient processors -/

theorem patient_invalid (bs) : (Parser.invalid : Parser α).patient bs = true := by cases bs <;> rfl

theorem patient_intel {s} (bs) (k : (s.head.opcodeKey == 0x0FAE && s.head.pp == .p66) = false) :
    (onSomeIntel s).patient bs := by
  simp only [onSomeIntel, bind_apply, pure_apply, head, state, Parser.bind, DecodeM.require, k]
  exact patient_invalid _

theorem patient_fed {p : Parser α} {bs a} (e : p.feed bs = some (a, [])) : p.patient bs := by
  induction p generalizing bs with
  | next j ih => cases bs; rfl; exact ih _ e
  | _ => cases bs <;> first | rfl | cases e

theorem patient_bind {p : Parser α} {k : α → Parser β} {bs a} (e : p.feed bs = some (a, [])) :
    (p.bind k).patient bs := by
  induction p generalizing bs with
  | next j ih => cases bs; rfl; exact ih _ e
  | _ => cases bs <;> first | rfl | cases e

theorem ret_of_feed {p : Parser α} {x} (e : p.feed [] = some x) : p = .ret x.1 := by
  cases p <;> cases e; rfl

theorem allHold_read {s m} (e : s.head.modrm = some m) :
    (cs : List When) → run (allHold cs) s [] = some ((cs.all (test s.dialect s.head m), s), [])
  | [] => rfl
  | x :: cs => by
    have : run x.holds s [] = some ((test s.dialect s.head m x, s), []) := by
      rw [run_holds, run_modrm e]
      split; rfl; rw [test_free (by simp_all)]
    simp only [allHold, run_bind, this, Option.bind_some, List.all_cons]
    cases test s.dialect s.head m x
    · rfl
    · exact allHold_read e cs

theorem firstFit_none {s m} (e : s.head.modrm = some m) : (cands : List (Variant × DecodeM Instr)) →
    (∀ x ∈ cands, x.1.conditions.all (test s.dialect s.head m) = false) →
      firstFit cands s = .invalid
  | [], _ => rfl
  | x :: rest, h => by
    simp only [firstFit, bind_apply, ret_of_feed (allHold_read e _), h x (.head _), Parser.bind]
    exact firstFit_none e rest fun y k => h y (.tail _ k)

theorem allHold_fresh {s} (e : s.head.modrm = none) (b : s.head.evexB = false) : (cs : List When) →
    allHold cs s = .next (fun m => allHold cs (withModrm s m)) ∨
      ∃ a, allHold cs s = .ret (a, s) ∧ ∀ m, allHold cs (withModrm s m) = .ret (a, withModrm s m)
  | [] => .inr ⟨_, rfl, fun _ => rfl⟩
  | x :: cs => by
    cases r : readsModrm false x
    · have free (o) : x.holds { s with head.modrm := o } =
          .ret (test s.dialect s.head 0#8 x, { s with head.modrm := o }) := by
        have := run_holds (s := { s with head.modrm := o }) (bs := []) x
        rw [if_neg (by simp [b, r])] at this
        rw [ret_of_feed this]; cases x <;> rfl
      simp only [allHold, bind_apply, show x.holds s = _ from free s.head.modrm, free, Parser.bind]
      cases test s.dialect s.head 0#8 x
      · exact .inr ⟨_, rfl, fun _ => rfl⟩
      · exact allHold_fresh e b cs
    · refine .inl ?_
      cases x <;> cases r <;> simp only [allHold, When.holds, isRegister, modrm, bind_apply,
        pure_apply, head, state, Parser.bind, e, parse, Parser.byte, changeHead, change]

section
variable {s : DecodeState} {m : Byte}

theorem registers_fresh (e : s.head.modrm = none) (b : s.head.evexB = false) :
    (cands : List (Variant × DecodeM Instr)) → firstFit (cands.map onRegister) s = .invalid ∨
      firstFit (cands.map onRegister) s = .next fun m =>
        firstFit (cands.map onRegister) (withModrm s m)
  | [] => .inl rfl
  | x :: rest => by
    simp only [List.map_cons, onRegister, firstFit, bind_apply]
    obtain a | ⟨_ | _, a, k⟩ := allHold_fresh e b (x.1.conditions ++ [.register])
    · exact .inr (by rw [a]; rfl)
    · simp only [a, k, Parser.bind]; exact registers_fresh e b rest
    · have := (k 0#8).symm.trans (ret_of_feed (allHold_read rfl _))
      simp [test, show Bits.field 0#8 6 2 = 0 from rfl] at this

theorem registers_memory (e : s.head.modrm = some m) (n : m.field 6 2 ≠ 3) (cands) :
    firstFit (List.map onRegister cands) s = .invalid :=
  firstFit_none e _ (List.forall_mem_map.2 fun _ _ => by simp [onRegister, test, n])

theorem registers_register (e : s.head.modrm = some m) (r : m.field 6 2 = 3) :
    (cands : List (Variant × DecodeM Instr)) → firstFit (cands.map onRegister) s = firstFit cands s
  | [] => rfl
  | x :: rest => by
    simp only [List.map_cons, onRegister, firstFit, bind_apply, ret_of_feed (allHold_read e _),
      Parser.bind, List.all_append, List.all_cons, List.all_nil, show test _ _ m .register from
      beq_iff_eq.2 r, Bool.and_true]
    cases x.1.conditions.all _; exact registers_register e r rest; rfl

end

theorem patient_amd {s} (bs) (m : s.head.evexB → s.head.modrm = none)
    (b : s.head.evexB → ∃ m r, bs = m :: r ∧ (m.field 6 2 ≠ 3 ∨ r = [] ∨ ∀ k, ((byLine
      { s with head.modrm := some m, head.evexB := false,
               unused := s.unused.filter (· != .evexB) }).bind
        (β := Instr × DecodeState) k).patient r))
    (k : s.dialect.cpu.hasQuirk .amdEncodings → s.head.opcodeKey = 0x0F01 → s.head.mandatory ≠ .np →
      (byLine { s with head.prefix66 := false, head.rep := .none }).patient bs) :
    (onSomeAmd s).patient bs := by
  simp only [onSomeAmd, bind_apply, pure_apply, head, state, amd, dialect, Parser.bind]
  cases a : s.dialect.cpu.hasQuirk .amdEncodings; · exact patient_invalid _
  cases e : s.head.evexB
  · simp only [DecodeM.require, withoutPrefix, bind_apply, pure_apply, head, state, Parser.bind, e,
      if_true, if_false, Bool.false_eq_true]
    split
    · exact k a (by simp_all) (by simp_all)
    · exact patient_invalid _
  · simp only [withoutBroadcast, bind_apply, pure_apply, head, state, Parser.bind, DecodeM.require,
      changeHead, change, consume, e, if_true]
    obtain ⟨y, r, rfl, why⟩ := b e
    obtain a | a := registers_fresh (s := { s with
      head.evexB := false, unused := s.unused.filter (· != .evexB) }) (m e) rfl _
      <;> rw [a]
    · rfl
    show Parser.patient (Parser.bind (firstFit _ _) _) r = true
    by_cases n : y.field 6 2 = 3
    · rw [registers_register rfl n]
      obtain k | rfl | k := why
      · exact absurd n k
      · rfl
      · exact k _
    · rw [registers_memory rfl n]; exact patient_invalid _

theorem patient_later {s m r} (key : s.head.opcodeKey = 0x0F01) (b : s.head.evexB = false)
    (e : s.head.modrm = none) (k : (onSomeAmd s).patient (m :: r)) :
    (onSomeAmd (withModrm s m)).patient r := by
  refine patient_amd _ (fun a => nomatch b.symm.trans a) (fun a => nomatch b.symm.trans a)
    fun amd _ pre => ?_
  have pre : (s.head.opcodeKey == 0x0F01 && s.head.mandatory != .np) = true :=
    Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 key, bne_iff_ne.2 pre⟩
  simp only [onSomeAmd, bind_apply, pure_apply, head, state, DecodeM.amd, dialect, Parser.bind,
    DecodeM.require, withoutPrefix, show s.dialect.cpu.hasQuirk _ from amd, pre, if_true,
    if_neg (Bool.eq_false_iff.1 b)] at k
  revert k
  obtain a | ⟨-, a⟩ := byLine_group7
    (s := { s with head.prefix66 := false, head.rep := .none }) key e
  · exact fun k => (congrArg (Parser.patient · _) a).symm.trans k
  · exact fun _ => (congrArg (Parser.patient · _) (a m)).trans (patient_invalid _)

theorem run_choice {s bs x} (fit : run byLine s bs = some (x, [])) (k : (onSomeAmd s).patient bs) :
    run (amdChoice >>= (orLenient · byLine onSomeAmd)) s bs = some (x, []) := by
  rw [run, bind_apply]
  obtain ⟨_, a⟩ | ⟨key, b, m, _, a⟩ := amdChoice_cases s <;> rw [a]
  · exact Parser.feed_orLenient fit k
  obtain c | ⟨c, -⟩ := byLine_group7 key m <;> rw [run, c] at fit <;> cases bs <;> try cases fit
  exact Parser.feed_orLenient fit (patient_later key b m k)

/-! The whole decoder -/

theorem startsOpcode_short {a b e m n} (k : a = true → b = true) (s : startsOpcode a e m n) :
    startsOpcode b e m n := by
  cases a <;> cases b <;> simp_all [startsOpcode] <;> grind

theorem Ctx.headValid (c : Ctx f) : headValid c.d c.h := by have := c.valid; simp_all [Form.valid]

theorem Ctx.segment (c : Ctx f) (e : c.h.prefix3E) :
    c.h.seg = if c.d.allSegments || !c.d.is64Bit then some .ds else none := by
  have a : f.operands.noTrack → f.segOverride.all (· == .ds) := by
    have := c.valid
    cases k : f.operands.seg
    · simp [Form.segOverride, k]
    · intro; simp_all [Form.valid]
  have b := (Bool.and_eq_true_iff.1 c.headValid).2
  simp only [Form.head] at *
  cases k : f.segOverride <;> cases n : f.operands.noTrack <;> cases l : c.d.is64Bit <;>
    cases s : c.d.allSegments <;> simp_all

theorem Ctx.legacy (c : Ctx f) (e : f.variant.encoding ≠ .evex) : c.h.evexB = false := by
  have := c.headValid
  have : c.h.encoding = f.variant.encoding := rfl
  cases k : f.variant.encoding <;> simp_all [Encode.headValid, escapeValid, noEvexFields]

theorem Ctx.ordinary (c : Ctx f) (l : Only E f.operands) (ok : opcodeOk E f.opcodeKey f.variant)
    (su : suits E f.opcode f.operands.low f.variant) : c.h.isUdWithOperand = false ∧
    c.h.isLongScalar = false ∧ (c.h.opcodeKey == 0x0FAE && c.h.pp == .p66) = false := by
  have t := tidy_head (d := c.d) ok
  have key := key_head (d := c.d) ok
  have narrow : c.h.encoding ≠ .legacy → c.h.map ≠ 4 → c.h.pp = prefixIn f.variant.conditions := by
    intro a b
    have : f.operands.size = none := l.clear (s := .size) (·.size) none rfl (by
      simp_all [suits, plainSize, Form.head, Form.opcodeKey])
    simp_all [Form.head]
  simp only [opcodeOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨-, k2⟩, k3⟩, k4⟩ := ok
  clear su
  have op : c.h.opcode.toNat = f.opcodeKey % 256 := by simp [Form.head, byte]
  have ud : c.h.isUdWithOperand = false := by simp_all [Head.isUdWithOperand]
  have ls : c.h.isLongScalar = false := by
    refine Bool.eq_false_iff.2 fun k => ?_
    simp only [Head.isLongScalar, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨⟨⟨a, b⟩, n⟩, k⟩ := k
    rw [narrow (by simp [a]) (by simp [b]), op] at k
    simp only [show f.variant.encoding = _ from a, show mapOf f.opcodeKey = _ from b, scalarOpcodes,
      beq_iff_eq, k] at k4
    simp at k4
    have : f.operands.rounding = none := by
      have := c.legacy (by simp [show f.variant.encoding = _ from a]); simp_all [Form.head]
    simp [Form.head, Form.lengthBits, this, Form.length, ← firstLength.eq_1, k4,
      l.clear (s := .length) (·.length) none rfl (by simp [k4])] at n
  have intel : (c.h.opcodeKey == 0x0FAE && c.h.pp == .p66) = false := by
    refine Bool.eq_false_iff.2 fun k => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, key] at k
    have a : c.h.encoding ≠ .legacy := fun a => by simp [(t.legacy a).1] at k
    have := narrow a (by simp only [Form.head, k.1]; decide)
    simp_all [Form.head]
  exact ⟨ud, ls, intel⟩

def Ctx.Written (c : Ctx f) : Prop :=
  ∃ n ops, f.operandBytes n c.d = some ops ∧
    f.operands.recorded.all (· == c.h.opcode.zext 3 ++ ops.headD 0#8) ∧
    ∀ xs, c.bytes ⟨.start, [], xs⟩ = ops ++ xs

theorem decodes {read i extra n d bs} (h : Puts E read i f.operands)
    (sel : ∀ low ∈ lows E, select E extra (f.opcode, f.variant) low =
      fill (f.variant.tuple, read) (select E extra (f.opcode, f.variant) low))
    (ex : ∀ c : Ctx f, ∀ x ∈ extra f.operands.low, test c.d c.h c.m x.1 = x.2)
    (amd : ∀ c : Ctx f, c.Written → opcodeOk E f.opcodeKey f.variant →
      suits E f.opcode f.operands.low f.variant →
      (onSomeAmd ⟨c.d, c.h, .unscaled, none, c.h.setFields⟩).patient
        (c.bytes ⟨.start, [], f.operands.imm⟩))
    (e : f.bytes n d = some bs) : decodeBytes d bs = some i := by
  simp only [Form.bytes, Option.bind_eq_some_iff] at e
  obtain ⟨ops, ho, e⟩ := e
  split at e <;> cases e
  rename_i v
  simp only [Bool.and_eq_true, leb_iff] at v
  obtain ⟨c, rfl, hb⟩ := context v.1.1 ho v.1.2
  have mk := c.marked h.only
  have go := fun ph => byLine_run (c := c) (ph := ph) h.only h.finds
    (sel _ (by simp_all [marked])) (ex c)
  obtain ⟨ok, su, -⟩ := go .start
  have amd := amd c ⟨_, _, ho, v.1.2, hb⟩ ok su
  have t := tidy_head (d := c.d) ok
  have key := key_head (d := c.d) ok
  have hv := c.headValid
  have on := c.segment
  obtain ⟨ud, ls, intel⟩ := c.ordinary h.only ok su
  have far := (c.shape h.only (by simp only [suits] at su; grind)).2.2.2.2.1
  clear sel ex mk su
  have short : f.variant.conditions.contains .not64 → c.d.is64Bit = false := fun k => by
    have : f.meets c.d .not64 := by have := c.valid; simp_all [Form.valid]
    simpa [Form.meets] using this
  have off : c.h.prefix3E = false → c.h.seg ≠ some .ds := by simp +contextual [Form.head]
  simp only [opcodeOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨-, so⟩, -⟩, -⟩, -⟩ := ok
  have op : c.h.opcode.toNat = f.opcodeKey % 256 := by simp [Form.head, byte]
  have hi : (c.d.is64Bit || c.h.v4 == 0) = true := by
    cases h : c.d.is64Bit <;> simp [headValid, h] at hv ⊢; omega
  have after : ∀ ph, (onSomeAmd (c.stateWith .unscaled ⟨ph, [], f.operands.imm⟩)).patient
      (c.bytes ⟨ph, [], f.operands.imm⟩) → ph ≠ .address →
      (afterHead c.d (c.state ⟨ph, [], []⟩).head).feed (c.bytes ⟨ph, [], f.operands.imm⟩) =
        some (i, []) := by
    intro ph amd n
    obtain ⟨-, -, i, q, rfl, fit⟩ := go ph
    have st : c.stateWith .unscaled ⟨ph, [], f.operands.imm⟩ =
        ⟨c.d, (c.state ⟨ph, [], []⟩).head, .unscaled, none, c.h.setFields⟩ := by
      simp [Ctx.stateWith, Pos.uses, n]
    have : run decodeLenient (c.stateWith .unscaled ⟨ph, [], f.operands.imm⟩)
        (c.bytes ⟨ph, [], f.operands.imm⟩) = some ((i, c.state q), []) := by
      simp only [decodeLenient, run_bind]
      rw [show run (orLenient _ _ _) _ _ = some ((i, c.state q), []) from
        Parser.feed_orLenient ?_
          (patient_intel (s := c.stateWith .unscaled ⟨ph, [], f.operands.imm⟩)
          (c.bytes ⟨ph, [], f.operands.imm⟩) intel)]
      · simp [run_head, reservedIf, show (c.state q).head.isLongScalar = _ from ls, run_pure]
      · show run _ _ _ = _
        rw [run_bind, ← run_choice fit amd]
        simp only [checkHighRegister, run_bind, run_long, run_head, Option.bind_some]
        erw [if_pos hi]
        rfl
    rw [st] at this
    erw [afterHead, if_neg (Bool.eq_false_iff.1 ud), Parser.feed_bind, Parser.feed_unlessOmitted]
    exact congrArg (Option.bind · _) this
  have st : c.stateWith .unscaled ⟨.start, [], f.operands.imm⟩ =
      ⟨c.d, c.h, .unscaled, none, c.h.setFields⟩ := by simp [Ctx.stateWith, Pos.uses]; rfl
  refine (Parser.run_upTo ..).2 ⟨?_, v.2⟩
  rw [Parser.run_iff, Parser.feed_bind, Parser.feed_unlessOmitted, List.append_assoc, ← hb]
  rcases Bool.or_eq_true_iff.1 so with so | so
  · rw [parse_headBytes t hv ?_ on off rfl]
    · exact after .start (st ▸ amd) nofun
    · rw [op]
      exact startsOpcode_short (fun k => by simp [short k]) so
  · simp only [isFarLoad, Bool.and_eq_true, beq_iff_eq] at so
    obtain ⟨⟨⟨a, b⟩, n⟩, m⟩ := so
    have m := far m
    have : c.bytes ⟨.start, [], f.operands.imm⟩ = c.m :: c.bytes ⟨.modrm, [], f.operands.imm⟩ := by
      simp [Ctx.bytes, RmField.bare, m, byteIf]
    have a : f.opcodeKey = 0xC4 ∨ f.opcodeKey = 0xC5 ∨ f.opcodeKey = 0x62 := by simpa using a
    have nb := c.legacy (by simp [b])
    rw [this, parse_les t hv (short n) b
      (by rcases a with a | a | a <;> simp only [Form.head, a] <;> decide)
      (by rcases a with a | a | a <;> simp only [Form.head, a] <;> decide) on off (c.notReg m)]
    exact after .modrm
      (patient_amd _ (fun k => nomatch nb.symm.trans k) (fun k => nomatch nb.symm.trans k)
      fun _ k => by have := key.symm.trans k; omega) nofun

theorem Ctx.low (c : Ctx f) (l : Only E f.operands) : f.operands.low ∈ lows E := by
  have := c.marked l; simp_all [Encode.marked]

theorem low_lt {n} (e : n ∈ lows E) : n < 16 := by
  unfold lows at e
  repeat' split at e
  all_goals simp at e; omega

theorem Ctx.first (c : Ctx f) (e : f.rm.bare = false) (xs) :
    c.bytes ⟨.start, [], xs⟩ = c.m :: (c.rest ++ xs) := by simp [Ctx.bytes, e, byteIf]

theorem test_plain {d h m x o} (e : isPrefix x = false) :
    test d { h with prefix66 := false, rep := .none, modrm := o } m x = test d h m x := by
  cases x <;> first | rfl | cases e

theorem patient_calm (c : Ctx f) (l : Only E f.operands) (ok : opcodeOk E f.opcodeKey f.variant)
    (su : suits E f.opcode f.operands.low f.variant) (k : calm E (f.opcode, f.variant)) :
    (onSomeAmd ⟨c.d, c.h, .unscaled, none, c.h.setFields⟩).patient
      (c.bytes ⟨.start, [], f.operands.imm⟩) := by
  have s : E.contains .rm → shapeOf E f.variant ≠ .fixed := by simp only [suits] at su; grind
  obtain ⟨-, -, -, reg, -⟩ := c.shape l s
  simp only [calm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
    ltb_iff] at k
  refine patient_amd _ (fun _ => rfl) (fun b => ⟨_, _, c.first (c.evexB b) _, ?_⟩)
    fun _ key pre => ?_
  · rcases Bool.or_eq_true_iff.1 b with e | e
    · exact .inl (c.notReg (c.broadcasts e))
    · rcases k.1 with (k | k) | k
      · simp [l.clear (·.rounding) none rfl k] at e
      · simp [l.clear (·.imm) [] rfl k, c.notMem (notMemory (c.rounds e))]
      · cases b.symm.trans (c.legacy k)
  have key' : f.opcode + f.operands.low = 0x0F01 := (key_head ok).symm.trans key
  obtain ⟨⟨low, leg⟩, k⟩ := k.2.resolve_left fun n => by
    have := low_lt (c.low l); omega
  have low := l.clear (·.low) 0 rfl low
  have next :
      byLine ⟨c.d, { c.h with prefix66 := false, rep := .none }, .unscaled, none, c.h.setFields⟩ =
      .next fun m => firstFit (linesAt 0x0F01 .legacy)
        ⟨c.d, { c.h with prefix66 := false, rep := .none, modrm := some m }, .unscaled, none,
          c.h.setFields⟩ := by
    refine Eq.trans ?_ (firstFit_next (s := ⟨c.d, { c.h with prefix66 := false, rep := .none },
      .unscaled, none, c.h.setFields⟩) group7 rfl)
    rw [← key, ← leg]
    exact congrArg (firstFit · _) (candidates_eq c.h)
  rw [next]
  rcases k with (k | k) | ⟨k, n | n⟩
  · omega
  · rw [l.clear (·.imm) [] rfl k.2, Ctx.bytes, (c.notMem (reg k.1)).2.2.1]
    cases f.rm.bare <;> rfl
  · have := facts_hold (c := c) l s (.mandatory .np, true)
      (by simp [factsOf, factIf, ← n]; simp_all)
    exact absurd (eq_of_beq this) pre
  · rw [c.first (by have := c.shape l s; simp_all [shapeOf])]
    show Parser.patient (firstFit _ _) _ = true
    rw [firstFit_none rfl _ fun x m => refuted (List.forall_mem_cons.2 ⟨?_, fun y a => ?_⟩) ?_
      (List.all_eq_true.1 n.2 x m)]
    · exact patient_invalid _
    · simp [test, Head.mandatory, Form.head, leg]
    · exact let ⟨a, b⟩ := plainFacts_hold (c := c) l s y a; (test_plain a).trans b
    · simp [Form.head, leg, MandatoryPrefix.rep]

theorem Selects.row {extra r} (s : Selects E extra read rows) (m : r ∈ rows) : ∀ low ∈ lows E,
    select E extra r low = fill (r.2.tuple, read) (select E extra r low) :=
  List.map_inj_left.1 (List.map_inj_left.1 s.eq r m)

theorem Good.extra {extra} (h : Puts E read i o) (s : Selects E extra read rows)
    (k : rows.all (calm E)) (p : rows.all fun r => portable E r.2 i)
    (x : ∀ r ∈ rows, ∀ c : Ctx ⟨r.1, r.2, o⟩, ∀ y ∈ extra o.low, test c.d c.h c.m y.1 = y.2) :
    Good i (entry rows o) :=
  ⟨List.forall_mem_map.2 fun r m _ _ _ => decodes (f := ⟨r.1, r.2, o⟩) h (s.row m) (x r m)
    fun c _ a b => patient_calm c h.only a b (List.all_eq_true.1 k r m),
    List.forall_mem_map.2 fun r m => ⟨E, h.only, List.all_eq_true.1 p r m⟩⟩

theorem Good.entry (h : Puts E read i o) (s : Selects E (fun _ => []) read rows)
    (k : rows.all (calm E)) (p : rows.all fun r => portable E r.2 i) : Good i (entry rows o) :=
  .extra h s k p fun _ _ _ _ h => nomatch h

def Form.relaxed (f : Form) : Form := { f with operands := relax f.operands }

theorem unprefixed : (cs : List When) → cs.any isPrefix = false → prefixIn cs = .np
  | [], _ => rfl
  | x :: cs, e => by cases x <;> first | exact unprefixed cs e | cases e

theorem meets_relaxed {d x} (e : stable x) : f.relaxed.meets d x = f.meets d x := by
  cases x <;> first | rfl | cases e

theorem headValid_relaxed {d h a} (v : headValid d h) :
    headValid d { h with prefix66 := a, evexB := false } := by
  have : Head.allowsRex2 { h with prefix66 := a, evexB := false } = h.allowsRex2 := rfl
  simp only [headValid, escapeValid, noEvexFields, this] at *
  cases e : h.encoding <;> simp [e] at * <;> grind

theorem grants_relaxed {d a x}
    (hd : f.relaxed.head d = { f.head d with prefix66 := a, evexB := false })
    (p : a = (f.head d).prefix66 ∨ a = false ∧ .split ∉ E) (s : Need.steady E x)
    (g : f.grants d x) : f.relaxed.grants d x := by
  cases x <;> simp only [Need.steady, Form.grants, Bool.and_eq_true] at s g ⊢ <;> try exact g
  case holds => rwa [meets_relaxed s]
  case fails => rwa [meets_relaxed s.1]
  case either => rwa [meets_relaxed s.1, meets_relaxed s.2]
  case mmx => simp only [hd, isMmx, Head.mandatory] at *; grind
  case notMmx => rw [hd, p.resolve_right fun p => p.2 (List.contains_iff_mem.1 s)]; exact g
  case noRounding => rfl

/-- The relaxed form has the same bytes after the opcode. -/
theorem Ctx.relax (c : Ctx f) (l : Only E f.operands) (w : c.Written) {a}
    (hd : f.relaxed.head c.d = { c.h with prefix66 := a, evexB := false })
    (p : a = c.h.prefix66 ∨ a = false ∧ .split ∉ E)
    (mt : ∀ x ∈ f.variant.conditions, f.meets c.d x → f.relaxed.meets c.d x)
    (same : ∀ n, f.relaxed.operandBytes n c.d = f.operandBytes n c.d) :
    ∃ c' : Ctx f.relaxed, c'.d = c.d ∧ ∀ xs,
      c.bytes ⟨.start, [], xs⟩ = c'.bytes ⟨.start, [], xs⟩ := by
  obtain ⟨n, ops, e, r, b⟩ := w
  replace same := same n
  have s : ∀ x ∈ f.operands.needs, x.steady E := by
    have := c.marked l; simp_all [Encode.marked]
  have v := c.valid
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    Bool.and_eq_true, List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, v7⟩, -⟩ := v
  have : f.relaxed.valid c.d := by
    simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
      Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hd ▸ headValid_relaxed v1, fun x m => mt x m (v2 x m)⟩,
      fun x m => grants_relaxed hd p (s x m) (v3 x m)⟩, v4⟩, v5⟩, v6⟩, v7⟩, rfl⟩
  obtain ⟨c', d, k⟩ := context this (same.trans e) r
  exact ⟨c', d, fun xs => (b xs).trans (k xs).symm⟩

theorem Ctx.fresh (c : Ctx f) {t ph xs} (n : ph ≠ .address) : c.stateWith t ⟨ph, [], xs⟩ =
    ⟨c.d, { f.head c.d with modrm := if ph = .start then none else some c.m }, t, none,
      (f.head c.d).setFields⟩ := by simp [Ctx.stateWith, Pos.uses, n]

theorem setFields_evexB (h : Head) :
    Head.setFields { h with evexB := false } = h.setFields.filter (· != .evexB) := by
  simp only [Head.setFields, List.filterMap_cons]
  generalize (h.x4 != 0 && _) = a, (h.vvvv != 0) = b, (h.v4 != 0) = e, (h.aaa != 0#3) = g,
    h.lock = i, h.z = j, h.evexB = k, h.nd = n
  revert a b e g i j k n; decide

section
variable (c : Ctx f) (l : Only E f.operands) (w : c.Written) (t : Twin E read f.operands)
  (sel : select E (fun _ => []) (f.opcode, f.variant) f.operands.low =
    fill (f.variant.tuple, read) (select E (fun _ => []) (f.opcode, f.variant) f.operands.low))
include l w t sel

theorem unprefixed_run (r : f.operands.rounding = none) (rep : f.operands.rep = none)
    (s : .split ∉ E) (e : f.variant.encoding = .legacy)
    (p : f.variant.conditions.any isPrefix = false) (len : f.operands.length = none) :
    ∃ x, run byLine ⟨c.d, { c.h with prefix66 := false, rep := .none }, .unscaled, none,
      c.h.setFields⟩ (c.bytes ⟨.start, [], f.operands.imm⟩) = some (x, []) := by
  have b := c.legacy (by simp [e])
  have n : c.h.rep = .none := by simp [Form.head, e, rep, unprefixed _ p, MandatoryPrefix.rep]
  have hd : f.relaxed.head c.d = { c.h with prefix66 := false } := by
    simp only [Form.head, Form.relaxed, relax, e, r, unprefixed _ p, Form.lengthBits,
      Form.length, len]; rfl
  have mt : ∀ x ∈ f.variant.conditions, f.meets c.d x → f.relaxed.meets c.d x := by
    intro x m
    have := List.any_eq_false.1 p x m
    cases x <;> simp only [Form.meets, Form.shownLength, Form.length, Form.relaxed, relax, r, len] <;>
      first | exact id | cases this rfl
  obtain ⟨c', d, k⟩ := c.relax l w (b ▸ hd) (.inr ⟨rfl, s⟩) mt
    (fun _ => by simp only [Form.operandBytes, Form.writing, hd]; rfl)
  obtain ⟨-, -, i, q, -, e⟩ := byLine_run (c := c') (ph := .start) t.only t.finds sel nofun
  rw [c'.fresh (ph := .start) nofun, d, hd, ← k] at e
  rw [← n]
  exact ⟨_, e⟩

theorem unrounded_run (ok : opcodeOk E f.opcodeKey f.variant) (r : f.operands.rounding.isSome)
    (size : f.operands.size = none) (s : E.contains .static = false) (low : f.operands.low = 0)
    (first : firstLength f.variant = .v128) (k : alone (f.opcode, f.variant)) :
    ∃ m rest, c.bytes ⟨.start, [], f.operands.imm⟩ = m :: rest ∧ ∀ j, ((byLine
      ⟨c.d, { c.h with modrm := some m, evexB := false }, .unscaled, none,
        c.h.setFields.filter (· != .evexB)⟩).bind (β := Instr × DecodeState) j).patient rest := by
  have reg := c.rounds r
  have full : f.rm.bare = false := by simp [RmField.bare, reg]
  have b : f.operands.broadcast = false := by simpa [notMemory reg] using c.broadcasts
  have len : f.relaxed.length = .v128 := by
    unfold Form.length Form.relaxed relax
    cases f.operands.length; exact first; rfl
  have zero : f.lengthBits = 0#2 := by
    have := c.marked l
    unfold Form.lengthBits
    split <;> simp_all [Encode.marked, isStatic]
  have ll : f.lengthBits = f.relaxed.lengthBits :=
    zero.trans (congrArg (Bits.ofNat 2 ·.code) len).symm
  have hd : f.relaxed.head c.d = { c.h with evexB := false } := by
    simp only [Form.head, ll, size]; simp only [Form.relaxed, relax, b]; rfl
  have met : ∀ x ∈ f.variant.conditions, f.meets c.d x := by have := c.valid; simp_all [Form.valid]
  cases fits : f.variant.conditions.all
    (test c.d { c.h with modrm := some c.m, evexB := false } c.m)
  · refine ⟨_, _, c.first full _, fun _ => ?_⟩
    rw [byLine_eq, firstFit_none (m := c.m) (by rfl)]
    · exact patient_invalid _
    intro x (m : x ∈ linesAt c.h.opcodeKey _)
    rw [key_head ok, Form.opcodeKey, low] at m
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 k x m) with e | e
    · rwa [eq_of_beq e]
    refine refuted (vex := true) (List.forall_mem_map.2 fun y a => ?_) nofun e
    obtain ⟨a, n⟩ := List.mem_filter.1 a
    have := meets_test (met y a)
    cases y <;> first | exact this | cases n
  have mt : ∀ x ∈ f.variant.conditions, f.meets c.d x → f.relaxed.meets c.d x := by
    intro x m
    have := List.all_eq_true.1 fits x m
    cases x <;> simp only [Form.meets, hd, show f.relaxed.shownLength = _ from len] <;> try exact id
    all_goals simp [test, lengthOf, Form.head, zero] at this
    · obtain ⟨y, a, e⟩ := this
      cases y <;> simp_all
    · simp [this]
  obtain ⟨c', d, k⟩ := c.relax l w hd (.inl rfl) mt (by
    have : f.relaxed.rm = f.rm := rfl
    intro
    unfold Form.operandBytes
    revert reg; rw [this]; cases f.rm <;> first | exact fun _ => rfl | nofun)
  obtain ⟨-, -, i, q, -, e⟩ := byLine_run (c := c') (ph := .modrm) t.only t.finds sel nofun
  rw [c'.fresh (ph := .modrm) nofun, d, hd, setFields_evexB] at e
  exact ⟨_, _, (k _).trans (c'.first full _), fun _ => patient_bind e⟩

theorem patient_twin (ok : opcodeOk E f.opcodeKey f.variant) (k : relaxes E (f.opcode, f.variant)) :
    (onSomeAmd ⟨c.d, c.h, .unscaled, none, c.h.setFields⟩).patient
      (c.bytes ⟨.start, [], f.operands.imm⟩) := by
  unfold relaxes at k
  split at k <;> simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    ltb_iff] at k
  · obtain ⟨⟨⟨⟨⟨⟨-, r⟩, rep⟩, s⟩, e⟩, p⟩, len⟩ := k
    obtain ⟨_, run⟩ := unprefixed_run c l w t sel (l.clear (·.rounding) none rfl r)
      (l.clear (·.rep) none rfl rep) (by simpa using s) e p (l.clear (·.length) none rfl len)
    exact patient_amd _ (fun _ => rfl) (fun b => nomatch b.symm.trans (c.legacy (by simp [e])))
      fun _ _ _ => patient_fed run
  · obtain ⟨⟨⟨⟨⟨far, size⟩, s⟩, low⟩, first⟩, k⟩ := k
    refine patient_amd _ (fun _ => rfl) (fun b => ?_) fun _ key => ?_
    · rcases Bool.or_eq_true_iff.1 b with e | e
      · exact ⟨_, _, c.first (c.evexB b) _, .inl (c.notReg (c.broadcasts e))⟩
      · obtain ⟨m, rest, a, run⟩ := unrounded_run c l w t sel ok e (l.clear (·.size) none rfl size)
          s (l.clear (·.low) 0 rfl low) first k
        exact ⟨m, rest, a, .inr (.inr run)⟩
    · have : f.opcode + f.operands.low = 0x0F01 := (key_head ok).symm.trans key
      have := low_lt (c.low l)
      omega

end

theorem Good.twin (h : Puts E read i o) (s : Selects E (fun _ => []) read rows)
    (t : Twin E read o) (k : rows.all fun r => calm E r || relaxes E r)
    (p : rows.all fun r => portable E r.2 i) : Good i (Encode.entry rows o) :=
  ⟨List.forall_mem_map.2 fun r m _ _ _ => decodes (f := ⟨r.1, r.2, o⟩) h (s.row m)
    (fun _ _ h => nomatch h) fun c w a b => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 k r m)).elim
      (patient_calm c h.only a b) (patient_twin c h.only w t (s.row m _ (c.low h.only)) a),
    List.forall_mem_map.2 fun r m => ⟨E, h.only, List.all_eq_true.1 p r m⟩⟩

def opRows (code : Nat) (cs : List When) : List Row := [(code, ⟨.legacy, cs, .unscaled⟩)]
def map4Rows (code : Nat) (cs : List When) : List Row :=
  [(code, ⟨.evex, .lengthIn [.v128] :: cs, .unscaled⟩)]
def vectorRows (cs : List When) (p : MandatoryPrefix) (code : Nat)
    (es : List Encodings) : List Row :=
  (es.flatMap fun e => e p).map fun v => (code, { v with conditions := cs ++ v.conditions })

end X86.Encode
