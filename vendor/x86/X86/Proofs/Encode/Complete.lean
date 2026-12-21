-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Yields

/-! From what a line yields to a form that can be written. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM

def isBytes : TupleType → Bool
  | .bytes _ => true
  | _ => false

def isPrefix : When → Bool
  | .mandatory _ | .noRep => true
  | _ => false

def firstLength (v : Variant) : Length := (v.conditions.findSome? shortest).getD .v128
def digitOf (v : Variant) : Nat := ((v.conditions.findSome? regBits).getD (.plain 0)).number
def rmOf (v : Variant) : Option RmField := v.conditions.findSome? rmBits

/-- A condition of the form follows from those that held. -/
def settled (E : Slots) (known : List When) (v : Variant) (c : When) : Bool :=
  match c with
  | .digit n => !E.contains .reg && digitOf v == n && (known.contains c || !E.contains .recorded)
  | .modrm n => known.contains c && !E.contains .reg && !E.contains .rm &&
      0xC0 + 8 * digitOf v + ((rmOf v).getD (.reg (.plain 0))).register.number == n
  | .rexB | .locked => false
  | .register => !E.contains .memory || known.contains c && !E.contains .loose
  | .memory => E.contains .notReg || known.contains c && E.contains .operand && !E.contains .loose
  | .lengthIn lengths => known.contains c && (E.contains .length && v.encoding != .legacy ||
      lengths.contains (firstLength v) && lengths.all ((firstLength v).code ≤ᵇ ·.code))
  | .hasUnless512 _ => known.contains c && E.contains .length && v.encoding != .legacy
  | _ => known.contains c

/-- The form with this opcode can stand for what variant `u` of opcode `key` read. -/
def stands (E : Slots) (key : Nat) (u : Variant) (code : Nat) (v : Variant) : Bool :=
  code + key % align E == key && v.encoding == u.encoding && v.tuple == u.tuple &&
    v.conditions.all (settled E u.conditions v) && digitOf v <ᵇ 8 &&
    (E.contains .operand || (rmOf v).isNone || u.conditions.any (readsModrm false)) &&
    (!E.contains .memory ||
      (isBytes v.tuple || !E.contains .loose && (E.contains .length && v.encoding != .legacy ||
        u.conditions.contains (.lengthIn [firstLength v]))) &&
      (E.contains .broadcast || (broadcastBytes v.tuple).isNone)) &&
    (!E.contains .rounding || E.contains .operand && !E.contains .loose) &&
    (!E.contains .rep || v.encoding == .legacy && !v.conditions.any isPrefix) &&
    (!E.contains .split || !E.contains .rep &&
      v.conditions.contains (.mandatory (prefixIn v.conditions))) &&
    (!E.contains .recorded || !E.contains .loose && !E.contains .reg &&
      (v.conditions.findSome? regBits).isSome &&
      (E.contains .operand || v.conditions.any fun c => (regBits c).isSome && (rmBits c).isSome))

def isLengthIn : When → Bool
  | .lengthIn _ => true
  | _ => false

def allows (E : Slots) (u : Variant) : Bool :=
  (!E.contains .length || u.conditions.any isLengthIn) &&
    (!E.contains .vexOnly || u.encoding != .evex) &&
    (!E.contains .isReg || u.conditions.contains .register)

/-- An opcode and a variant. -/
abbrev Row := Nat × Variant

/-- Some row stands for each opcode and variant of the line. -/
def covers (E : Slots) (first count : Nat) (us : List Variant) (rows : List Row) : Bool :=
  (List.range' first count).all fun key => us.all fun u => rows.any fun (code, v) =>
    stands E key u code v

structure Picks (w : Seen) (first count : Nat) (us : List Variant) : Prop where
  variant : w.v ∈ us
  key : first ≤ w.h.opcodeKey ∧ w.h.opcodeKey < first + count

/-- One of the forms can be written, given the room that reading left. -/
structure Done (w : Seen) (E : Slots) (fs : List Form) (o : Operands) : Prop where
  out : ∀ n (seen : Bool), Only E o → Ok w E o n →
    (E.contains .operand || w.v.conditions.any (readsModrm false) → seen) →
    headLength w.h + flag seen + n ≤ maxLength → ∃ f ∈ fs, (f.bytes 0 w.d).isSome

variable {w : Seen} {E : Slots} {o : Operands} {fs gs : List Form} {first count us}

theorem prefixIn_mem : (cs : List When) →
    .mandatory (prefixIn cs) ∈ cs ∨ prefixIn cs = .np ∧ ∀ p, .mandatory p ∉ cs := by
  intro cs
  induction cs with
  | nil => simp [prefixIn]
  | cons c cs ih => cases c <;> simp_all [prefixIn]

theorem keep_eq {α s} {x empty : α} (e : keep E s x empty = x) (n : s ∉ E) : x = empty := by
  simp_all [keep]

theorem code_inj {a b : Length} (e : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | cases e
theorem code_lt (l : Length) : l.code < 3 := by cases l <;> decide

theorem rmOf_eq {v x} (e : rmOf v = some x) : ∃ n < 8, x = .reg (.plain n) := by
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some e
  cases c <;> cases e
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  · exact ⟨0, by decide, rfl⟩

theorem regBits_plain (v : Variant) :
    (v.conditions.findSome? regBits).getD (.plain 0) = .plain (digitOf v) := by
  unfold digitOf
  cases e : v.conditions.findSome? regBits; · rfl
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some e
  cases c <;> cases e <;> rfl

theorem key_parts {h : Head} (m : h.map < 8) :
    mapOf h.opcodeKey = h.map ∧ byte h.opcodeKey = h.opcode ∧
      h.opcodeKey % 256 = h.opcode.toNat := by
  have : h.opcode.toNat < 256 := h.opcode.isLt
  have low : h.opcodeKey % 256 = h.opcode.toNat := by simp only [Head.opcodeKey]; omega
  refine ⟨?_, BitVec.eq_of_toNat_eq (by simpa [byte] using low), low⟩
  have : h.opcodeKey / 256 = [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map := by
    simp only [Head.opcodeKey]; omega
  rw [mapOf, this]
  revert m; generalize h.map = n; revert n; decide

theorem mandatory_parts {h} (t : Tidy h) (e : h.encoding = .legacy ∨ h.map = 4) :
    (h.mandatory = .p66 → h.prefix66) ∧ h.mandatory.rep = h.rep := by
  have : h.pp = .np ∨ h.prefix66 = (h.pp == .p66) ∧ h.rep = h.pp.rep :=
    e.imp (t.legacy · |>.1) (t.map4 · |>.2)
  revert this
  unfold Head.mandatory
  cases h.rep <;> cases h.prefix66 <;> cases h.pp <;> decide

theorem recorded_fields (a : Bits 3) (m : Byte) :
    Bits.field (n := 11) (a ++ m) 6 2 = m.field 6 2 ∧
      Bits.field (n := 11) (a ++ m) 0 3 = m.field 0 3 := by
  revert a m; decide +kernel

theorem byte_fields (m : Byte) : byte (64 * m.field 6 2 + 8 * m.field 3 3 + m.field 0 3) = m := by
  revert m; decide +kernel

/-- A head whose prefixes the other has too. -/
structure Below (d : Dialect) (a b : Head) : Prop where
  same : a.encoding = b.encoding ∧ a.map = b.map ∧ a.opcode = b.opcode
  flags : (a.lock → b.lock) ∧ (a.prefix67 → b.prefix67) ∧ (a.rex → b.rex) ∧ (a.rex2 → b.rex2) ∧
    (a.w → b.w) ∧ (a.evexB → b.evexB) ∧ (a.nd → b.nd)
  legacy : (a.prefix66 → b.prefix66) ∧ (a.rep ≠ .none → b.rep ≠ .none)
  seg : (a.seg = none ∨ a.seg = b.seg) ∧ (a.prefix3E → b.prefix3E)
  bits : a.r ≤ b.r ∧ a.x ≤ b.x ∧ a.b ≤ b.b ∧ a.x4 ≤ b.x4 ∧ a.v4 ≤ b.v4
  vvvv : (b.encoding = .legacy → a.vvvv = 0) ∧ (d.is64Bit = false → a.vvvv < 8)
  ll : b.evexB = false → a.ll.toNat ≤ b.ll.toNat
  mask : b.encoding ≠ .evex → a.aaa = 0#3 ∧ a.z = false

theorem Below.valid {a} (k : Below w.d a w.h) : headValid w.d a := by
  obtain ⟨⟨en, mp, op⟩, _, -, _, _, _, ll, _⟩ := k
  have v := w.parsed.valid
  have := w.parsed.v4; have := w.high
  have : w.h.evexB = false → w.h.ll = 0#2 → a.ll = 0#2 := by
    intro b z; have := ll b; apply BitVec.eq_of_toNat_eq; simp_all [Bits.toNat]
  have al : a.allowsRex2 = w.h.allowsRex2 := by simp only [Head.allowsRex2, Head.opcodeKey, mp, op]
  have ar : Head.allowsRex2 { w.h with vvvv := 0, v4 := 0 } = w.h.allowsRex2 := rfl
  simp only [headValid, escapeValid, noEvexFields, en, mp, al, ar] at *
  cases e : w.h.encoding <;> simp [e] at * <;> grind

theorem flag_le : ∀ {a b : Bool}, (a → b) → flag a ≤ flag b := by decide

theorem Below.length {a} (k : Below w.d a w.h) : headLength a ≤ headLength w.h := by
  obtain ⟨⟨en, mp, -⟩, ⟨lock, p67, rex, _, _, -⟩, ⟨p66, rep⟩, seg, _, -⟩ := k
  have : w.h.encoding = .legacy → w.h.rex2 → w.h.map < 2 := by
    have := w.parsed.valid
    intro e r; simp_all [headValid, escapeValid]
  have := flag_le lock; have := flag_le p67; have := flag_le rex; have := flag_le p66
  have : flag (a.prefix3E || a.seg.isSome) ≤ flag (w.h.prefix3E || w.h.seg.isSome) :=
    flag_le (by grind)
  have : flag (a.rep != .none) ≤ flag (w.h.rep != .none) := flag_le (by simpa using rep)
  have := flag_lt a.rex
  simp only [headLength, prefixCount, en, mp]
  cases e : w.h.encoding <;> grind

/-- What `stands`, `Only` and `Ok` say of a form. -/
structure Fits (w : Seen) (E : Slots) (f : Form) (n : Nat) : Prop where
  key : f.opcode + w.h.opcodeKey % align E = w.h.opcodeKey
  encoding : f.variant.encoding = w.h.encoding
  tuple : f.variant.tuple = w.v.tuple
  settles : ∀ c ∈ f.variant.conditions, settled E w.v.conditions f.variant c
  digit : digitOf f.variant < 8
  seen : .operand ∈ E ∨ rmOf f.variant = none ∨ w.v.conditions.any (readsModrm false)
  scale : .memory ∈ E → (isBytes w.v.tuple ∨ .loose ∉ E ∧ (.length ∈ E ∧ w.h.encoding ≠ .legacy ∨
    .lengthIn [firstLength f.variant] ∈ w.v.conditions)) ∧
    (.broadcast ∈ E ∨ broadcastBytes w.v.tuple = none)
  rounding : .rounding ∈ E → .operand ∈ E ∧ .loose ∉ E
  rep : .rep ∈ E → ∀ c ∈ f.variant.conditions, isPrefix c = false
  split : .split ∈ E → .mandatory (prefixIn f.variant.conditions) ∈ f.variant.conditions
  recorded : .recorded ∈ E → .loose ∉ E ∧ (∃ c ∈ f.variant.conditions, (regBits c).isSome) ∧
    (.operand ∈ E ∨ ∃ c ∈ f.variant.conditions, (regBits c).isSome ∧ (rmBits c).isSome)
  only : Only E f.operands
  ok : Ok w E f.operands n

theorem Fits.of {code v n} (k : stands E w.h.opcodeKey w.v code v) (only : Only E o)
    (ok : Ok w E o n) : Fits w E ⟨code, v, o⟩ n := by
  simp [stands, w.encoding, ← Decidable.imp_iff_not_or] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, l⟩ := k
  rw [b, c] at g
  exact ⟨a, b, c, d, e, by simpa [or_assoc] using f, g, h, fun x => (i x).2, fun x => (j x).2,
    fun x => ⟨(l x).1.1.1, (l x).1.2, (l x).2⟩, only, ok⟩

namespace Fits
variable {f : Form} {n : Nat} (k : Fits w E f n)
include k

theorem marks : (.operand ∈ E ↔ f.operands.rm.any (!·.bare)) ∧
    (f.operands.rm.any (·.isMemory) → .memory ∈ E) ∧
    (.notReg ∈ E → f.operands.rm.any (·.isMemory)) ∧
    (.length ∈ E → w.h.encoding ≠ .legacy → f.operands.length.isSome) := by
  have never : f.operands.needs.any Need.never = false := by
    rw [List.any_eq_false]
    intro x m; have := k.ok.needs x m
    cases x <;> simp_all [Need.never, Granted]
  have legacy : f.operands.needs.any Need.legacy → w.h.encoding = .legacy := by
    rw [List.any_eq_true]
    rintro ⟨x, m, e⟩; have := k.ok.needs x m
    unfold Need.legacy at e
    split at e <;> simp_all [Granted, isMmx]
  have := k.only.marked
  simp only [never, marked, ← List.contains_iff_mem] at *
  grind

theorem formed : (.memory ∈ E → .operand ∈ E) ∧ (.operand ∈ E → .rm ∈ E) := by
  have := k.only.formed
  simp [wellFormed, implies] at this
  grind

theorem absent : (.reg ∉ E → f.operands.reg = none) ∧ (.rm ∉ E → f.operands.rm = none) ∧
    (.rep ∉ E → f.operands.rep = none) ∧ (.rounding ∉ E → f.operands.rounding = none) ∧
    (.broadcast ∉ E → f.operands.broadcast = false) ∧
    (.recorded ∉ E → f.operands.recorded = none) :=
  have e := k.only.within
  ⟨keep_eq (congrArg (·.reg) e), keep_eq (congrArg (·.rm) e), keep_eq (congrArg (·.rep) e),
    keep_eq (congrArg (·.rounding) e), keep_eq (congrArg (·.broadcast) e),
    keep_eq (congrArg (·.recorded) e)⟩

theorem key_eq : f.opcodeKey = w.h.opcodeKey := by
  have x := k.key; have y := k.ok.low; have := (key_parts w.parsed.tidy.map).2.2
  have : align E = 16 ∨ align E = 8 ∨ align E = 2 ∨ align E = 1 := by unfold align; grind
  unfold Form.opcodeKey
  rcases this with a | a | a | a <;> rw [a] at x y <;> omega

theorem map : mapOf f.opcodeKey = w.h.map := k.key_eq ▸ (key_parts w.parsed.tidy.map).1
theorem opcode : byte f.opcodeKey = w.h.opcode := k.key_eq ▸ (key_parts w.parsed.tidy.map).2.1

theorem pre {p} (e : .mandatory p ∈ f.variant.conditions) : w.h.mandatory = p := by
  simpa [test] using w.holds (.mandatory p) (by simpa [settled] using k.settles _ e)

theorem narrow (e : f.operands.size.any fun s => (s == .b16) != (w.d.mode.codeSize == .b16)) :
    w.h.prefix66 :=
  let ⟨s, a, b⟩ := (Option.any_eq_true ..).1 e
  k.ok.size s a b

theorem prefixes : ((f.head w.d).prefix66 → w.h.prefix66) ∧
    ((f.head w.d).rep ≠ .none → w.h.rep ≠ .none) := by
  have a : prefixIn f.variant.conditions = .np ∨ w.h.mandatory = prefixIn f.variant.conditions :=
    (prefixIn_mem _).elim (.inr <| k.pre ·) (.inl ·.1)
  have := mandatory_parts w.parsed.tidy; have := k.narrow; have := k.ok.rep
  have : MandatoryPrefix.np.rep = .none ∧ MandatoryPrefix.p66.rep = .none := ⟨rfl, rfl⟩
  simp only [Form.head, k.map, k.encoding] at *
  cases q : f.operands.rep <;> grind

theorem mandatory (e : .mandatory (prefixIn f.variant.conditions) ∈ f.variant.conditions) :
    (f.head w.d).mandatory = w.h.mandatory := by
  have rep := k.absent.2.2.1 fun r => by simpa [isPrefix] using k.rep r _ e
  have t := w.parsed.tidy
  have := (t.legacy · |>.1); have := t.map4; have := t.vector; have := k.narrow
  simp only [Form.head, k.map, k.encoding, rep, ← k.pre e, Head.mandatory] at *
  generalize Option.any _ f.operands.size = z at *
  by_cases w.h.map = 4 <;> cases e : w.h.encoding <;> cases r : w.h.rep <;>
    cases x : w.h.prefix66 <;> cases y : w.h.pp <;> cases z <;> simp_all [MandatoryPrefix.rep]

theorem wide (e : (f.head w.d).w) : w.h.w := by
  simp only [Form.head, Bool.or_eq_true, List.any_eq_true] at e
  rcases e with e | ⟨c, m, e⟩
  · exact k.ok.wide e
  · have := w.holds c
    have := k.settles c m
    unfold setsW at e
    split at e <;> simp_all [settled, test, wAllows]

theorem reg : RegOk w f.reg := by
  unfold Form.reg
  cases e : f.operands.reg
  · rw [Option.none_or, regBits_plain]; exact ⟨rfl, within_low k.digit _⟩
  · exact k.ok.reg _ e

omit k in
theorem rm_cases (f : Form) : f.operands.rm = some f.rm ∨ f.operands.rm = none ∧
    (f.rm = .inOpcode (.plain 0) ∨ rmOf f.variant = some f.rm ∧ ∃ n < 8,
      f.rm = .reg (.plain n)) := by
  unfold Form.rm
  cases f.operands.rm; rotate_left; · exact .inl rfl
  refine .inr ⟨rfl, ?_⟩
  cases e : f.variant.conditions.findSome? rmBits
  · exact .inl rfl
  · exact .inr ⟨e, rmOf_eq e⟩

theorem rm : f.rm.register.fits w.d w.h ∧ Within f.rm.baseNumber w.h.b ∧
    Within f.rm.indexNumber (w.h.x + w.h.x4) ∧ (∀ r, f.rm.vectorIndex = some r → VvvvOk w r) ∧
    f.rm.base = f.operands.rm.bind (·.base) ∧ f.rm.isMemory = f.operands.rm.any (·.isMemory) := by
  rcases rm_cases f with e | ⟨e, a | ⟨-, n, lt, a⟩⟩ <;> rw [e]
  · obtain ⟨_, -, x⟩ := k.ok.rm
    exact ⟨(x _ e).fits, (x _ e).base, (x _ e).index, (x _ e).vector, rfl, rfl⟩
  · rw [a]; exact ⟨rfl, within_low (by decide) _, within_low (by decide) _, nofun, rfl, rfl⟩
  · rw [a]; exact ⟨rfl, within_low lt _, within_low (Nat.succ_pos 7) _, nofun, rfl, rfl⟩

theorem operand (e : .operand ∈ E) : f.operands.rm = some f.rm ∧ f.rm.bare = false := by
  have := k.marks.1.1 e
  rcases rm_cases f with a | ⟨a, -⟩ <;> simp_all

theorem kind (e : .operand ∈ E) (l : .loose ∉ E) :
    f.rm.isRegister = (w.m.field 6 2 == 3) ∧ f.rm.isMemory = !(w.m.field 6 2 == 3) := by
  obtain ⟨a, b⟩ := k.operand e
  obtain ⟨_, -, x⟩ := k.ok.rm
  rw [(x _ a).kind (by simpa using l) b]
  revert b; cases f.rm <;> simp [RmField.bare, RmField.isRegister, RmField.isMemory]

theorem vvvv : VvvvOk w f.vvvv := by
  unfold Form.vvvv
  cases e : f.operands.vvvv; rotate_left; · exact k.ok.vvvv _ e
  cases a : f.rm.vectorIndex; rotate_left; · exact k.rm.2.2.2.1 _ a
  exact ⟨rfl, Nat.zero_le _, fun _ => rfl, fun _ => Nat.succ_pos 7, rfl⟩

theorem rex : ((f.head w.d).rex → w.h.rex) ∧ ((f.head w.d).rex2 → w.h.rex2) := by
  have t := w.parsed.tidy
  have := t.legacy; have := t.map4; have := t.x; have := k.wide
  have := k.reg.2; have := k.rm.2.1; have := k.rm.2.2.1
  have nr : ∀ r : RegField, r.fits w.d w.h → r.needsRex → w.h.rex := by
    intro r; cases r <;> simp_all [RegField.fits, RegField.needsRex]
  have := nr _ k.reg.1; have := nr _ k.rm.1
  clear nr
  have := t.rex2
  have : .rex2 ∈ f.variant.conditions → w.h.rex2 :=
    fun e => w.holds .rex2 (by simpa [settled] using k.settles _ e)
  simp only [Form.head, k.map, k.encoding, Within, bit3, bit4] at *
  cases a : w.h.rex <;> cases b : w.h.rex2 <;> cases c : w.h.encoding <;>
    simp_all <;> omega

theorem regFits {r : RegField} (e : r.fits w.d w.h)
    (m : r.needsRex → f.reg.needsRex ∨ f.rm.register.needsRex) : r.fits w.d (f.head w.d) := by
  have := k.rex.1
  have := w.parsed.tidy.vector
  cases r <;> simp only [RegField.fits] at *
  · exact e
  · simp only [Form.head, k.map, k.encoding]
    rcases m rfl with m | m <;> cases c : w.h.encoding <;> simp_all
  · simp_all
  · rwa [show (f.head w.d).encoding = _ from k.encoding]

theorem override : f.segOverride = none ∨ f.segOverride = w.h.seg ∧ f.operands.seg = w.h.seg := by
  have := k.ok.seg
  show Option.filter (· != usualSeg f.rm.base) _ = _ ∨
    Option.filter (· != usualSeg f.rm.base) _ = _ ∧ _
  rw [k.rm.2.2.2.2.1]
  cases a : f.operands.seg <;> cases b : w.h.seg <;> simp_all [Option.filter, Decidable.em]

/-- The segment when 3E is among the prefixes. -/
theorem noTrack (e : f.operands.noTrack) :
    w.h.seg = if w.d.allSegments || !w.d.is64Bit then some .ds else none := by
  have := k.ok.noTrack e; have := w.parsed.prefix3E; have := w.parsed.valid
  cases a : w.d.allSegments <;> cases b : w.d.is64Bit <;> cases c : w.h.seg <;>
    simp_all [headValid]

theorem seg : ((f.head w.d).seg = none ∨ (f.head w.d).seg = w.h.seg) ∧
    ((f.head w.d).prefix3E → w.h.prefix3E ∧ w.h.seg.getD .ds = .ds) := by
  have := k.override; have := k.noTrack; have := k.ok.noTrack; have := w.parsed.ds
  simp only [Form.head]
  grind

theorem rounded (e : f.operands.rounding.isSome) :
    w.h.evexB ∧ lengthOf w.h w.m = 2 ∧ f.rm.isRegister := by
  have r := k.rounding (Decidable.by_contra fun n => by simp [k.absent.2.2.2.1 n] at e)
  simp [lengthOf, k.kind r.1 r.2, k.ok.rounding e]

theorem broadcast (e : f.operands.broadcast) :
    f.rm.isMemory ∧ w.h.evexB ∧ (broadcastBytes w.v.tuple).isSome := by
  have := k.ok.broadcast (by
    simpa using Decidable.by_contra fun n => by simp [k.absent.2.2.2.2.1 n] at e)
  simpa [e, k.rm.2.2.2.2.2] using this

theorem length : f.length.code = lengthOf w.h w.m ∨
    f.length = firstLength f.variant ∧ ¬(.length ∈ E ∧ w.h.encoding ≠ .legacy) := by
  have := k.marks.2.2.2
  unfold Form.length
  cases e : f.operands.length
  · exact .inr ⟨rfl, by simp_all⟩
  · exact .inl (k.ok.length _ e)

theorem length_le : f.length.code ≤ lengthOf w.h w.m := by
  rcases k.length with e | ⟨e, n⟩; · omega
  rw [e]
  cases a : f.variant.conditions.findSome? shortest
  · simp [firstLength, a]
  obtain ⟨c, m, a⟩ := List.exists_of_findSome?_eq_some a
  have := k.settles c m; have := w.holds c; have := k.encoding
  cases c <;> simp [shortest, settled, test] at * <;> grind

omit k in
theorem ll {d} (e : f.operands.rounding = none) : (f.head d).ll.toNat = f.length.code := by
  simp only [Form.head, Form.lengthBits, e]; cases f.length <;> rfl

theorem below : Below w.d (f.head w.d) w.h := by
  have t := w.parsed.tidy
  refine ⟨⟨k.encoding, k.map, k.opcode⟩, ⟨k.ok.lock, ?_, k.rex.1, k.rex.2, k.wide, ?_, k.ok.nd⟩,
    k.prefixes, ⟨k.seg.1, fun e => (k.seg.2 e).1⟩, ?_, ⟨k.vvvv.2.2.1, k.vvvv.2.2.2.1⟩, ?_, ?_⟩
  · intro e
    obtain ⟨s, a, b⟩ := (Option.any_eq_true ..).1 e
    exact k.ok.addr s a (by simpa using b)
  · exact fun e => (Bool.or_eq_true_iff.1 e).elim (k.broadcast · |>.2.1) (k.rounded · |>.1)
  · have := k.reg.2; have := k.rm.2.1; have := k.rm.2.2.1; have := k.vvvv.2.1
    have := t.r; have := t.x; have := t.b; have := t.x4; have := t.v4
    simp only [Form.head, Within, upper, bit3, bit4] at *
    omega
  · intro b
    rw [ll (by simpa [b] using k.rounded)]
    simpa [lengthOf, b] using k.length_le
  · intro e
    simpa [Form.head, e] using k.ok.mask

theorem shown : f.shownLength.code = lengthOf w.h w.m ∨
    f.shownLength = firstLength f.variant ∧ ¬(.length ∈ E ∧ w.h.encoding ≠ .legacy) := by
  unfold Form.shownLength
  split
  · exact .inl (k.rounded ‹_›).2.1.symm
  · exact k.length

theorem digit_eq (e : .reg ∉ E) : f.reg.number % 8 = digitOf f.variant := by
  rw [Form.reg, k.absent.1 e, Option.none_or, regBits_plain]
  exact Nat.mod_eq_of_lt k.digit

theorem fixed {b} (m : .modrm b ∈ f.variant.conditions) : w.m.toNat = b ∧ .rm ∉ E ∧
    ∃ r, f.rm = .reg r ∧ 0xC0 + 8 * (f.reg.number % 8) + r.number % 8 = b := by
  have s := k.settles _ m
  simp [settled] at s
  refine ⟨by simpa [test] using w.holds _ s.1.1.1, s.1.2, ?_⟩
  cases e : rmOf f.variant
  · cases List.findSome?_eq_none_iff.1 e _ m
  · obtain ⟨r, lt, rfl⟩ := rmOf_eq e
    refine ⟨.plain r, by rw [Form.rm, k.absent.2.1 s.1.2]; exact congrArg (Option.getD · _) e, ?_⟩
    rw [k.digit_eq s.1.1.2, ← s.2, e]
    exact congrArg _ (Nat.mod_eq_of_lt lt)

theorem meets : ∀ c ∈ f.variant.conditions, f.meets w.d c := by
  intro c m
  have s := k.settles c m
  have t := w.holds c
  cases c <;> simp only [settled, Form.meets, test, List.contains_iff_mem] at * <;>
    try exact t s
  case mandatory p =>
    rw [k.mandatory ((prefixIn_mem _).resolve_right fun h => h.2 _ m)]; exact t s
  case noRep => simpa [eq_of_beq (t s)] using k.prefixes.2
  case w b =>
    have : setsW (.w b) → (f.head w.d).w := fun e => by
      simp only [Form.head, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨_, m, e⟩
    have := k.wide
    cases b <;> simp_all [wAllows, setsW] <;> grind
  case rex2 => simp [Form.head, k.encoding, (w.parsed.tidy.rex2 (t s)).2, m]
  case noRex2 => have := k.rex.2; grind
  case digit => have := k.digit_eq; grind
  case modrm =>
    obtain ⟨-, -, r, a, b⟩ := k.fixed m
    simp [a, b, RmField.isMemory, RmField.register]
  case register => have := k.kind; have := k.marks; have := k.formed; have := k.rm; grind
  case memory => have := k.kind; have := k.marks; have := k.rm; grind
  case lengthIn => have := k.shown; have := k.encoding; have := @code_inj f.shownLength; grind
  case hasUnless512 =>
    have := k.shown; have := k.encoding; have := @code_inj f.shownLength .v512; grind
  all_goals cases s

omit k in
theorem steady {c} (l : lasting c) (n : c ≠ .w .size32) : f.meets w.d c = test w.d w.h w.m c := by
  unfold lasting at l
  split at l <;> first | rfl | simp_all

theorem lasts {c} (l : lasting c) (t : test w.d w.h w.m c) : f.meets w.d c := by
  by_cases n : c = .w .size32
  · have := k.wide
    simp only [n, test, Form.meets, wAllows] at *
    grind
  · rwa [steady l n]

theorem grants : ∀ x ∈ f.operands.needs, f.grants w.d x := by
  intro x m
  have g := k.ok.needs x m
  have en : (f.head w.d).encoding = w.h.encoding := k.encoding
  cases x <;> simp only [Granted, Form.grants] at *
  case holds => exact k.lasts g.1 g.2
  case fails => simp [steady g.1 g.2.1, g.2.2]
  case either => exact Bool.or_eq_true_iff.2 (g.2.2.imp (k.lasts g.1) (k.lasts g.2.1))
  case encoding => simp [k.encoding, g]
  case notEncoding => simp [k.encoding, g]
  case mmx =>
    have := k.prefixes
    have : w.h.encoding = .legacy → (f.head w.d).pp = .np := fun e => by
      simp [Form.head, k.encoding, e]
    simp only [isMmx, Head.mandatory, en] at *
    grind
  case notMmx =>
    simpa [isMmx, en, k.mandatory (k.split (by simpa using g.2)),
      ← Decidable.imp_iff_not_or] using g.1
  case noRounding => simpa [g] using k.ok.rounding
  case tracked => simpa [g] using k.seg.2

theorem valid : f.valid w.d := by
  have vv : ∀ r, VvvvOk w r → r.fits w.d (f.head w.d) :=
    fun r x => k.regFits x.1 (by simp [x.2.2.2.2])
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons]
  refine ⟨⟨⟨⟨⟨⟨⟨k.below.valid, k.meets⟩, k.grants⟩, k.regFits k.reg.1 .inl, k.regFits k.rm.1 .inr,
    vv _ k.vvvv, nofun⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact (Option.all_eq_true ..).2 fun r e => vv r (k.rm.2.2.2.1 r e)
  · have := k.noTrack; have := k.override; have := k.ok.seg
    simp only [Form.head]
    generalize (w.d.allSegments || !w.d.is64Bit) = all at *
    cases a : f.operands.noTrack <;> cases b : f.operands.seg <;> cases all <;> grind
  · have := k.broadcast; rw [k.tuple]; grind
  · have := k.rounded; have := k.ok.length; have := @code_inj (b := .v512)
    cases a : f.operands.rounding <;> cases b : f.operands.length <;> simp_all

theorem scale_eq (e : f.rm.isMemory) :
    dispScale (f.head w.d) f.variant.tuple = dispScale w.h w.v.tuple := by
  have m := k.marks.2.1 (k.rm.2.2.2.2.2 ▸ e)
  have r : f.operands.rounding = none := by
    have := k.rounded
    cases a : f.rm <;> simp_all [RmField.isMemory, RmField.isRegister]
  have whole : operandBytes (16 * 2 ^ f.length.code) w.v.tuple =
      operandBytes (16 * 2 ^ w.h.ll.toNat) w.v.tuple := by
    rcases (k.scale m).1 with a | ⟨l, a⟩
    · revert a; cases w.v.tuple <;> simp [isBytes, operandBytes]
    have : lengthOf w.h w.m = w.h.ll.toNat := by
      have := (k.kind (k.formed.1 m) l).2
      simp_all [lengthOf]
    have := k.length; have := w.holds (.lengthIn [firstLength f.variant])
    simp [test] at this
    grind
  have b : (f.head w.d).evexB = f.operands.broadcast := by simp [Form.head, r]
  simp only [dispScale, ll r, k.tuple, whole, b]
  rcases (k.scale m).2 with a | a
  · rw [k.ok.broadcast (by simpa using a), ← k.rm.2.2.2.2.2, e]
    cases broadcastBytes w.v.tuple <;> simp
  · simp [a]

theorem operandBytes_eq (b : f.rm.bare = false) : f.operandBytes 0 w.d =
    (rmBytes w.d.is64Bit (f.operands.addressSize.getD w.d.mode.codeSize)
      (fun sib => { f.writing 0 w.d sib with dispUnit := dispScale w.h w.v.tuple }) f.rm).map
      (modrmBytes f.reg.number) := by
  have := k.scale_eq
  unfold Form.operandBytes
  revert this b
  cases f.rm <;> intro b this
  · cases b
  · rfl
  all_goals rw [← this rfl]; rfl

theorem unrecorded (e : f.operands.recorded = none) : ∃ ops, f.operandBytes 0 w.d = some ops ∧
    ops.length + f.operands.imm.length ≤ flag (!f.rm.bare) + n := by
  obtain ⟨j, le, x⟩ := k.ok.rm
  cases b : f.rm.bare
  · rw [k.operandBytes_eq b]
    rcases rm_cases f with a | ⟨-, a | ⟨-, _, -, a⟩⟩
    · obtain ⟨rb, c, l⟩ := (x _ a).short
      simp [Form.writing, e, Bits.field, Bits.slice, Bits.zext, c, modrmBytes, flag]; omega
    all_goals simp [a, rmBytes, modrmBytes, flag]; omega
  · revert b; unfold Form.operandBytes
    cases f.rm <;> simp [RmField.bare, RmField.isMemory, RmField.isRegister]; omega

theorem recorded_exact {x} (e : f.operands.recorded = some x) : f.rm.bare = false ∧
    ∃ rest, f.operandBytes 0 w.d = some (w.m :: rest) ∧ rest.length + f.operands.imm.length ≤ n := by
  have r : .recorded ∈ E := Decidable.by_contra fun n => by simp [k.absent.2.2.2.2.2 n] at e
  obtain ⟨j, le, y⟩ := k.ok.rm
  obtain ⟨loose, ⟨c, m, reg⟩, op | ⟨c, m, reg, rm⟩⟩ := k.recorded r
  · obtain ⟨a, b⟩ := k.operand op
    have digit : f.reg.number % 8 = w.m.field 3 3 := by
      cases c <;> cases reg
      · have := k.settles _ m; have := w.holds (.digit ‹_›); have := k.digit_eq
        simp_all [settled, test]
      · exact absurd (k.formed.2 op) (k.fixed m).2.1
    obtain ⟨rb, c, l, form, rm⟩ := (y _ a).exact (by simpa using loose) b
    refine ⟨b, rb.rest, ?_, by omega⟩
    simp only [k.operandBytes_eq b, Form.writing, e, k.ok.recorded x e, Option.map_some,
      Option.getD_some,
      recorded_fields, c, Option.map_some, modrmBytes, form, rm, digit, byte_fields]
  · cases c <;> cases reg <;> cases rm
    obtain ⟨b, -, r, a, c⟩ := k.fixed m
    refine ⟨by rw [a]; rfl, [], ?_, by simp; omega⟩
    simp [Form.operandBytes, a, modrmBytes, c, ← b, byte]

theorem written {seen : Bool}
    (s : E.contains .operand || w.v.conditions.any (readsModrm false) → seen)
    (room : headLength w.h + flag seen + n ≤ maxLength) : (f.bytes 0 w.d).isSome := by
  have : flag (!f.rm.bare) ≤ flag seen := flag_le fun b => s <| by
    have := k.seen; have := k.marks.1
    rcases rm_cases f with a | ⟨-, a | ⟨a, -⟩⟩
    · simp_all
    · rw [a] at b; cases b
    · simp_all
  have := k.below.length
  cases e : f.operands.recorded
  · obtain ⟨ops, a, l⟩ := k.unrecorded e
    simp [Form.bytes, a, e, k.valid, length_headBytes]; omega
  · obtain ⟨b, rest, a, l⟩ := k.recorded_exact e
    simp [b, flag_true] at *
    simp [Form.bytes, a, e, k.valid, length_headBytes, k.ok.recorded _ e, k.below.same]; omega

end Fits

theorem Done.one {code v} (k : stands E w.h.opcodeKey w.v code v) : Done w E [⟨code, v, o⟩] o :=
  ⟨fun _ _ only ok seen room => ⟨_, .head _, (Fits.of k only ok).written seen room⟩⟩

theorem Done.left (h : Done w E fs o) : Done w E (fs ++ gs) o :=
  ⟨fun n s a b c d => let ⟨f, m, e⟩ := h.out n s a b c d; ⟨f, List.mem_append_left _ m, e⟩⟩
theorem Done.right (h : Done w E gs o) : Done w E (fs ++ gs) o :=
  ⟨fun n s a b c d => let ⟨f, m, e⟩ := h.out n s a b c d; ⟨f, List.mem_append_right _ m, e⟩⟩

theorem Done.always (h : ∀ d, fs.any fun f => (f.bytes 0 d).isSome) : Done w E fs o :=
  ⟨fun _ _ _ _ _ _ => List.any_eq_true.1 (h _)⟩

def entry (rows : List Row) (o : Operands) : List Form := rows.map fun r => ⟨r.1, r.2, o⟩

theorem Done.entry {rows} (p : Picks w first count us) (k : covers E first count us rows) :
    Done w E (entry rows o) o := by
  simp only [covers, List.all_eq_true, List.any_eq_true, List.mem_range'_1] at k
  obtain ⟨r, m, k⟩ := k _ p.key _ p.variant
  refine ⟨fun n s a b c d => ?_⟩
  obtain ⟨_, h, e⟩ := (Done.one k).out n s a b c d
  exact ⟨_, List.mem_map_of_mem m, List.mem_singleton.1 h ▸ e⟩

/-- Among the lines for the opcode, one with conditions `cs` comes before any with those of `u`. -/
def precedes (cs : List When) (key : Nat) (u : Variant) : Bool :=
  (((linesAt key u.encoding).map (·.1.conditions)).takeWhile (· != u.conditions)).contains cs

theorem not_before {α β} [BEq β] [LawfulBEq β] {p : β → Bool} {g : α → β} {l x b}
    (e : List.find? (fun a => p (g a)) l = some x)
    (m : b ∈ (l.map g).takeWhile (· != g x)) : p b = false := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    rw [List.find?_cons] at e
    split at e
    · cases e; simp at m
    · rw [List.map_cons, List.takeWhile_cons] at m
      split at m
      · exact (List.mem_cons.1 m).elim (· ▸ ‹_›) (ih e)
      · cases m

theorem Seen.earlier {cs} (k : precedes cs w.h.opcodeKey w.v) : cs.all (test w.d w.h w.m) = false :=
  let ⟨_, e⟩ := w.first
  not_before (p := (List.all · _)) e (w.encoding ▸ List.contains_iff_mem.1 k)

/-- Whatever the line reads can be written. -/
structure Covers (forms : Instr → List Form) (l : Line) : Prop where
  out : ∀ w : Seen, Picks w l.first l.count l.variants → ∀ s bs i s' bs',
    At w.d w.h w.m w.v.tuple
      ⟨if w.v.conditions.any (readsModrm false) then .modrm else .start, 0⟩ s bs →
    run l.read s bs = some ((i, s'), bs') → ∃ f ∈ forms i, (f.bytes 0 w.d).isSome

theorem Allows.start {b : Bool} (a : allows E w.v) :
    Allows w E ⟨if b then .modrm else .start, 0⟩ := by
  simp [allows, ← Decidable.imp_iff_not_or, w.encoding] at a
  refine ⟨fun x => ?_, fun x => a.1.2 (by simpa using x), fun _ => by cases b <;> nofun,
    fun _ _ => by cases b <;> rfl, fun x => eq_of_beq (w.holds _ (a.2 (by simpa using x)))⟩
  obtain ⟨c, m, e⟩ := a.1.1 (by simpa using x)
  have t := w.holds c m
  cases c <;> cases e
  simp [test] at t
  obtain ⟨l, -, t⟩ := t
  exact t ▸ code_lt l

theorem Covers.gets {forms read}
    (h : ∀ w, Picks w first count us → Gets w E read fun i o => Done w E (forms i) o)
    (k : us.all (allows E)) : Covers forms ⟨first, count, us, read⟩ := by
  refine ⟨fun w p s bs i s' bs' t e => ?_⟩
  have a := List.all_eq_true.1 k _ p.variant
  obtain ⟨q, t, o, n, done, only, ok, le, l⟩ := (h w p).out _ (.start a) _ _ _ _ _ t e
  refine done.out n q.hasModrm only ok (fun x => l.seen ?_) ?_
  · revert x; cases w.v.conditions.any (readsModrm false) <;> simp [Spot.hasModrm]
  · have : flag q.hasModrm ≤ flag s'.head.modrm.isSome :=
      flag_le fun x => by rcases t.modrm with m | m <;> simp_all
    have := t.room
    omega

structure Every (P : Line → Prop) (ls : List Line) : Prop where
  all : ∀ l ∈ ls, P l

theorem Every.nil {P} : Every P [] := ⟨fun _ h => nomatch h⟩
theorem Every.cons {P l ls} (x : P l) (y : Every P ls) : Every P (l :: ls) :=
  ⟨List.forall_mem_cons.2 ⟨x, y.all⟩⟩
theorem Every.append {P a b} (x : Every P a) (y : Every P b) : Every P (a ++ b) :=
  ⟨List.forall_mem_append.2 ⟨x.all, y.all⟩⟩

def scaled (t : TupleType) : Bool :=
  (List.range 4).all (fun n => scales.contains (operandBytes (16 * 2 ^ n) t)) &&
    (broadcastBytes t).all scales.contains

theorem lines_scaled : lines.all (·.variants.all (scaled ·.tuple)) := by decide +kernel

theorem scaled_mem {t} (h : Head) (sc : scaled t) : dispScale h t ∈ scales := by
  simp only [scaled, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at sc
  have := sc.1 _ h.ll.isLt
  unfold dispScale
  cases e : broadcastBytes t <;> simp_all <;> split <;> simp_all

section
variable {d : Dialect} {h : Head} {m : Byte} {t : TupleType} {s s' : DecodeState}
  {bs bs' : List Byte}

theorem holds_at {c : When} {b} (x : At d h m t ⟨.start, 0⟩ s bs)
    (e : run c.holds s bs = some ((b, s'), bs')) :
    b = test d h m c ∧ At d h m t ⟨.start, 0⟩ s' bs' ∧
      (s.head.modrm = some m ∨ readsModrm false c → s'.head.modrm = some m) := by
  rw [run_holds] at e
  split at e <;> rename_i r
  · obtain ⟨⟨⟨a, s₂⟩, bs₂⟩, e₃, q⟩ := Option.map_eq_some_iff.1 e
    cases q
    obtain ⟨rfl, y⟩ := x.read nofun e₃
    have := y.modrm.resolve_right nofun
    exact ⟨by rw [y.1, y.2]; cases c <;> rfl, ⟨y.1, y.2, y.3, fun _ => y.4 nofun, .inl this, y.6⟩,
      fun _ => this⟩
  · cases e
    exact ⟨by rw [test_free (m := m) (by simpa using r), x.1, x.2]; cases c <;> rfl, x,
      (·.resolve_right (by cases c <;> simp_all [readsModrm]))⟩

theorem allHold_at {cs : List When} {b} (x : At d h m t ⟨.start, 0⟩ s bs)
    (e : run (allHold cs) s bs = some ((b, s'), bs')) :
    b = cs.all (test d h m) ∧ At d h m t ⟨.start, 0⟩ s' bs' ∧
      (b → s.head.modrm = some m ∨ cs.any (readsModrm false) → s'.head.modrm = some m) := by
  induction cs generalizing s bs with
  | nil => rw [allHold, run_pure] at e; cases e; exact ⟨rfl, x, by simp⟩
  | cons c cs ih =>
    obtain ⟨⟨⟨b, s₁⟩, bs₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
    obtain ⟨rfl, y, z⟩ := holds_at x e₁
    rw [List.all_cons, List.any_cons, Bool.or_eq_true, ← or_assoc]
    cases k : test d h m c <;> simp only [k] at e₂
    · rw [run_pure] at e₂; cases e₂; exact ⟨rfl, y, nofun⟩
    · exact let ⟨a, y, r⟩ := ih y e₂; ⟨a, y, fun b u => r b (u.imp_left z)⟩

theorem At.select {b : Bool} {u} (x : At d h m t ⟨.start, 0⟩ s bs) (e : b → s.head.modrm = some m) :
    At d h m u ⟨if b then .modrm else .start, 0⟩ { s with tuple := u } bs := by
  cases b
  · exact ⟨x.1, x.2, rfl, x.4, x.5, x.6⟩
  · exact ⟨x.1, x.2, rfl, fun _ => x.4 nofun, .inl (e rfl), x.6⟩

theorem firstFit_at {cands i} (x : At d h m t ⟨.start, 0⟩ s bs)
    (e : run (firstFit cands) s bs = some ((i, s'), bs')) :
    ∃ x, cands.find? (·.1.conditions.all (test d h m)) = some x ∧ ∃ s bs s' bs', At d h m x.1.tuple
      ⟨if x.1.conditions.any (readsModrm false) then .modrm else .start, 0⟩ s bs ∧
      run x.2 s bs = some ((i, s'), bs') := by
  induction cands generalizing s bs with
  | nil => simp [firstFit, run_invalid] at e
  | cons v rest ih =>
    obtain ⟨⟨⟨b, s₁⟩, bs₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
    obtain ⟨a, y, z⟩ := allHold_at x e₁
    rw [List.find?_cons, ← a]
    cases b
    · exact ih y e₂
    · simp only [run_bind, run_change, run_pure, Option.bind_some, Option.bind_eq_some_iff] at e₂
      obtain ⟨_, e₃, _, _, q⟩ := e₂
      cases q
      exact ⟨_, rfl, _, _, _, _, y.select fun r => z rfl (.inr r), e₃⟩

theorem bind_apply {α β} (m : DecodeM α) (k : α → DecodeM β) (s) :
    (m >>= k) s = (m s).bind fun x => k x.1 x.2 := rfl
theorem pure_apply {α} (a : α) (s) : (pure a : DecodeM α) s = .ret (a, s) := rfl

def startsWithModrm : List (Variant × DecodeM Instr) → Bool
  | (⟨_, c :: _, _⟩, _) :: _ => readsModrm false c
  | _ => false

/-- Whether a line of `0F 01` fits is known once ModRM is read. -/
theorem firstFit_next {cands s} (k : startsWithModrm cands) (e : s.head.modrm = none) :
    firstFit cands s = .next fun m =>
      firstFit cands { s with head.modrm := some m } := by
  unfold startsWithModrm at k
  split at k; rotate_left; · cases k
  rename_i x _ _ _ _
  cases x <;> cases k <;> simp only [firstFit, allHold, When.holds, isRegister, modrm, bind_apply,
    pure_apply, head, state, Parser.bind, e, parse, Parser.byte, changeHead, change]

theorem group7 : startsWithModrm (linesAt 0x0F01 .legacy) := by decide +kernel

theorem byLine_eq (s) : byLine s = firstFit (linesAt s.head.opcodeKey s.head.encoding) s :=
  congrArg (firstFit · s) (candidates_eq s.head)

abbrev withModrm (s : DecodeState) (m : Byte) : DecodeState :=
  { s with head.modrm := some m }

theorem byLine_group7 {s} (key : s.head.opcodeKey = 0x0F01) (e : s.head.modrm = none) :
    byLine s = .next (fun m => byLine (withModrm s m)) ∨
      byLine s = .invalid ∧ ∀ m, byLine (withModrm s m) = .invalid := by
  have other (m) : byLine (withModrm s m) =
      firstFit (linesAt s.head.opcodeKey s.head.encoding) (withModrm s m) := byLine_eq _
  simp only [byLine_eq s, other, key]
  cases s.head.encoding
  · exact .inl (firstFit_next group7 e)
  all_goals
    rw [List.isEmpty_iff.1 (show (linesAt 0x0F01 _).isEmpty by decide +kernel)]
    exact .inr ⟨rfl, fun _ => rfl⟩

/-- The choice is known at once, or after the ModRM byte of `0F 01`. -/
theorem amdChoice_cases (s) : (∃ c, amdChoice s = .ret (c, s)) ∨
    s.head.opcodeKey = 0x0F01 ∧ s.head.evexB = false ∧ s.head.modrm = none ∧
      ∃ g : Byte → Choice, amdChoice s = .next fun m => .ret (g m, withModrm s m) := by
  simp only [amdChoice, bind_apply, pure_apply, head, state, Parser.bind]
  cases s.head.evexB; rotate_left; · exact .inl ⟨_, rfl⟩
  cases k : s.head.opcodeKey == 0x0F01; · exact .inl ⟨_, rfl⟩
  cases e : s.head.modrm <;> simp only [modrm, bind_apply, pure_apply, head, state, Parser.bind, e,
    if_true, if_false, Bool.false_eq_true]
  · exact .inr ⟨eq_of_beq k, trivial, trivial, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem of_choice {x} (e : run (amdChoice >>= (orLenient · byLine onSomeAmd)) s bs = some x) :
    run byLine s bs = some x := by
  rw [run, bind_apply] at e
  obtain ⟨_, a⟩ | ⟨key, -, m, _, a⟩ := amdChoice_cases s <;> rw [a] at e
  · exact Parser.feed_of_orLenient e
  cases bs; · cases e
  replace e : (byLine (withModrm s _)).feed _ = _ := Parser.feed_of_orLenient e
  obtain b | ⟨-, b⟩ := byLine_group7 key m
  · rwa [run, b]
  · rw [b] at e; cases ‹List Byte› <;> cases e

theorem byLine_of {i} (e : (afterHead d h).feed bs = some (i, bs')) :
    (d.is64Bit = false → h.v4 = 0) ∧ ∃ s' bs', run (firstFit (linesAt h.opcodeKey h.encoding))
      ⟨d, h, .unscaled, none, h.setFields⟩ bs = some ((i, s'), bs') := by
  unfold afterHead at e
  split at e; · cases bs <;> cases e
  simp only [Parser.feed_bind, Parser.feed_unlessOmitted, Parser.feed_ret,
    Option.bind_eq_some_iff] at e
  obtain ⟨⟨⟨i, s'⟩, _⟩, e, ⟨⟩⟩ := e
  obtain ⟨⟨⟨j, s₁⟩, r₁⟩, e₁, e₂⟩ := Option.bind_eq_some_iff.1 ((run_bind ..).symm.trans e)
  obtain rfl : j = i := by
    simp only [run_bind, run_pure, Option.bind_eq_some_iff] at e₂
    obtain ⟨_, _, _, _, e₂⟩ := e₂; exact congrArg (·.1.1) (Option.some.inj e₂)
  replace e₁ : run _ _ _ = _ := Parser.feed_of_orLenient e₁
  rw [run_bind] at e₁
  generalize q : run (amdChoice >>= _) = rest at e₁
  cases hi : d.is64Bit || h.v4 == 0 <;>
    simp [checkHighRegister, amdMayIgnore, run_bind, run_long, run_head, hi, run_pure,
      run_mayReject, -Bool.or_eq_true] at e₁
  subst q
  rw [← candidates_eq]
  exact ⟨fun e => by simpa [e] using hi, _, _, (of_choice e₁ :)⟩

end

theorem mem_linesAt {key e x} (m : x ∈ linesAt key e) : ∃ l ∈ lines, x.1 ∈ l.variants ∧
    x.1.encoding = e ∧ x.2 = l.read ∧ l.first ≤ key ∧ key < l.first + l.count := by
  simp only [linesAt, rowsAt_eq, List.mem_flatMap, List.mem_filter, List.mem_map] at m
  obtain ⟨l, ⟨hl, b⟩, _, ⟨hv, en⟩, rfl⟩ := m
  exact ⟨l, hl, hv, eq_of_beq en, rfl, by simpa [spans, Nat.blt_eq] using b⟩

theorem complete_of {forms d bs i} (h : Every (Covers forms) lines)
    (e : decodeBytes d bs = some i) : ∃ f ∈ forms i, (f.bytes 0 d).isSome := by
  replace e := (Parser.run_upTo ..).1 e
  obtain ⟨e, len⟩ := e
  simp only [Parser.run_iff, Parser.feed_bind, Parser.feed_unlessOmitted,
    Option.bind_eq_some_iff] at e
  obtain ⟨⟨hd, rest⟩, hp, e⟩ := e
  obtain ⟨ps, room⟩ := parsed hp
  obtain ⟨high, _, _, e⟩ := byLine_of e
  obtain ⟨x, first, _, _, _, _, t, e⟩ := firstFit_at (m := hd.modrm.getD (rest.head?.getD 0#8))
    ⟨rfl, rfl, rfl, fun _ => rfl, by cases hd.modrm <;> cases rest <;> simp [Spot.hasModrm],
      Nat.le_trans room len⟩ e
  obtain ⟨l, hl, hv, en, read, key⟩ := mem_linesAt (List.mem_of_find?_eq_some first)
  have sc := List.all_eq_true.1 (List.all_eq_true.1 lines_scaled l hl) _ hv
  have holds := List.find?_some first
  exact (h.all l hl).out ⟨d, hd, x.1, _, ps, high, en, List.all_eq_true.1 holds,
    scaled_mem hd sc, _, first⟩ ⟨hv, key⟩ _ _ _ _ _ t (read ▸ e)

end X86.Encode
