-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field

/-! What a reader and its writer touch. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

inductive Slot
  | size | addr | seg | rep | low | reg | vvvv | rm | length | rounding | mask | w | lock | noTrack
  | zeroing | broadcast | nd | recorded
  /-- Constants are read; one is read before the reader has read an operand. -/
  | imm | immFirst
  /-- ModRM is read; so is the whole operand that it names. -/
  | modrm | operand
  /-- The operand may be in memory; is in memory; may have a vector index; may differ in kind from
  the one that was read. -/
  | memory | notReg | vsib | loose
  /-- The low bits of the opcode: one bit, a bit that is clear or set, three bits or four. -/
  | low2 | even | odd | low8 | low16
  /-- A rounding mode may be written; the length bits must be clear; EVEX is excluded; prefixes
  tell MMX apart; the line is for registers; it is for 64-bit mode and does not set W; a condition
  must fail. -/
  | static | noLength | vexOnly | split | isReg | long | fails
  deriving DecidableEq

abbrev Slots := List Slot

def fieldSlots : Slots :=
  [.size, .addr, .seg, .rep, .low, .reg, .vvvv, .rm, .length, .rounding, .mask, .w, .lock, .noTrack,
   .zeroing, .broadcast, .nd, .recorded]

abbrev sizeSlots : Slots := [.size, .w]
abbrev regSlots : Slots := [.reg, .modrm]
abbrev inRmSlots : Slots := [.rm, .operand, .modrm]
abbrev rmSlots : Slots := [.rm, .operand, .modrm, .memory, .seg, .addr]
abbrev memSlots : Slots := .notReg :: rmSlots
abbrev maskSlots : Slots := [.mask, .zeroing]
abbrev immSlots : Slots := [.imm, .immFirst]

def keep {α : Type} (T : Slots) (s : Slot) (x empty : α) : α := if T.contains s then x else empty

/-- The fields in `T`. -/
def fields (T : Slots) (o : Operands) : Operands :=
  { size := keep T .size o.size none, addressSize := keep T .addr o.addressSize none,
    seg := keep T .seg o.seg none, rep := keep T .rep o.rep none, low := keep T .low o.low 0,
    reg := keep T .reg o.reg none, vvvv := keep T .vvvv o.vvvv none, rm := keep T .rm o.rm none,
    length := keep T .length o.length none, rounding := keep T .rounding o.rounding none,
    mask := keep T .mask o.mask none, w := keep T .w o.w false, lock := keep T .lock o.lock false,
    noTrack := keep T .noTrack o.noTrack false, zeroing := keep T .zeroing o.zeroing false,
    broadcast := keep T .broadcast o.broadcast false, nd := keep T .nd o.nd false,
    recorded := keep T .recorded o.recorded none, imm := [], needs := [] }

def lows (T : Slots) : List Nat :=
  if T.contains .low16 then List.range 16 else if T.contains .low8 then List.range 8
  else if T.contains .low2 then [0, 1] else if T.contains .odd then [1] else [0]

def align (T : Slots) : Nat :=
  if T.contains .low16 then 16 else if T.contains .low8 then 8 else if T.contains .low then 2 else 1

def implies (T : Slots) (s : Slot) (rest : Slots) : Bool := !T.contains s || rest.all T.contains

def wellFormed (T : Slots) : Bool :=
  implies T .size [.w] && implies T .memory [.operand, .seg, .addr] &&
    implies T .operand [.rm, .modrm] && implies T .broadcast [.memory] &&
    implies T .notReg [.memory] && implies T .vsib [.memory] && implies T .loose [.operand] &&
    implies T .static [.rounding] && implies T .immFirst [.imm] &&
    [.low2, .even, .odd, .low8, .low16].all (implies T · [.low])

def RmField.bare (x : RmField) : Bool := !x.isRegister && !x.isMemory

def Need.legacy : Need → Bool
  | .encoding .legacy | .mmx => true
  | _ => false

def Need.never : Need → Bool
  | .impossible => true
  | _ => false

def stable : When → Bool
  | .mandatory _ | .noRep | .lengthIn _ | .hasUnless512 _ | .intel => false
  | _ => true

/-- The need does not depend on byte 66 or rounding control, unless marked, nor ask for Intel. -/
def Need.steady (T : Slots) : Need → Bool
  | .holds c => stable c
  | .fails c => stable c && T.contains .fails
  | .either c e => stable c && stable e
  | .notMmx => T.contains .split
  | _ => true

def isStatic : Rounding → Bool
  | .static _ => true
  | _ => false

/-- What the marks say of operands that can be written. -/
def marked (T : Slots) (o : Operands) : Bool :=
  (lows T).contains o.low && T.contains .operand == o.rm.any (!·.bare) &&
    (T.contains .memory || !o.rm.any (·.isMemory)) &&
    (!T.contains .notReg || o.rm.any (·.isMemory)) &&
    (T.contains .vsib || o.rm.all (·.vectorIndex.isNone)) &&
    (T.contains .static || !o.rounding.any isStatic) &&
    (!T.contains .length || o.length.isSome || o.needs.any Need.legacy) &&
    o.needs.all (Need.steady T) && !(o.size.isSome && o.w)

structure Only (T : Slots) (o : Operands) : Prop where
  formed : wellFormed T
  within : { fields T o with imm := keep T .imm o.imm [], needs := o.needs } = o
  marked : o.needs.any Need.never || marked T o

/-- One reader after another. -/
def seq (T U : Slots) : Slots :=
  T ++ if T.contains .operand then U.filter (· != .immFirst) else U

def apart (T U : Slots) : Bool := fieldSlots.all fun s => !(T.contains s && U.contains s)

def follows (T U : Slots) : Bool := apart T U && !(T.contains .immFirst && U.contains .modrm)

/-- What holds for `T` holds for `U`, in a branch with encoding `e`. -/
def widens (e : Option Encoding) (T U : Slots) : Bool :=
  wellFormed U &&
    T.all (fun s => U.contains s || s == .notReg || s == .vexOnly && e == some .vex) &&
    [.operand, .notReg, .low, .low2, .odd, .low8, .low16].all
      (fun s => T.contains s || !U.contains s) &&
    (T.contains .length || !U.contains .length || e == some .legacy) &&
    (T.contains .broadcast || !U.contains .broadcast || !T.contains .memory || e.any (· != .evex))

variable {T U : Slots} {a b : Operands}

theorem Only.blank : Only [] blank := ⟨rfl, rfl, rfl⟩

theorem in_seq {s} (n : s ≠ .immFirst) : (seq T U).contains s = (T.contains s || U.contains s) := by
  unfold seq; split <;> simp [n]

theorem seq_left {s} (n : s ≠ .immFirst) (e : T.contains s) : (seq T U).contains s := by
  rw [in_seq n, e]; rfl
theorem seq_right {s} (n : s ≠ .immFirst) (e : U.contains s) : (seq T U).contains s := by
  rw [in_seq n, e, Bool.or_true]

theorem merge_blank : a.merge blank = a := by simp [Operands.merge, blank]
theorem blank_merge : blank.merge a = a := by simp [Operands.merge, blank]
theorem merge_assoc {c} : (a.merge b).merge c = a.merge (b.merge c) := by
  simp [Operands.merge, Option.or_assoc, Bool.or_assoc, Nat.add_assoc]

theorem merge_join : (xs : List Operands) → xs.foldr Operands.merge a = (join xs).merge a
  | [] => blank_merge.symm
  | x :: xs => (congrArg x.merge (merge_join xs)).trans merge_assoc.symm

theorem first_seq : (seq T U).contains .immFirst =
    (T.contains .immFirst || !T.contains .operand && U.contains .immFirst) := by
  unfold seq; split <;> simp_all

theorem steady_more {n : Need} (k : T.contains .split → U.contains .split)
    (l : T.contains .fails → U.contains .fails) (e : n.steady T) : n.steady U := by
  cases n <;> simp only [Need.steady] at * <;> grind

theorem keep_self {α s} {x e : α} : keep T s x e = x ↔ (T.contains s = false → x = e) := by
  unfold keep; cases T.contains s <;> simp [eq_comm]

theorem implies_seq {s r} (x : implies T s r) (y : implies U s r) (n : .immFirst ∉ r) :
    implies (seq T U) s r := by
  simp only [implies, seq] at *
  split <;> simp at * <;> grind

theorem formed_seq (x : wellFormed T) (y : wellFormed U) : wellFormed (seq T U) := by
  simp only [wellFormed, Bool.and_eq_true, List.all_cons, List.all_nil] at *
  and_intros <;> first | trivial |
    exact implies_seq (by simp only [x]) (by simp only [y]) (by decide)

theorem formed_at {s r} (k : wellFormed T) (h : T.contains s)
    (m : (s, r) ∈ [(Slot.size, Slot.w), (.memory, .operand), (.memory, .seg), (.operand, .rm),
      (.operand, .modrm), (.notReg, .memory)] := by decide) : T.contains r := by
  simp only [wellFormed, implies, Bool.and_eq_true, List.mem_cons, Prod.mk.injEq] at k m
  rcases m with m | m | m | m | m | m | m <;> simp_all

theorem no_low (k : wellFormed T) (h : T.contains .low = false) : T.contains .low2 = false ∧
    T.contains .odd = false ∧ T.contains .low8 = false ∧ T.contains .low16 = false := by
  simp only [wellFormed, implies, List.all_cons, h] at k; simp_all

theorem apart_at (k : apart T U) (s) (m : s ∈ fieldSlots := by decide) :
    T.contains s = false ∨ U.contains s = false := by
  simpa using List.all_eq_true.1 k s m

theorem Only.clear {s β} (l : Only T a) (get : Operands → β) (empty : β)
    (e : get { fields T a with imm := keep T .imm a.imm [], needs := a.needs } =
      keep T s (get a) empty)
    (k : T.contains s = false) : get a = empty := by rw [← l.within, e, keep, k]; rfl

theorem Only.lows_both (x : Only T a) (y : Only U b) (k : apart T U) (i : (lows T).contains a.low)
    (j : (lows U).contains b.low) : (lows (seq T U)).contains (a.low + b.low) := by
  rcases apart_at k .low with h | h
  · simpa (disch := decide) only [lows, in_seq, no_low x.formed h, x.clear (·.low) 0 rfl h,
      Bool.false_or, Nat.zero_add] using j
  · simpa (disch := decide) only [lows, in_seq, no_low y.formed h, y.clear (·.low) 0 rfl h,
      Bool.or_false, Nat.add_zero] using i

theorem Only.one_rm (x : Only T a) (y : Only U b) (k : apart T U) : a.rm = none ∨ b.rm = none :=
  (apart_at k .rm).imp (x.clear (·.rm) none rfl) (y.clear (·.rm) none rfl)

theorem Only.unsized (x : Only T a) (h : T.contains .w = false) : a.size = none ∧ a.w = false :=
  ⟨x.clear (·.size) none rfl (Bool.eq_false_iff.2 fun e =>
    nomatch h.symm.trans (formed_at x.formed e)),
    x.clear (·.w) false rfl h⟩

theorem Only.marked_both (x : Only T a) (y : Only U b) (k : apart T U) (i : Encode.marked T a)
    (j : Encode.marked U b) : Encode.marked (seq T U) (a.merge b) := by
  simp (disch := decide) only [Encode.marked, in_seq, Operands.merge, List.any_append,
    List.all_append, Bool.and_eq_true, List.all_eq_true] at *
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩, i8⟩, i9⟩ := i
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨j1, j2⟩, j3⟩, j4⟩, j5⟩, j6⟩, j7⟩, j8⟩, j9⟩ := j
  have r := x.one_rm y k
  have q := (apart_at k .rounding).imp (x.clear (·.rounding) none rfl)
    (y.clear (·.rounding) none rfl)
  have w := (apart_at k .w).imp x.unsized y.unsized
  refine ⟨⟨⟨⟨⟨⟨⟨⟨x.lows_both y k i1 j1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    fun n m => steady_more (seq_left nofun) (seq_left nofun) (i8 n m),
    fun n m => steady_more (seq_right nofun) (seq_right nofun) (j8 n m)⟩, ?_⟩ <;>
    clear i1 j1 i8 j8 <;> generalize T.contains = t, U.contains = u at * <;> grind

theorem Only.both (x : Only T a) (y : Only U b) (k : apart T U) : Only (seq T U) (a.merge b) := by
  refine ⟨formed_seq x.1 y.1, ?_, ?_⟩
  · have x := x.2
    have y := y.2
    cases a; cases b
    simp (disch := decide) only [fields, Operands.mk.injEq, keep_self, Operands.merge, in_seq,
      Bool.or_eq_false_iff] at *
    simp +contextual only [x, y, Option.or_none, List.append_nil, and_self, implies_true]
  · have := x.marked_both y k
    have := x.3
    have := y.3
    simp only [Operands.merge, List.any_append] at *
    grind

theorem Only.merge (x : Only T a) (y : Only U b) (k : follows T U) : Only (seq T U) (a.merge b) :=
  x.both y (Bool.and_eq_true_iff.1 k).1

theorem widens_more {e s} (k : widens e T U) (n : s ≠ .notReg) (v : s ≠ .vexOnly)
    (h : T.contains s) : U.contains s := by
  simp only [widens, Bool.and_eq_true, List.all_eq_true] at k
  simpa [n, v] using k.1.1.1.2 s (by simpa using h)

theorem widens_low {e} (k : widens e T U) : lows U = lows T ∧ align U = align T := by
  have m := fun s => @widens_more T U e s k
  simp only [widens, Bool.and_eq_true, List.all_cons] at k
  have : ∀ s, s ≠ .notReg → s ≠ .vexOnly → (T.contains s || !U.contains s) →
      U.contains s = T.contains s := fun s a b => by have := m s a b; grind
  simp (disch := simp only [k, ne_eq, reduceCtorEq, not_false_eq_true]) only [lows, align, this,
    and_self]

theorem Only.widen {e} (x : Only T a) (k : widens e T U)
    (l : e = some .legacy → a.needs.any Need.legacy) : Only U a := by
  have m := fun s => @widens_more T U e s k
  refine ⟨by simp_all [widens], ?_, ?_⟩
  · have x := x.2
    have : ∀ s, s ≠ .notReg → s ≠ .vexOnly → U.contains s = false → T.contains s = false :=
      fun s a b => by have := m s a b; grind
    cases a
    simp only [fields, Operands.mk.injEq, keep_self] at *
    simp +contextual [x, this, -List.contains_eq_mem]
  · refine Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 x.3).imp id fun i => ?_)
    simp only [Encode.marked, (widens_low k).1, widens, Bool.and_eq_true, List.all_eq_true,
      List.forall_mem_cons] at i k ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩, i8⟩, i9⟩ := i
    obtain ⟨⟨⟨-, k1, k2, -⟩, k3⟩, -⟩ := k
    refine ⟨⟨⟨⟨⟨⟨⟨⟨i1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      fun n h => steady_more (m _ nofun nofun) (m _ nofun nofun) (i8 n h)⟩, i9⟩ <;>
      clear i1 i8 <;> generalize T.contains = t, U.contains = u at * <;> grind

theorem keep_same {α s} {x y e : α} : keep T s x e = keep T s y e ↔ (T.contains s → x = y) := by
  unfold keep; cases T.contains s <;> simp

theorem fields_less (k : ∀ s ∈ fieldSlots, T.contains s → U.contains s)
    (e : fields U a = fields U b) :
    fields T a = fields T b := by
  simp only [fields, Operands.mk.injEq, keep_same, fieldSlots, List.forall_mem_cons] at *
  simp +contextual only [e, k, implies_true, and_self]

theorem fields_merge (y : Only U b) (k : ∀ s ∈ fieldSlots, T.contains s → U.contains s = false) :
    fields T (a.merge b) = fields T a ∧ fields T (b.merge a) = fields T a := by
  have y := y.2
  cases b
  simp only [fields, Operands.mk.injEq, keep_same, keep_self, fieldSlots, List.forall_mem_cons,
    Operands.merge] at *
  simp +contextual [y, k, -List.contains_eq_mem]

theorem align_seq (x : wellFormed T) (y : wellFormed U) (k : apart T U) :
    align T = 1 ∧ align (seq T U) = align U ∨ align U = 1 ∧ align (seq T U) = align T :=
  (apart_at k .low).imp
    (fun h => by simp (disch := decide) [align, in_seq, no_low x h, h, -List.contains_eq_mem])
    fun h => by simp (disch := decide) [align, in_seq, no_low y h, h, -List.contains_eq_mem]

theorem Only.impossible (k : wellFormed T) : Only T impossible :=
  ⟨k, by simp [fields, keep, Encode.impossible, needing, Encode.blank], rfl⟩

end X86.Encode
