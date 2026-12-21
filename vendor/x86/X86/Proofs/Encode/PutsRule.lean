-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Reads

/-! Rules for readers that choose between branches. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type}

def seqs (Ts : List Slots) : Slots := Ts.foldr seq []

def chain : List Slots → Bool
  | [] => true
  | T :: Ts => apart T (seqs Ts) && chain Ts

def fit (e : Option Encoding) (Ts : List Slots) (U : Slots) : Bool :=
  chain Ts && widens e (seqs Ts) U
def fitReg (Ts : List Slots) (U : Slots) : Bool :=
  (seqs Ts).contains .operand && !(seqs Ts).contains .memory && fit none Ts U
def fitMem (Ts : List Slots) (U : Slots) : Bool := (seqs Ts).contains .notReg && fit none Ts U

/-- Readers in a row, if their fields differ. -/
structure Steps (Ts : List Slots) (m : DecodeM α) (a : α) (o : Operands) : Prop where
  out : chain Ts → Puts (seqs Ts) m a o

structure Twins (Ts : List Slots) (m : DecodeM α) (o : Operands) : Prop where
  out : chain Ts → Twin (seqs Ts) m o

variable {T U : Slots} {Ts : List Slots} {m x y z : DecodeM α} {a : α} {o o' : Operands}

theorem Reads.isRegister {f} {c : Ctx f} {p} (e : f.rm.bare = false) :
    Reads c isRegister p (!f.rm.isMemory) p.sawModrm := by
  refine (map (modrm e)).to ?_
  cases h : f.rm.isMemory
  · simp [c.notMem h]
  · simp [c.notReg h]

theorem Reads.isMmx {f} {c : Ctx f} {p} : Reads c Field.isMmx p (isMmx c.h) p :=
  head.bind (head.bind pure)

/-- The operands set only these head fields and hold no constant. -/
def setsOnly (o : Operands) (gs : List PrefixField) : Bool :=
  o.imm.isEmpty && [.lock, .vvvv, .v4, .aaa, .z, .evexB, .nd].all fun g =>
    gs.contains g || !setBy o g

theorem Finds.of {P} (gs) (k : setsOnly o gs)
    (h : ∀ {f} (c : Ctx f) p, Carries c T o → ∃ a ph, P a ∧
    Reads c m p a ⟨ph, gs ++ p.used, p.imm⟩ ∧
      (p.phase == .address || T.contains .operand → ph = .address)) : Finds T m P o := by
  intro f c p rest car _ i
  obtain ⟨a, ph, pa, r, e⟩ := h c p car
  simp only [setsOnly, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at k
  refine ⟨a, _, pa, r, by simpa [k.1] using i, fun g u => ?_, e⟩
  have := k.2 g
  cases g <;> simp [Pos.uses, setBy] at u this e ⊢ <;> grind

def afterModrm (ph : Phase) : Phase := if ph = .address then .address else .modrm

theorem Puts.of (ph : Phase → Phase) (gs) (l : Only T o)
    (k : setsOnly o gs && ph .address == .address &&
      (!T.contains .operand || ph .start == .address && ph .modrm == .address))
    (h : ∀ {f} (c : Ctx f) p, Carries c T o → Reads c m p a ⟨ph p.phase, gs ++ p.used, p.imm⟩) :
    Puts T m a o :=
  ⟨l, .of gs (by simp_all) fun c p car => ⟨a, _, rfl, h c p car, by cases p.phase <;> grind⟩⟩

theorem Finds.test {k : Bool → DecodeM α} {P} (l : Only T o) (e : T.contains .modrm)
    (h : ∀ b, marked T o → (T.contains .operand → b = !o.rm.any (·.isMemory)) → Finds T (k b) P o) :
    Finds T (isRegister >>= k) P o := by
  intro f c ⟨ph, u, i⟩ rest car ready im
  have n := granted l car.needs
  obtain ⟨a, q, pa, ra, s⟩ := h (!f.rm.isMemory) n (fun e => by
      have := keep_same.1 (congrArg (·.rm) car.same) (formed_at l.formed e)
      cases r : o.rm <;> simp_all [marked, Form.rm]) f c (Pos.sawModrm ⟨ph, u, i⟩) rest car
    (by cases ph <;> exact ready) im
  exact ⟨a, q, pa, (Reads.isRegister (car.modrm e)).bind ra, by cases ph <;> exact ⟨s.1, s.2, s.3⟩⟩

theorem Finds.ifReg {P} (h : Finds T x P o) (l : Only T o)
    (k : T.contains .operand && !T.contains .memory) :
    Finds T (do if ← isRegister then x else y) P o :=
  have e := (Bool.and_eq_true_iff.1 k).1
  .test l (formed_at l.formed e) fun b n r => by
    obtain rfl : b = true := by simp_all [marked]
    exact h

theorem Finds.ifMem {P} (h : Finds T y P o) (l : Only T o) (k : T.contains .notReg) :
    Finds T (do if ← isRegister then x else y) P o :=
  have e : T.contains .operand := formed_at l.formed (formed_at (r := .memory) l.formed k)
  .test l (formed_at l.formed e) fun b n r => by
    obtain rfl : b = false := by simp_all [marked]
    exact h

def encoded (x y z : α) : Encoding → α
  | .legacy => x
  | .vex => y
  | .evex => z

theorem Finds.encoded {P e} (h : Finds T (encoded x y z e) P o) :
    Finds T (Field.byEncoding x y z) P ((encoding e).merge o) :=
  h.need fun _ _ _ _ _ g r => Reads.head.bind (by cases eq_of_beq g; exact r)

theorem legacy_need {e} (h : some e = some .legacy) :
    ((encoding e).merge o).needs.any Need.legacy := by cases h; rfl

theorem fit_left {e} (k : fit e Ts U) : chain Ts := (Bool.and_eq_true_iff.1 k).1
theorem fit_right {e} (k : fit e Ts U) : widens e (seqs Ts) U := (Bool.and_eq_true_iff.1 k).2
theorem seq_nil : seqs [T] = T := by simp [seqs, seq]

theorem Steps.done : Steps [] (pure a) a blank := ⟨fun _ => .pure rfl⟩

theorem Steps.doneIf {b ok} (e : ok = true → a = b) :
    Steps [] (pure a) b ((require ok).merge blank) := by
  cases ok
  · exact ⟨fun _ => .impossible rfl⟩
  · exact ⟨fun _ => .pure (e rfl)⟩

theorem Puts.next {k : α → DecodeM β} {b} (h : Puts T m a o) (r : Steps Ts (k a) b o') :
    Steps (T :: Ts) (m >>= k) b (o.merge o') :=
  ⟨fun k => let ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; h.bind (r.out k') k⟩

theorem Puts.over {k : α → DecodeM β} {b} (h : Puts T m a blank) (r : Steps Ts (k a) b o) :
    Steps (T :: Ts) (m >>= k) b o := blank_merge (a := o) ▸ h.next r

theorem Puts.one (h : Puts T m a o) : Steps [T] m a o := ⟨fun _ => seq_nil ▸ h⟩

namespace Steps

theorem to (h : Steps Ts m a o) (k : fit none Ts U) : Puts U m a o :=
  let h := h.out (fit_left k); ⟨h.only.widen (fit_right k) nofun, h.finds.widen (fit_right k)⟩

theorem encoded {e} (h : Steps Ts (encoded x y z e) a o) (k : fit (some e) Ts U) :
    Puts U (Field.byEncoding x y z) a ((encoding e).merge o) :=
  let h := h.out (fit_left k)
  ⟨(h.only.need rfl).widen (fit_right k) legacy_need, h.finds.encoded.widen (fit_right k)⟩

theorem legacy (h : Steps Ts x a o) (k : fit (some .legacy) Ts U) :
    Puts U (Field.byEncoding x y z) a ((encoding .legacy).merge o) := encoded h k
theorem vex (h : Steps Ts y a o) (k : fit (some .vex) Ts U) :
    Puts U (Field.byEncoding x y z) a ((encoding .vex).merge o) := encoded h k
theorem evex (h : Steps Ts z a o) (k : fit (some .evex) Ts U) :
    Puts U (Field.byEncoding x y z) a ((encoding .evex).merge o) := encoded h k

theorem ifReg (h : Steps Ts x a o) (k : fitReg Ts U) :
    Puts U (do if ← isRegister then x else y) a o :=
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifReg h.only e⟩⟩ k
theorem ifMem (h : Steps Ts y a o) (k : fitMem Ts U) :
    Puts U (do if ← isRegister then x else y) a o :=
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifMem h.only e⟩⟩ k

theorem mmx (h : Steps Ts x a o) (k : fit (some .legacy) Ts U) :
    Puts U (do if ← Field.isMmx then x else y) a ((needing .mmx).merge o) :=
  let h := h.out (fit_left k)
  ⟨(h.only.need rfl).widen (fit_right k) fun _ => rfl, .widen (h.finds.need fun _ _ _ _ _ g r =>
    Reads.isMmx.bind (.yes g r)) (fit_right k)⟩

end Steps

theorem Puts.notMmx (h : Puts T y a o) :
    Puts (.split :: T) (do if ← Field.isMmx then x else y) a ((needing .notMmx).merge o) :=
  (of id [] (T := [.split]) (a := false) (o := needing .notMmx) ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    Reads.isMmx.to (Bool.not_eq_true' _ ▸ k.needs _ (.head _))).bind h rfl

theorem Steps.peek {k : Bool → DecodeM α} (h : ∀ b, Steps Ts (k b) a o) :
    Steps ([.modrm] :: Ts) (isRegister >>= k) a o := by
  refine ⟨fun ok => ?_⟩
  have x := fun b => blank_merge (a := o) ▸
    ((Puts.widen (U := [.modrm]) (.pure (Eq.refl b)) rfl).next (k := k) (h b)).out ok
  exact ⟨(x true).only, .test (x true).only rfl fun b _ _ => (x b).finds⟩

theorem Twins.done : Twins [] (pure a) blank := ⟨fun _ => .pure⟩

theorem Twin.next {k : α → DecodeM β} (h : Twin T m o) (a : α) (r : ∀ a, Twins Ts (k a) o') :
    Twins (T :: Ts) (m >>= k) (o.merge o') :=
  ⟨fun k => let ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; h.bind (fun a => (r a).out k') a k⟩

/-- A reader that uses neither rounding control nor byte 66. -/
theorem Puts.still {k : α → DecodeM β} (h : Puts T m a o)
    (e : !T.contains .rounding && !T.contains .size && !T.contains .length)
    (r : ∀ a, Twins Ts (k a) o') :
    Twins (T :: Ts) (m >>= k) (o.merge o') := (Twin.same h e).next a r

theorem Twin.one (h : Twin T m o) : Twins [T] m o := ⟨fun _ => seq_nil ▸ h⟩

namespace Twins

theorem to (h : Twins Ts m o) (k : fit none Ts U) : Twin U m o :=
  let h := h.out (fit_left k); ⟨h.only.widen (fit_right k) nofun, h.finds.widen (fit_right k)⟩

theorem encoded {e} (h : Twins Ts (encoded x y z e) o) (k : fit (some e) Ts U) :
    Twin U (Field.byEncoding x y z) ((encoding e).merge o) :=
  let h := h.out (fit_left k)
  ⟨(h.only.need rfl).widen (fit_right k) legacy_need, h.finds.encoded.widen (fit_right k)⟩

theorem legacy (h : Twins Ts x o) (k : fit (some .legacy) Ts U) :
    Twin U (Field.byEncoding x y z) ((encoding .legacy).merge o) := encoded h k
theorem vex (h : Twins Ts y o) (k : fit (some .vex) Ts U) :
    Twin U (Field.byEncoding x y z) ((encoding .vex).merge o) := encoded h k
theorem evex (h : Twins Ts z o) (k : fit (some .evex) Ts U) :
    Twin U (Field.byEncoding x y z) ((encoding .evex).merge o) := encoded h k

theorem ifReg (h : Twins Ts x o) (k : fitReg Ts U) :
    Twin U (do if ← isRegister then x else y) o :=
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifReg h.only e⟩⟩ k
theorem ifMem (h : Twins Ts y o) (k : fitMem Ts U) :
    Twin U (do if ← isRegister then x else y) o :=
  let ⟨e, k⟩ := Bool.and_eq_true_iff.1 k
  to ⟨fun ok => let h := h.out ok; ⟨h.only, h.finds.ifMem h.only e⟩⟩ k

end Twins
end X86.Encode
