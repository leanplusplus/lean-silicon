-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsField

/-! What the irregular ends of lines yield. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α β : Type} {sz : Size} {w : Seen} {T U : Slots}
variable {m : DecodeM Instr} {R : Instr → Operands → Prop}

/-- ModRM may be read after a constant that follows the operand. -/
theorem Gets.after {V} {x : DecodeM α} {y : DecodeM β} {k : α → β → DecodeM Instr} {f g}
    (a : Undoes w T x f) (b : Undoes w U y g)
    (c : ∀ u v, Gets w V (k u v) fun i o => R i ((f u).merge ((g v).merge o)))
    (ok : follows T U) (ok' : follows (seq T U) V) :
    Gets w (seq (seq T U) V) (x >>= fun u => y >>= k u) R :=
  ⟨fun p l => .bind ((a.gets.out p l.left.left).mono fun u q ⟨_, _, rfl, a1, a2, a3, a4⟩ =>
    .bind ((b.gets.out q (l.left.right a4 a1.formed ok)).mono fun v r ⟨_, _, rfl, b1, b2, b3, b4⟩ =>
      have g := Gives.merge ⟨a1, a2⟩ ⟨b1, b2⟩ ok
      ((c u v).out r (l.right (a4.trans b4) g.1.formed ok')).mono fun _ _ ⟨_, _, e, c1, c2, _, z⟩ =>
        have g := g.merge ⟨c1, c2⟩ ok'
        ⟨_, _, merge_assoc ▸ e, g.1, g.2, by omega, (a4.trans b4).trans z⟩))⟩

namespace Gets.Row

theorem checkHead {b : Head → Bool} (h : Gets w T m R) :
    Gets w T (do DecodeM.require (b (← DecodeM.head)); m) R := .head fun _ => .require fun _ => h
theorem tilezero (k : ∀ t, R (.amx (.tilezero t)) (join [anyRegister, Encode.tileReg t])) :
    Gets w (.reg :: .loose :: inRmSlots) (do
      DecodeM.require ((← DecodeM.modrm).field 0 3 == 0)
      return .amx (.tilezero (← Decode.tileReg))) R :=
  .widen (.bind (.modrm fun _ => .require fun _ => .step .tileReg (fun _ => .pure (k _)) rfl) rfl)
    rfl
theorem bfloat16 (h : Gets w T m fun i o => R i ((needing .noRounding).merge o)) :
    Gets w (.modrm :: T) (do DecodeM.require (!(← DecodeM.hasEmbeddedRounding)); m) R :=
  .noRounding fun g => .add (T := []) g h rfl
theorem amdMayIgnore {d f} : Gets w T (do DecodeM.amdMayIgnore d f; m) R :=
  ⟨fun _ _ => .bind .amdMayIgnore⟩
theorem hreset (k : R (.privileged .hreset) (join [inReg (.plain 0), anyRegister, imm8 0#8])) :
    Gets w (.reg :: .imm :: .loose :: inRmSlots) (do
      DecodeM.mayRejectUnless .hresetOperand ((← DecodeM.modrm) == 0xC0#8)
      DecodeM.skipOperand
      let _ ← Field.imm8
      return .privileged .hreset) R :=
  .checkModrm (b := (· == 0xC0#8)) (.widen (.add (.reg (.small (Nat.succ_pos 7))) (.bind
    (.skipOperand_register (.bind (.anyByte _ fun _ => .pure k) rfl)) rfl) rfl) rfl) rfl
theorem xbegin (a : ∀ v, R (.tsx (.xbegin v)) (join [opSize .b16, signedFor .b16 v]))
    (b : ∀ v, R (.tsx (.xbegin v)) (join [opSize .b32, signedFor .b32 v])) :
    Gets w (sizeSlots ++ immSlots)
      (do return .tsx (.xbegin (← Field.signedFor (← DecodeM.opSize).size))) R :=
  .widen (.bind (.twoSizes (.step .signedFor (fun _ => .pure (a _)) rfl) (.step .signedFor (fun _
    => .pure (b _)) rfl) (.step .signedFor (fun _ => .pure (b _)) rfl)) rfl) rfl
theorem pop2
    (k : ∀ a b, R (.stack (.pop2 a b)) (join [Encode.registerPair a b, Encode.require (a != b)])) :
    Gets w ([.nd, .vvvv, .loose] ++ inRmSlots) (do
      let (first, second) ← Decode.registerPair
      DecodeM.require (first != second)
      return .stack (.pop2 first second)) R :=
  .widen (.bind (.registerPair fun _ _ => .require fun e => .add (.require e) (.pure (k ..)) rfl)
    rfl) rfl
theorem uwrmsr {g} (k : ∀ v, R (.system (.uwrmsr (.imm v) g)) (join [narrowed 32 v])) :
    Gets w immSlots (do return .system (.uwrmsr (.imm (Bits.zext 64 (← Field.unsigned 32))) g)) R :=
  .widen (.step (.widened (k := 64) (by decide)) (fun _ => .pure (k _)) rfl) rfl
theorem urdmsr {g} (k : ∀ v, R (.system (.urdmsr g (.imm v))) (join [narrowed 32 v])) :
    Gets w immSlots (do return .system (.urdmsr g (.imm (Bits.zext 64 (← Field.unsigned 32))))) R :=
  .widen (.step (.widened (k := 64) (by decide)) (fun _ => .pure (k _)) rfl) rfl
theorem insertps {v} (k : ∀ a b c, R (.simdMove (.insertps v a b c)) (join [imm8 (a ++ b ++ c)])) :
    Gets w immSlots (do
      let c ← Field.imm8
      return .simdMove (.insertps v (c.slice 6 2) (c.slice 4 2) (c.slice 0 4))) R :=
  .map (.last (.anyByte _ fun _ => k ..))
theorem dpp {p v} (k : ∀ a b, R (.simdFloat (.dpp p v a b)) (join [imm8 (a ++ b)])) :
    Gets w immSlots (do
      let c ← Field.imm8
      return .simdFloat (.dpp p v (c.slice 4 4) (c.slice 0 4))) R :=
  .map (.last (.anyByte _ fun _ => k ..))
theorem pclmulqdq {v} (k : ∀ a b, R (.crypto (.pclmulqdq v a b))
      (join [imm8 (byte (Half.index a + 16 * Half.index b))])) :
    Gets w immSlots (do
      let c ← Field.imm8
      return .crypto (.pclmulqdq v (halfAt c 0) (halfAt c 4))) R :=
  .map (.last (.anyByte _ fun _ => k ..))
theorem sha1rnds4 (k : ∀ s x y, R (.crypto (.sha (.sha1rnds4 s) x y))
      (join [vecMem y, Encode.sha1Stage s, vecReg x])) :
    Gets w (.imm :: laneSlots false) (do
      let src ← Field.vecMem
      return .crypto (.sha (.sha1rnds4 (← Decode.sha1Stage)) (← Field.vecReg) src)) R :=
  .widen (.after .vecMem .sha1Stage (fun _ _ => .step .vecReg (fun _ => .pure (k ..)) rfl) rfl rfl)
    rfl
theorem sm3rnds2 (k : ∀ s x y z, R (.crypto (.sm3 (.rnds2 s) x y z))
      (join [vecMem z, imm8 (byte (2 * s.toNat)), vecReg x, vvvvVec y])) :
    Gets w (.imm :: laneSlots false) (do
      let src ← Field.vecMem
      return .crypto
        (.sm3 (.rnds2 ((← Field.imm8).slice 1 5)) (← Field.vecReg) (← Field.vvvvVec) src)) R :=
  .widen (.after .vecMem ⟨.anyByte (fun b => Encode.byte (2 * (b.slice 1 5).toNat)) fun _ => rfl⟩
    (fun _ _ => .step .vecReg (fun _ => .step .vvvvVec (fun _ => .pure (k ..)) rfl) rfl)
    rfl rfl) rfl

/-- The length is read and ignored. -/
theorem cmpScalarToMask {p} (k : ∀ q a x y z, R (.simdFloat (.cmpScalarToMask q p a x y z))
      (join [mergeMask a, maskReg x, vvvvVec y, floatScalar sae z, Encode.floatPredicate q])) :
    Gets w (.imm :: laneSlots false) (do
      let v ← Field.maskOperands (Field.floatScalar Field.sae)
      return .simdFloat (.cmpScalarToMask (← Decode.floatPredicate) p v.mask v.dst v.left v.right))
      R :=
  .widen (.bind (.anyLength (fun _ => .step .mergeMask (fun _ => .step .maskReg (fun _ => .step
    .vvvvVec (fun _ => .step (.floatScalar .sae) (fun _ => .pure (.step .floatPredicate (fun _ =>
    .pure ((merge_join [_, _, _, _]).subst (motive := R _) (k ..))) rfl)) rfl) rfl) rfl) rfl) rfl)
    rfl) rfl

end Gets.Row
end X86.Encode
