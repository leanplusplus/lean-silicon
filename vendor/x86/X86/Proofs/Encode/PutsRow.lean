-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsVector

/-! Ends of lines that read in their own way. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
open Field
variable {α : Type} {U : Slots} {o : Operands} {m : DecodeM α} {a : α}

/-- Checks that pass, and read at most ModRM, change nothing. -/
theorem Finds.before {m' P} (h : Finds U m P o) (k : ∀ f (c : Ctx f) p, Carries c U o →
    ∃ q, (q = p ∨ q = p.sawModrm) ∧
      run m' (c.state p) (c.bytes p) = run m (c.state q) (c.bytes q)) :
    Finds U m' P o := by
  intro f c p rest car r i
  obtain ⟨_, rfl | rfl, e⟩ := k f c p car
  · exact let ⟨a, q, x, y, z⟩ := h f c _ rest car r i; ⟨a, q, x, e.trans y, z⟩
  · obtain ⟨ph, u, xs⟩ := p
    obtain ⟨a, q, x, y, z⟩ := h f c (Pos.sawModrm ⟨ph, u, xs⟩) rest car (by cases ph <;> exact r) i
    exact ⟨a, q, x, e.trans y, by cases ph <;> exact ⟨z.1, z.2, z.3⟩⟩

theorem Finds.noRounding {P} (h : Finds U m P o) (l : Only U o) :
    Finds U (do DecodeM.require (!(← hasEmbeddedRounding)); m) P ((needing .noRounding).merge o) :=
  Puts.noRounding.finds.bind (fun _ e => e ▸ h) Puts.noRounding.only l rfl

theorem Finds.anyLength {P} (h : Finds U m P o) (l : Only U o) :
    Finds U (DecodeM.length >>= fun _ => m) P o :=
  blank_merge (a := o) ▸ Finds.bind (T := []) (P := fun _ => True) (.of [] rfl fun _ _ _ =>
    ⟨_, _, trivial, Reads.lengthCode.map, afterLength_keeps⟩) (fun _ _ => h) .blank l rfl

def scalarOperands (last : DecodeM α) : DecodeM (MaskOperands α) := do
  pure ⟨.v128, ← Field.mergeMask, ← Field.maskReg, ← Field.vvvvVec, ← last⟩

theorem Finds.scalarCompare {β} {last : DecodeM β} {k : _ → _ → _ → β → DecodeM α} {P}
    (h : Finds U (scalarOperands last >>= fun v => k v.mask v.dst v.left v.right) P o)
    (l : Only U o) :
    Finds U (Field.maskOperands last >>= fun v => k v.mask v.dst v.left v.right) P o :=
  (h.anyLength l).before fun _ _ _ _ => ⟨_, .inl rfl, by
    simp only [Field.maskOperands, scalarOperands, run_bind, run_pure, Option.bind_assoc,
      Option.bind_some]⟩

theorem Carries.modrmByte {f} {c : Ctx f} {T} (car : Carries c T o) (k : T.contains .rm)
    (e : o.rm = some (.reg (.plain 0))) : c.m.field 6 2 = 3 ∧ c.m.field 0 3 = 0 := by
  have : f.operands.rm = o.rm := by
    simpa only [fields, keep, k, if_true] using congrArg (·.rm) car.same
  have : f.rm = .reg (.plain 0) := by rw [Form.rm, this, e]; rfl
  have k := c.notMem (by rw [this]; rfl)
  exact ⟨k.1, by rw [k.2.1, this]; rfl⟩

namespace Puts.Row

theorem bfloat16 (h : Puts U m a o) :
    Puts U (do DecodeM.require (!(← hasEmbeddedRounding)); m) a ((needing .noRounding).merge o) :=
  ⟨h.only.need rfl, h.finds.noRounding h.only⟩

theorem _root_.X86.Encode.Twin.Row.bfloat16 (h : Twin U m o) :
    Twin U (do DecodeM.require (!(← hasEmbeddedRounding)); m) ((needing .noRounding).merge o) :=
  ⟨h.only.need rfl, h.finds.noRounding h.only⟩

theorem jmpabs (h : Puts U m a o) (k : apart [.addr] U) :
    Puts (seq [.addr] U) (do DecodeM.require (!(← head).prefix67); m) a o := by
  have b : Puts [.addr] (Pure.pure ()) () blank := (Puts.pure rfl).widen rfl
  have x := b.skip (k := fun _ => m) h k
  refine ⟨x.only, x.finds.before fun f c p car => ⟨_, .inl rfl, ?_⟩⟩
  have : f.operands.addressSize = none :=
    congrArg (·.addressSize) (Carries.split (by rwa [blank_merge]) b.only h.only k).1.same
  rw [run_bind, run_head]
  simp only [Ctx.stateWith, Form.head, this]; rfl

theorem ptwrite {k : Size32Up → DecodeM α} {s} (h : Puts U (k s) a o) (e : apart sizeSlots U) :
    Puts (seq sizeSlots U) (do DecodeM.require (!(← head).prefix66); DecodeM.opSize32or64 >>= k) a
      ((Encode.opSize32or64 s).merge o) := by
  have b : Puts sizeSlots _ s _ := Puts.opSize32or64.widen rfl
  refine ⟨(b.bind h e).only, (b.bind h e).finds.before fun f c p car => ⟨_, .inl rfl, ?_⟩⟩
  have car := (car.split b.only h.only e).1
  have : f.operands.size = none := (congrArg (·.size) car.same).trans (by cases s <;> rfl)
  have : (c.state p).head.prefix66 = false := by
    have := car.size rfl
    simp_all [Ctx.stateWith, Form.head, plainSize]
  rw [run_bind, run_head, Option.bind_some, this]; rfl

theorem tilezero (h : Puts U m a o) (k : apart inRmSlots U) :
    Puts (seq inRmSlots U) (do DecodeM.require ((← modrm).field 0 3 == 0); m) a
      (anyRegister.merge o) := by
  have b := skipOperand_register.bind (k := fun _ => m) h k
  refine ⟨b.only, b.finds.before fun f c p car => ⟨_, .inr rfl, ?_⟩⟩
  have := car.modrmByte rfl rfl
  have x := fun p => Reads.modrm (c := c) (p := p) (car.modrm rfl)
  simp only [skipOperand, regOrMem, isRegister, run_bind, show ∀ p, run _ _ _ = _ from x, this,
    Option.bind_some, run_pure]
  obtain ⟨ph, _⟩ := p
  cases ph <;> rfl

theorem hreset (h : Puts U m a o) (k : apart (.reg :: inRmSlots) U) :
    Puts (seq (.reg :: inRmSlots) U)
      (do mayRejectUnless .hresetOperand ((← modrm) == 0xC0#8); skipOperand; m) a
      ((inReg (.plain 0)).merge (anyRegister.merge o)) := by
  have r : Puts [.reg] (Pure.pure ()) () (inReg (.plain 0)) :=
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ p _ _ _ i =>
    ⟨(), p, rfl, .pure, i, fun g e => by cases g <;> simpa [setBy, inReg, blank] using e, by simp⟩⟩
  have b := (r.bind (k := fun _ => skipOperand) skipOperand_register rfl).bind (k := fun _ => m) h k
  rw [show Operands.merge _ o = (inReg (.plain 0)).merge (anyRegister.merge o) by
    simp [Operands.merge, inReg, anyRegister, blank]] at b
  refine ⟨b.only, b.finds.before fun f c p car => ⟨_, .inr rfl, ?_⟩⟩
  have := car.modrmByte rfl rfl
  have d : c.m.field 3 3 = 0 := by
    rw [c.digit, Form.reg, show f.operands.reg = _ from congrArg (·.reg) car.same]; rfl
  have : c.m = 0xC0#8 := BitVec.eq_of_toNat_eq (by
    have := c.m.isLt; simp only [field_eq, Bits.toNat] at *; show _ = 192; omega)
  rw [run_bind, Reads.modrm (car.modrm rfl), this]; rfl

theorem uwrmsr {v src} : Puts immSlots
    (do return Instr.system (.uwrmsr (.imm (Bits.zext 64 (← Field.unsigned 32))) src))
    (.system (.uwrmsr (.imm v) src)) (join [Encode.narrowed 32 v]) :=
  (narrowed (g := fun v => Instr.system (.uwrmsr (.imm v) src)) rfl).last

theorem urdmsr {v dst} : Puts immSlots
    (do return Instr.system (.urdmsr dst (.imm (Bits.zext 64 (← Field.unsigned 32)))))
    (.system (.urdmsr dst (.imm v))) (join [Encode.narrowed 32 v]) :=
  (narrowed (g := fun v => Instr.system (.urdmsr dst (.imm v))) rfl).last

theorem insertps {x src dst zeroed} : Puts immSlots
    (do let c ← Field.imm8
        return Instr.simdMove (.insertps x (c.slice 6 2) (c.slice 4 2) (c.slice 0 4)))
    (.simdMove (.insertps x src dst zeroed)) (join [Encode.imm8 (src ++ dst ++ zeroed)]) :=
  have : ∀ (a b : Bits 2) (c : Bits 4), let v : Byte := a ++ b ++ c
      v.slice 6 2 = a ∧ v.slice 4 2 = b ∧ v.slice 0 4 = c := by decide
  (imm8.map.to (by simp only [this])).last

theorem dpp {p x a b} : Puts immSlots
    (do let c ← Field.imm8
        return Instr.simdFloat (.dpp p x (c.slice 4 4) (c.slice 0 4)))
    (.simdFloat (.dpp p x a b)) (join [Encode.imm8 (a ++ b)]) :=
  have : ∀ a b : Bits 4, let v : Byte := a ++ b; v.slice 4 4 = a ∧ v.slice 0 4 = b := by decide
  (imm8.map.to (by simp only [this])).last

theorem pclmulqdq {x l r} : Puts immSlots
    (do let c ← Field.imm8
        return Instr.crypto (.pclmulqdq x (halfAt c 0) (halfAt c 4)))
    (.crypto (.pclmulqdq x l r)) (join [Encode.imm8 (byte (l.index + 16 * r.index))]) := by
  cases l <;> cases r <;> exact .last (.to (.map imm8) rfl)

theorem sm3 {n dst left src} : Puts (.vvvv :: regSlots ++ immSlots)
    (do return Instr.crypto
          (.sm3 (.rnds2 ((← Field.imm8).slice 1 5)) (← Field.vecReg) (← Field.vvvvVec) src))
    (.crypto (.sm3 (.rnds2 n) dst left src))
    (join [Encode.imm8 (byte (2 * n.toNat)), Encode.vecReg dst, Encode.vvvvVec left]) :=
  .to (Steps.to (imm8.next <| vecReg.next <| vvvvVec.next .done) rfl)
    (by rw [(by decide : ∀ n : Bits 5, (byte (2 * n.toNat)).slice 1 5 = n)])

theorem cmpScalarToMask {q p k dst left right} :
    Puts (.imm :: scalarSlots (.rounding :: rmSlots))
      (do let v ← Field.maskOperands (Field.floatScalar Field.sae)
          return Instr.simdFloat
            (.cmpScalarToMask (← Decode.floatPredicate) p v.mask v.dst v.left v.right))
      (.simdFloat (.cmpScalarToMask q p k dst left right))
      (join [Encode.mergeMask k, Encode.maskReg dst, Encode.vvvvVec left,
        Encode.floatScalar Encode.sae right, Encode.floatPredicate q]) := by
  rw [show join [_, _, _, _, _] = _ from merge_join [_, _, _, _]]
  have x : Puts (scalarSlots (.rounding :: rmSlots)) (scalarOperands
    (Field.floatScalar Field.sae)) _ _ :=
    Steps.to (mergeMask (k := k).next <| (@maskReg dst).next <| (vvvvVec (v := left)).next <|
      (Puts.floatScalar (x := right) @Puts.sae rfl rfl).next .done) rfl
  have b := (x.next (k := fun v => Decode.floatPredicate >>= fun q =>
    Pure.pure (Instr.simdFloat (.cmpScalarToMask q p v.mask v.dst v.left v.right))) <|
      (floatPredicate (v := q)).next .done).to
      (U := .imm :: scalarSlots (.rounding :: rmSlots)) rfl
  exact ⟨b.only, b.finds.scalarCompare (k := fun a b c d => do
    return Instr.simdFloat (.cmpScalarToMask (← Decode.floatPredicate) p a b c d)) b.only⟩

theorem _root_.X86.Encode.Twin.Row.cmpScalarToMask {q p k dst left right} :
    Twin (.imm :: scalarSlots (.rounding :: rmSlots))
      (do let v ← Field.maskOperands (Field.floatScalar Field.sae)
          return Instr.simdFloat
            (.cmpScalarToMask (← Decode.floatPredicate) p v.mask v.dst v.left v.right))
      (join [Encode.mergeMask k, Encode.maskReg dst, Encode.vvvvVec left,
        Encode.floatScalar Encode.sae right, Encode.floatPredicate q]) := by
  rw [show join [_, _, _, _, _] = _ from merge_join [_, _, _, _]]
  have x : Twin (scalarSlots (.rounding :: rmSlots)) (scalarOperands
    (Field.floatScalar Field.sae)) _ :=
    ((mergeMask (k := k)).still rfl fun _ => (@maskReg dst).still rfl fun _ =>
      (vvvvVec (v := left)).still rfl fun _ =>
      (Twin.floatScalar (x := right) @Twin.sae rfl rfl).next right fun _ => .done).to rfl
  have b := (x.next (k := fun v => Decode.floatPredicate >>= fun q =>
    Pure.pure (Instr.simdFloat (.cmpScalarToMask q p v.mask v.dst v.left v.right))) ⟨.v128, k, dst,
      left, right⟩ fun _ =>
      (floatPredicate (v := q)).still rfl fun _ => .done).to
      (U := .imm :: scalarSlots (.rounding :: rmSlots)) rfl
  exact ⟨b.only, b.finds.scalarCompare (k := fun a b c d => do
    return Instr.simdFloat (.cmpScalarToMask (← Decode.floatPredicate) p a b c d)) b.only⟩

end Puts.Row
end X86.Encode
