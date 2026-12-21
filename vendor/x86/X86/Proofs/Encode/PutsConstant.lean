-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsPrefix

/-! Readers of constants. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size}

theorem run_imm8 {s bs} (v : Byte) : run Field.imm8 s (v.toBytes ++ bs) = some ((v, s), bs) := by
  simp only [Field.imm8, Field.unsigned, run_bind, run_parse, unsigned_sound (n := 8) rfl,
    Option.map_some, Option.bind_some, run_pure, zext_zext (n := 8) (by decide)]

theorem modeIn_modeByte (mode) : Field.modeIn (modeByte mode) = mode := by
  rcases mode with _ | _ | _ | _ | _ <;> rfl

theorem size_bytes (sz : Size) : sz.bits % 8 == 0 && sz.bits ≤ᵇ 64 := by cases sz <;> rfl

namespace Puts

theorem const {m : DecodeM α} {a xs ns} (k : ns.any Need.never || ns.all (Need.steady immSlots))
    (h : ∀ f (c : Ctx f) p bs, (∀ n ∈ ns, f.grants c.d n) →
      run m (c.state p) (xs ++ bs) = some ((a, c.state p), bs)) :
    Puts immSlots m a { blank with imm := xs, needs := ns } := by
  refine ⟨⟨rfl, rfl, by simpa [marked, blank, lows] using k⟩, fun f c p rest x r e =>
    ⟨a, { p with imm := rest }, rfl, ?_, rfl,
      fun g u => by cases g <;> simpa [setBy, blank, Pos.uses] using u,
      fun u => by simpa using u⟩⟩
  rw [Reads, ready (r rfl), ready (p := { p with imm := rest }) (r rfl), e]
  exact h f c p rest x.needs

theorem signed {n bits} {v : Bits n} (w : Width bits) : Puts immSlots
    (do return Bits.zext n (← parse (Parser.signed bits))) v (Encode.signed bits v) := by
  unfold Encode.signed
  split
  · refine const rfl fun _ _ _ bs _ => ?_
    obtain ⟨x, h, rfl⟩ := signed_sound (bs := bs) w ‹_›
    simp only [run_bind, run_parse, h, Option.map_some, Option.bind_some, run_pure]
  · exact impossible rfl

theorem width (sz : Size) : Width (min sz.bits 32) := by cases sz <;> simp [Width, Size.bits]

theorem bytes {n} {v : Bits n} (k : n % 8 == 0) : Puts immSlots (parse (Parser.unsigned n))
    (v.zext 64) (Encode.unsigned v) :=
  const rfl fun _ _ _ _ _ => by rw [run_parse, unsigned_sound (eq_of_beq k)]; rfl
theorem unsigned {n} {v : Bits n} (k : n % 8 == 0 && n ≤ᵇ 64) :
    Puts immSlots (Field.unsigned n) v (Encode.unsigned v) :=
  have k := Bool.and_eq_true_iff.1 k
  (bytes k.1).map.to (zext_zext (by simpa using k.2) v)
theorem imm8 {v} : Puts immSlots Field.imm8 v (Encode.imm8 v) := unsigned rfl

theorem controlByte {d used v} (k : (v >>> used != 0#8) = false) :
    Puts immSlots (Field.controlByte d used) v (Encode.imm8 v) :=
  const rfl fun _ _ _ _ _ => by
    simp only [Field.controlByte, run_bind, run_imm8, Option.bind_some, reservedIf, k]; rfl

theorem offset {bits v} (w : Width bits) :
    Puts immSlots (parse (Parser.signed bits)) v (Encode.signed bits v) := by
  unfold Encode.signed
  split
  · refine const rfl fun _ _ _ bs _ => ?_
    obtain ⟨x, h, rfl⟩ := signed_sound (bs := bs) w ‹_›
    simp [run_parse, h, Bits.zext]
  · exact impossible rfl
theorem signedFor {v} : Puts immSlots (Field.signedFor sz) v (Encode.signedFor sz v) :=
  offset (width sz)
theorem imm {v} : Puts immSlots (Field.imm sz) v (Encode.imm sz v) :=
  signed (width sz)
theorem signedImm8 {v} : Puts immSlots (Field.signedImm8 sz) v (Encode.signedImm8 sz v) :=
  signed (width .b8)
theorem is4 {v} : Puts immSlots Field.is4 v (Encode.is4 v) := by
  have back : ∀ v : VReg, v.toNat <ᵇ 16 → (byte (16 * v.toNat)).field 4 4 = v.toNat := by decide
  unfold Encode.is4 Encode.require
  split <;> split <;> refine const (xs := (byte (16 * v.toNat)).toBytes) rfl fun _ c _ _ n => ?_
  any_goals exact nomatch n .impossible (.head _)
  all_goals simp only [Field.is4, Field.vec, Field.reachable, run_bind, run_imm8, Option.bind_some,
    run_long, run_pure, back v ‹_›]
  · rw [Nat.mod_eq_of_lt (by simp_all)]; simp
  · rw [show (c.state _).dialect.is64Bit = true from n _ (.head _)]; simp
theorem imm6 {v} : Puts immSlots Decode.imm6 v (Encode.imm6 v) :=
  imm8.map.to ((by decide : ∀ v : Bits 6, (v.zext 8).zext 6 = v) v)
theorem signedPredicate {v} :
    Puts immSlots Decode.signedPredicate v (Encode.signedPredicate v) := by
  cases v <;> first | exact impossible rfl | exact .to (.map (controlByte (by decide))) rfl
theorem unsignedPredicate {v} : Puts immSlots Decode.unsignedPredicate v
    (Encode.unsignedPredicate v) := by
  cases v <;> first | exact impossible rfl | exact .to (.map (controlByte (by decide))) rfl
theorem strControl {c l a p x y out} (k : out = if outputBit out == 0 then x else y) :
    Puts immSlots (Decode.strControl l x y) ⟨c, l, a, p, out⟩
      (Encode.strControl ⟨c, l, a, p, out⟩) := by
  refine imm8.map.to ?_
  have : ∀ n, n = outputBit out → let b := byte (charBit c + aggregationBits a + polarityBits p + n)
      b.bit 0 = (charBit c == 1) ∧ b.bit 1 = (aggregationBits a == 6) ∧ b.bit 6 = (n != 0) ∧
        b.field 2 2 = aggregationBits a / 4 ∧ b.field 4 2 = polarityBits p / 16 := by
    rintro _ rfl
    cases out <;> cases a <;> (try cases ‹Sign›) <;> cases c <;> cases p <;> decide
  simp only [byTwoBits, this _ rfl]
  cases out <;> cases k <;> cases a <;> (try cases ‹Sign›) <;> cases c <;> cases p <;> rfl
theorem floatPredicate {v} : Puts immSlots Decode.floatPredicate v (Encode.floatPredicate v) := by
  have back : let b := byte (predicateCode v)
      FloatPredicate.ofByte b = v ∧ (b >>> 5 != 0#8) = false ∧
        (predicateCode v <ᵇ 8 → (b >>> 3 != 0#8) = false ∧ b &&& 7#8 = b) := by
    obtain ⟨a, b, c, d, k⟩ := v
    cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> exact ⟨rfl, by decide⟩
  unfold Encode.floatPredicate
  split <;> refine const (xs := (byte (predicateCode v)).toBytes) rfl fun f c _ _ n => ?_
  all_goals
    simp only [Decode.floatPredicate, Field.controlByte, run_bind, run_head, Option.bind_some]
    split <;> simp only [run_bind, run_imm8, Option.bind_some, reservedIf, back.2.1]
  · simp [back.2.2 ‹_›, run_pure, back.1]
  · simp [run_pure, back.1]
  · exact absurd (eq_of_beq ‹_›) (bne_iff_ne.1 (n _ (.head _)))
  · simp [run_pure, back.1]
theorem grid {p g} : Puts immSlots (Decode.grid p) g (Encode.grid p g) := by
  obtain ⟨n, m, x⟩ := g
  have back : ∀ n : Bits 4, let b := byte (16 * n.toNat + 8 * flag (suppresses x)) + modeByte m
      b.slice 4 4 = n ∧ Field.modeIn b = m ∧ b.bit 3 = suppresses x ∧ (b >>> 8 != 0#8) = false ∧
        (n == 0#4 → (b >>> 4 != 0#8) = false) := by
    rcases m with _ | _ | _ | _ | _ <;> cases x <;> decide
  have float : Puts immSlots (Decode.grid .half) ⟨n, m, x⟩ (Encode.grid .half ⟨n, m, x⟩) := by
    have := back n
    simp only [Encode.grid]
    split <;> refine const (xs := Bits.toBytes (n := 8) _) rfl fun f c q _ k => ?_
    all_goals
      simp only [Decode.grid, Field.controlByte, run_bind, run_head, Option.bind_some, run_imm8,
        reservedIf]
    · cases (c.state q).head.encoding == .evex <;> cases x <;> simp_all [run_pure, suppresses]
    · rw [show ((c.state q).head.encoding == .evex) = true from k _ (.head _)]
      cases x <;> simp_all [run_pure, suppresses]
  cases p <;> try exact float
  refine Steps.to (imm8.next (.doneIf fun e => ?_)) rfl
  rw [(by decide : ∀ n : Bits 4, (byte (16 * n.toNat)).slice 4 4 = n)]
  cases x <;> simp_all [suppresses]
theorem getmantOp {i s n} :
    Puts immSlots Decode.getmantOp (.getmant i s n) (Encode.getmantOp i s n) := by
  cases i <;> cases s <;> cases n <;> exact .to (.map (controlByte (by decide))) rfl
theorem rangeOp {o s} : Puts immSlots Decode.rangeOp (.range o s) (Encode.rangeOp o s) := by
  cases o <;> cases s <;> exact .to (.map (controlByte (by decide))) rfl
theorem minmaxOp {o s r} :
    Puts immSlots Decode.minmaxOp (.minmax o s r) (Encode.minmaxOp o s r) := by
  cases o <;> cases s <;> cases r <;> exact .to (.map (controlByte (by decide))) rfl
theorem sha1Stage {v} : Puts immSlots Decode.sha1Stage v (Encode.sha1Stage v) := by
  cases v <;> exact .to (.map imm8) rfl

end Puts

end X86.Encode
