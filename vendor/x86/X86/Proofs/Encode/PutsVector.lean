-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsGeneral

/-! Readers of vector operands, built from the rules. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {T D S : Slots} {o : Operands}

abbrev sourceSlots : Slots := .broadcast :: rmSlots
abbrev unarySlots (T : Slots) : Slots := .length :: .mask :: .zeroing :: .reg :: T
abbrev scalarSlots (T : Slots) : Slots := .mask :: .zeroing :: .reg :: .vvvv :: T
abbrev packedSlots (T : Slots) : Slots := .length :: scalarSlots T

namespace Puts

theorem mmxReg {v} : Puts regSlots Field.mmxReg v (Encode.mmxReg v) := regBits.map
theorem maskReg {v} : Puts regSlots Field.maskReg v (Encode.maskReg v) := maskOrTileReg.map
theorem tileReg {v} : Puts regSlots Decode.tileReg v (Encode.tileReg v) := maskOrTileReg.map
theorem vvvvMask {v} : Puts [.vvvv] Field.vvvvMask v (Encode.vvvvMask v) := vvvvBits.map
theorem vvvvTile {v} : Puts [.vvvv] Decode.vvvvTile v (Encode.vvvvTile v) := vvvvBits.map
theorem neededMask {k} : Puts maskSlots Decode.neededMask k (Encode.neededMask k) :=
  (mergeMask (k := some k)).bind (k := orInvalid) (pure rfl) rfl

theorem noEr : {r : _} → Puts [] Field.noEr r (Encode.noEr r)
  | .mxcsr => pure rfl
  | .masked | .sae | .static _ => impossible rfl

theorem vecMem : {x : _} → Puts rmSlots Field.vecMem x (Encode.vecMem x)
  | .reg _ => vecRm.map.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl

theorem mmxMem : {x : _} → Puts rmSlots Field.mmxMem x (Encode.mmxMem x)
  | .reg _ => rmBits.map.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl

theorem vecSource : {x : _} → Puts sourceSlots Field.vecSource x (Encode.vecSource x)
  | .reg _ => vecRm.map.one.ifReg rfl
  | .mem _ => whole.one.ifMem rfl
  | .broadcast _ => lane.one.ifMem rfl

theorem floatSource {m w} (last : ∀ a, Puts T m a (w a))
    (k₁ : fitReg [T, inRmSlots] (T ++ sourceSlots))
    (k₂ : fitMem [.broadcast :: memSlots] (T ++ sourceSlots)) :
    {x : _} → Puts (T ++ sourceSlots) (Field.floatSource m) x (Encode.floatSource w x)
  | .reg r _ => Steps.ifReg ((last r).next <| vecRm.next .done) k₁
  | .mem _ => whole.one.ifMem k₂
  | .broadcast _ => lane.one.ifMem k₂

theorem floatScalar {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fitReg [T, inRmSlots] (T ++ rmSlots))
    (k₂ : fitMem [memSlots] (T ++ rmSlots)) :
    {x : _} → Puts (T ++ rmSlots) (Field.floatScalar m) x (Encode.floatScalar w x)
  | .reg r _ => Steps.ifReg ((last r).next <| vecRm.next .done) k₁
  | .mem _ => mem.map.one.ifMem k₂

theorem scalarSource {m w} (last : ∀ a, Puts T m a (w a))
    (k₁ : fitReg [T, inRmSlots] (T ++ rmSlots))
    (k₂ : fitMem [memSlots] (T ++ rmSlots)) (k₃ : fit (some .legacy) [rmSlots] (T ++ rmSlots))
    (k₄ : fit (some .vex) [rmSlots] (T ++ rmSlots))
    (k₅ : fit (some .evex) [T ++ rmSlots] (T ++ rmSlots)) :
    {x : _} → Puts (T ++ rmSlots) (Field.scalarSource m) x (Encode.scalarSource w x)
  | .legacy _ => Steps.legacy (vecMem.next .done) k₃
  | .vex _ => Steps.vex (vecMem.next .done) k₄
  | .evex _ => Steps.evex ((floatScalar last k₁ k₂).next .done) k₅

variable {m : DecodeM α} {w : α → Operands}

theorem form (last : ∀ a, Puts T m a (w a)) (k₁ : fit (some .legacy) [] (.length :: T))
    (k₂ : fit (some .vex) [[.length]] (.length :: T))
    (k₃ : fit (some .evex) [[.length], T] (.length :: T)) :
    {x : _} → Puts (.length :: T) (Field.form m) x (Encode.form w x)
  | .legacy => Steps.done.legacy k₁
  | .vex _ => Steps.vex (vexLength.next .done) k₂
  | .evex _ k => Steps.evex (length.next <| (last k).next .done) k₃

theorem scalarForm (last : ∀ a, Puts T m a (w a)) (k₁ : fit (some .legacy) [] T)
    (k₂ : fit (some .vex) [] T) (k₃ : fit (some .evex) [T] T) :
    {x : _} → Puts T (Decode.scalarForm m) x (Encode.scalarForm w x)
  | .legacy => Steps.done.legacy k₁
  | .vex => Steps.done.vex k₂
  | .evex k => Steps.evex ((last k).next .done) k₃

theorem unary (last : ∀ a, Puts T m a (w a))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (unarySlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, rmSlots] (unarySlots T))
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, T] (unarySlots T)) :
    {x : _} → Puts (unarySlots T) (Field.unary m) x (Encode.unary w x)
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) k₁
  | .vex .. => Steps.vex (vexLength.next <| vecReg.next <| vecMem.next .done) k₂
  | .evex _ _ _ x =>
    Steps.evex (length.next <| masking.next <| vecReg.next <| (last x).next .done) k₃

theorem packed (last : ∀ a, Puts T m a (w a))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (packedSlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, [.vvvv], rmSlots] (packedSlots T))
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    {x : _} → Puts (packedSlots T) (Field.packed m) x (Encode.packed w x)
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) k₁
  | .vex .. => Steps.vex (vexLength.next <| vecReg.next <| vvvvVec.next <| vecMem.next .done) k₂
  | .evex _ _ _ _ x =>
    Steps.evex (length.next <| masking.next <| vecReg.next <| vvvvVec.next <|
      (last x).next .done) k₃

theorem scalar (last : ∀ a, Puts T m a (w a))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (scalarSlots T))
    (k₂ : fit (some .vex) [regSlots, [.vvvv], rmSlots] (scalarSlots T))
    (k₃ : fit (some .evex) [maskSlots, regSlots, [.vvvv], T] (scalarSlots T)) :
    {x : _} → Puts (scalarSlots T) (Field.scalar m) x (Encode.scalar w x)
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) k₁
  | .vex .. => Steps.vex (vecReg.next <| vvvvVec.next <| vecMem.next .done) k₂
  | .evex _ _ _ x =>
    Steps.evex (masking.next <| vecReg.next <| vvvvVec.next <| (last x).next .done) k₃

theorem form_nothing {x} : Puts [.length] (Field.form (Pure.pure ())) x (Encode.form nothing x) :=
  form (fun _ => pure rfl) rfl rfl rfl
theorem form_invalid {x : VecForm α} :
    Puts [.length] (Field.form DecodeM.invalid) x (Encode.form Encode.invalid x) :=
  form (fun _ => impossible rfl) rfl rfl rfl
theorem unary_invalid {x : Unary α} :
    Puts (unarySlots rmSlots) (Field.unary DecodeM.invalid) x (Encode.unary Encode.invalid x) :=
  unary (fun _ => impossible rfl) rfl rfl rfl
theorem packed_invalid {x : Packed α} :
    Puts (packedSlots rmSlots) (Field.packed DecodeM.invalid) x (Encode.packed Encode.invalid x) :=
  packed (fun _ => impossible rfl) rfl rfl rfl
theorem scalar_invalid {x : Scalar α} :
    Puts (scalarSlots rmSlots) (Field.scalar DecodeM.invalid) x (Encode.scalar Encode.invalid x) :=
  scalar (fun _ => impossible rfl) rfl rfl rfl

theorem unmasked :
    {x : _} → Puts (.length :: .reg :: .vvvv :: rmSlots) Field.unmasked x (Encode.unmasked x)
  | .legacy .. => Steps.legacy (vecReg.next <| vecMem.next .done) (by rfl)
  | .vex .. => Steps.vex (vexLength.next <| vecReg.next <| vvvvVec.next <|
    vecMem.next .done) (by rfl)
  | .evex .. => Steps.evex (length.next <| vecReg.next <| vvvvVec.next <|
    vecMem.next .done) (by rfl)

theorem vecDest : {x : _} → Puts (unarySlots rmSlots) Field.vecDest x (Encode.vecDest x)
  | .reg .. =>
    Steps.ifReg ((form (fun _ => masking) rfl rfl rfl).next <| vecRm.next <|
      vecReg.next .done) (by rfl)
  | .mem .. =>
    Steps.ifMem ((form (fun _ => mergeMask) rfl rfl rfl).next <| mem.next <|
      vecReg.next .done) (by rfl)

theorem maskOperands {x} (last : ∀ a, Puts T m a (w a))
    (k : fit none [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    Puts (packedSlots T) (Field.maskOperands m) x (Encode.maskOperands w x) :=
  Steps.to (length.next <| mergeMask.next <| maskReg.next <| vvvvVec.next <| (last _).next .done) k

theorem merged {d wd} {s : DecodeM β} {ws} (mask : ∀ a, Puts T m a (w a))
    (dst : ∀ a, Puts D d a (wd a)) (src : ∀ a, Puts S s a (ws a))
    (k₁ : fit (some .legacy) [D, S] (.vvvv :: T ++ D ++ S))
    (k₂ : fit (some .vex) [D, [.vvvv], S] (.vvvv :: T ++ D ++ S))
    (k₃ : fit (some .evex) [T, D, [.vvvv], S] (.vvvv :: T ++ D ++ S)) :
    {x : _} → Puts (.vvvv :: T ++ D ++ S) (Field.merged m d s) x (Encode.merged w wd ws x)
  | .legacy a b => Steps.legacy ((dst a).next <| (src b).next .done) k₁
  | .vex a _ b => Steps.vex ((dst a).next <| vvvvVec.next <| (src b).next .done) k₂
  | .evex k a _ b =>
    Steps.evex ((mask k).next <| (dst a).next <| vvvvVec.next <| (src b).next .done) k₃

theorem mergeInto {x} (last : ∀ a, Puts rmSlots m a (w a)) :
    Puts (.vvvv :: regSlots ++ rmSlots) (Field.mergeInto m) x (Encode.mergeInto w x) :=
  merged (T := []) (fun _ => pure rfl) (fun _ => vecReg) last rfl rfl rfl

theorem orMmx (last : ∀ a, Puts T m a (w a))
    (k : fit (some .legacy) [regSlots, rmSlots] (.split :: T)) :
    {x : _} → Puts (.split :: T) (Field.orMmx m) x (Encode.orMmx w x)
  | .mmx .. => Steps.mmx (mmxReg.next <| mmxMem.next .done) k
  | .vec x => (last x).map.last.notMmx

theorem shifted : {x : _} → Puts (.split :: .length :: .mask :: .zeroing :: .vvvv :: sourceSlots)
    Decode.shifted x (Encode.shifted x)
  | .mmx _ => Steps.mmx (mmxRm.next .done) (by rfl)
  | .legacy _ => notMmx (Steps.legacy (vecRm.next .done) (by rfl))
  | .vex .. => notMmx (Steps.vex (vexLength.next <| vvvvVec.next <| vecRm.next .done) (by rfl))
  | .evex .. =>
    notMmx (Steps.evex (length.next <| masking.next <| vvvvVec.next <|
      vecSource.next .done) (by rfl))

theorem shiftedUnmasked : {x : _} →
    Puts (.length :: .vvvv :: sourceSlots) Decode.shiftedUnmasked x (Encode.shiftedUnmasked x)
  | .legacy _ => Steps.legacy (vecRm.next .done) (by rfl)
  | .vex .. => Steps.vex (vexLength.next <| vvvvVec.next <| vecRm.next .done) (by rfl)
  | .evex _ .none .. => Steps.evex (length.next <| vvvvVec.next <| vecSource.next .done) (by rfl)
  | .mmx _ | .evex _ (.merge _) .. | .evex _ (.zero _) .. => impossible rfl

theorem gprToMask {dst src} : Puts (.reg :: inRmSlots) Decode.gprToMask (.fromGpr dst src)
    (join [Encode.maskReg dst, Encode.rmGpr src]) :=
      Steps.to (maskReg.next <| onlyGpr.next .done) (by rfl)
theorem intoMask_copy {dst src} : Puts (.reg :: inRmSlots) Decode.intoMask (.copy dst src)
    (join [Encode.maskReg dst, Encode.maskRm src]) :=
  Steps.to (maskReg.next (orReg maskRm.map).last.one) (by rfl)
theorem intoMask_mem {dst src} : Puts (.reg :: memSlots) Decode.intoMask (.fromMem dst src)
    (join [Encode.maskReg dst, Encode.mem src]) := Steps.to (maskReg.next orMem.last.one) (by rfl)

theorem fromGprRounding {r} : {s p : _} →
    Puts [.rounding, .static] (Decode.fromGprRounding s p) r (Encode.fromGprRounding s p r)
  | .b32, .double => ignoredEr.widen rfl
  | .b32, .half | .b32, .single | .b64, _ => er

theorem fromGprRounding_none : {s p : _} →
    Puts [.rounding, .static] (Decode.fromGprRounding s p) .mxcsr blank
  | .b32, .double => ignoredEr.widen rfl
  | .b32, .half | .b32, .single | .b64, _ => er

theorem convertFromGpr_plain {g p s x} :
    Puts (.w :: .rounding :: .static :: .reg :: .vvvv :: rmSlots) (Decode.convertFromGpr g p)
      (.fromGpr g s p x) (join [Encode.opSize32or64 s, Encode.mergeInto Encode.gprMem x]) :=
  Steps.to (opSize32or64.next <| fromGprRounding_none.over <|
    (mergeInto fun _ => gprMem).next .done) (by rfl)
theorem convertFromGpr_static {g p s r dst left src} :
    Puts (.w :: .rounding :: .static :: .reg :: .vvvv :: inRmSlots) (Decode.convertFromGpr g p)
      (.fromGprStatic g s p r dst left src)
      (join [Encode.opSize32or64 s, Encode.fromGprRounding s p (.static r), Encode.vecReg dst,
        Encode.vvvvVec left, Encode.vectorGpr src]) :=
  Steps.to (opSize32or64.next <| fromGprRounding.next <| vecReg.next <| vvvvVec.next <|
    vectorGpr.next .done) (by rfl)

theorem mode {g : Option RoundMode → α} {r} : Steps [immSlots]
    (do return g (Field.modeIn (← Field.imm8))) (g r) (join [Encode.imm8 (modeByte r)]) :=
  imm8.next ⟨fun _ => pure (congrArg g (modeIn_modeByte r))⟩

theorem unread {Ts o'} {m : DecodeM α} {a} (h : Puts T (Pure.pure ()) () o) (r : Steps Ts m a o') :
    Steps (T :: Ts) m a (o.merge o') := h.next (k := fun _ => m) r
theorem unreadEncoding {e} : Puts [] (Pure.pure ()) () (Encode.encoding e) :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ _ => .pure
theorem unreadLength {l} : Puts [.length] (Pure.pure ()) () (Encode.length l) :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ _ => .pure

theorem registerDest {f dst src} :
    Puts (unarySlots inRmSlots) Field.vecDest (.reg f dst src) (Encode.vecDest (.reg f dst src)) :=
  Steps.ifReg ((form (fun _ => masking) rfl rfl rfl).next <| vecRm.next <|
    vecReg.next .done) (by rfl)

theorem convertToHalves_plain {x r} :
    Puts (.rounding :: .imm :: unarySlots rmSlots) Decode.convertToHalves (.vcvtps2ph x r)
      (join [Encode.vecDest x, Encode.imm8 (modeByte r)]) :=
  Steps.to ((sae (r := .mxcsr)).over <| vecDest.next mode) (by rfl)
theorem convertToHalves_sae {k dst src r} :
    Puts (.rounding :: .imm :: unarySlots inRmSlots) Decode.convertToHalves
      (.vcvtps2phSae k dst src r)
      (join [Encode.sae .sae, Encode.encoding .evex, Encode.length .v512, Encode.masking k,
        Encode.vecRm dst, Encode.vecReg src, Encode.imm8 (modeByte r)]) :=
  Steps.to (sae.next <| unreadEncoding.unread <| unreadLength.unread <|
    masking.next <| vecRm.next <| vecReg.next mode) (by rfl)

end Puts

namespace Twin

theorem floatSource {m w} (last : ∀ a, Twin T m (w a))
    (k₁ : fitReg [T, inRmSlots] (T ++ sourceSlots))
    (k₂ : fitMem [.broadcast :: memSlots] (T ++ sourceSlots)) :
    {x : _} → Twin (T ++ sourceSlots) (Field.floatSource m) (Encode.floatSource w x)
  | .reg r _ => Twins.ifReg ((last r).next r fun _ => Puts.vecRm.still rfl fun _ => .done) k₁
  | .mem _ => (same .whole rfl).one.ifMem k₂
  | .broadcast _ => (same .lane rfl).one.ifMem k₂

theorem floatScalar {m w} (last : ∀ a, Twin T m (w a)) (k₁ : fitReg [T, inRmSlots] (T ++ rmSlots))
    (k₂ : fitMem [memSlots] (T ++ rmSlots)) :
    {x : _} → Twin (T ++ rmSlots) (Field.floatScalar m) (Encode.floatScalar w x)
  | .reg r _ => Twins.ifReg ((last r).next r fun _ => Puts.vecRm.still rfl fun _ => .done) k₁
  | .mem _ => (same Puts.mem.map rfl).one.ifMem k₂

variable {m : DecodeM α} {w : α → Operands}

theorem unary (last : ∀ a, Twin T m (w a))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (unarySlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, rmSlots] (unarySlots T))
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, T] (unarySlots T)) :
    {x : _} → Twin (unarySlots T) (Field.unary m) (Encode.unary w x)
  | .legacy .. =>
    Twins.legacy (Puts.vecReg.still rfl fun _ => Puts.vecMem.still rfl fun _ => .done) k₁
  | .vex .. => Twins.vex (vexLength.next .v128 fun _ => Puts.vecReg.still rfl fun _ =>
    Puts.vecMem.still rfl fun _ =>
      .done) k₂
  | .evex _ _ _ x => Twins.evex (length.next .v128 fun _ => Puts.masking.still rfl fun _ =>
    Puts.vecReg.still rfl fun _ =>
      (last x).next x fun _ => .done) k₃

theorem packed (last : ∀ a, Twin T m (w a))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (packedSlots T))
    (k₂ : fit (some .vex) [[.length], regSlots, [.vvvv], rmSlots] (packedSlots T))
    (k₃ : fit (some .evex) [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    {x : _} → Twin (packedSlots T) (Field.packed m) (Encode.packed w x)
  | .legacy .. =>
    Twins.legacy (Puts.vecReg.still rfl fun _ => Puts.vecMem.still rfl fun _ => .done) k₁
  | .vex .. => Twins.vex (vexLength.next .v128 fun _ => Puts.vecReg.still rfl fun _ =>
    Puts.vvvvVec.still rfl fun _ =>
      Puts.vecMem.still rfl fun _ => .done) k₂
  | .evex _ _ _ _ x => Twins.evex (length.next .v128 fun _ => Puts.masking.still rfl fun _ =>
      Puts.vecReg.still rfl fun _ => Puts.vvvvVec.still rfl fun _ => (last x).next x fun _ =>
        .done) k₃

theorem scalar (last : ∀ a, Twin T m (w a))
    (k₁ : fit (some .legacy) [regSlots, rmSlots] (scalarSlots T))
    (k₂ : fit (some .vex) [regSlots, [.vvvv], rmSlots] (scalarSlots T))
    (k₃ : fit (some .evex) [maskSlots, regSlots, [.vvvv], T] (scalarSlots T)) :
    {x : _} → Twin (scalarSlots T) (Field.scalar m) (Encode.scalar w x)
  | .legacy .. =>
    Twins.legacy (Puts.vecReg.still rfl fun _ => Puts.vecMem.still rfl fun _ => .done) k₁
  | .vex .. => Twins.vex (Puts.vecReg.still rfl fun _ => Puts.vvvvVec.still rfl fun _ =>
    Puts.vecMem.still rfl fun _ =>
      .done) k₂
  | .evex _ _ _ x => Twins.evex (Puts.masking.still rfl fun _ => Puts.vecReg.still rfl fun _ =>
      Puts.vvvvVec.still rfl fun _ => (last x).next x fun _ => .done) k₃

theorem maskOperands {x} (last : ∀ a, Twin T m (w a))
    (k : fit none [[.length], maskSlots, regSlots, [.vvvv], T] (packedSlots T)) :
    Twin (packedSlots T) (Field.maskOperands m) (Encode.maskOperands w x) :=
  Twins.to (length.next .v128 fun _ => Puts.mergeMask.still rfl fun _ =>
    Puts.maskReg.still rfl fun _ =>
    Puts.vvvvVec.still rfl fun _ => (last _).next x.right fun _ => .done) k

def shortForm : VecForm α → VecForm α
  | .legacy => .legacy
  | .vex _ => .vex .v128
  | .evex _ k => .evex .v128 k

def shortened : VecDest → VecDest
  | .reg f dst src => .reg (shortForm f) dst src
  | .mem f dst src => .mem (shortForm f) dst src

theorem convertToHalves_plain {x r} :
    Twin (.rounding :: .imm :: unarySlots rmSlots) Decode.convertToHalves
      (join [Encode.vecDest x, Encode.imm8 (modeByte r)]) := by
  have : relax (join [Encode.vecDest x, Encode.imm8 (modeByte r)]) =
      join [Encode.vecDest (shortened x), Encode.imm8 (modeByte r)] := by
    rcases x with ⟨_ | _ | ⟨_, _ | _ | _⟩⟩ | ⟨_ | _ | _, ⟨_, _, _, _ | _ | _⟩⟩ <;> rfl
  exact .other (this ▸ Puts.convertToHalves_plain)
theorem convertToHalves_sae {k dst src r} :
    Twin (.rounding :: .imm :: unarySlots inRmSlots) Decode.convertToHalves
      (join [Encode.sae .sae, Encode.encoding .evex, Encode.length .v512, Encode.masking k,
        Encode.vecRm dst, Encode.vecReg src, Encode.imm8 (modeByte r)]) := by
  have : Puts (.rounding :: .imm :: unarySlots inRmSlots) Decode.convertToHalves
      (.vcvtps2ph (.reg (.evex .v128 k) dst src) r) _ :=
    Steps.to ((Puts.sae (r := .mxcsr)).over <| Puts.registerDest.next Puts.mode) (by rfl)
  cases k <;> exact .other this

end Twin
end X86.Encode
