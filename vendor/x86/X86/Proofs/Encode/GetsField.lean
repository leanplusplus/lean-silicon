-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsBase

/-! What the readers of several fields yield. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α β : Type} {sz : Size} {w : Seen} {T U : Slots}
variable {b : Bool}

def rightSlots (imm : Bool) : Slots := if imm then immSlots else regSlots
def nddSlots : Slots := [.nd, .vvvv, .lock]
def lastSlots (broadcast : Bool) : Slots :=
  rmSlots ++ if broadcast then [.rounding, .static, .broadcast] else [.rounding, .static]
def laneSlots (broadcast : Bool) : Slots := [.reg, .vvvv, .mask, .zeroing] ++ lastSlots broadcast
def vectorSlots (broadcast : Bool) : Slots := .length :: laneSlots broadcast
def formSlots : Slots := [.length, .modrm, .mask, .zeroing]
def shiftSlots : Slots := [.length, .vvvv, .mask, .zeroing] ++ lastSlots true

namespace Undoes

theorem possible {m : DecodeM α} {write R} (h : Undoes w T m write)
    (k : ∀ a, (write a).needs.any Need.never = false → R a (write a)) : Gets w T m R :=
  ⟨fun p a => (h.gets.out p a).mono fun _ _ ⟨_, n, rfl, l, ok, x⟩ =>
    ⟨_, n, k _ (List.any_eq_false.2 fun c m => by
      have := ok.needs c m
      cases c <;> first | exact Bool.false_ne_true | cases this), l, ok, x⟩⟩

theorem modeByte : Undoes w immSlots Field.imm8 fun b => Encode.imm8 (modeByte (Field.modeIn b)) :=
  ⟨.anyByte _ fun _ => rfl⟩

theorem rm : Undoes w rmSlots (Field.rm (sz := sz)) Encode.rm :=
  ⟨.isRegister (fun _ => .map rmReg.gets) (.map mem.gets) rfl⟩
theorem rmSource : Undoes w rmSlots (Field.rmSource (sz := sz)) Encode.rmSource :=
  ⟨.isRegister (fun _ => .map rmReg.gets) (.map mem.gets) rfl⟩
theorem exchanged : Undoes w rmSlots (Decode.exchanged (sz := sz)) Encode.exchanged :=
  ⟨.isRegister (fun _ => rm.gets) (.consume rm.gets) rfl⟩
theorem mmxMem : Undoes w rmSlots Field.mmxMem Encode.mmxMem :=
  ⟨.isRegister (fun r => .map (threeBits r).gets) (.map mem.gets) rfl⟩
theorem regMem16 : Undoes w (sizeSlots ++ rmSlots) Field.regMem16 Encode.regMem16 :=
  ⟨.isRegister (fun r => .step opSize (fun _ => .step (knownGpr r) (fun _ => .pure rfl) rfl) rfl)
    (.map mem.gets) rfl⟩
theorem rmwDest : Undoes w (.lock :: rmSlots) (Field.rmwDest (sz := sz)) Encode.rmwDest :=
  ⟨.isRegister (fun _ => .map rmReg.gets) (.step lock (fun _ => .step mem (fun _ => .pure rfl) rfl)
    rfl) rfl⟩
theorem moffs : Undoes w [.addr, .seg, .imm, .immFirst] DecodeM.moffs Encode.moffs :=
  ⟨.widen (.step addressSize (fun s => .step dataSeg
    (fun _ => .step (offset (by cases s <;> decide)) (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
theorem regSource : Undoes w (rightSlots false) (Field.regSource (sz := sz)) Encode.regSource :=
  ⟨.map reg.gets⟩
theorem fullImm : Undoes w (rightSlots true) (Field.fullImm (sz := sz)) Encode.fullImm :=
  ⟨.map imm.gets⟩
theorem byteImm : Undoes w (rightSlots true) (Field.byteImm (sz := sz)) Encode.byteImm :=
  ⟨.map signedImm8.gets⟩
theorem bitIndex : Undoes w (rightSlots true) (Decode.bitIndex (sz := sz)) Encode.bitIndex :=
  ⟨.map (.map (widened (by cases sz <;> decide)).gets)⟩
theorem rowInImm : Undoes w (rightSlots true) Decode.rowInImm Encode.rowInImm :=
  ⟨.map (.map (widened (by decide)).gets)⟩
theorem rmOperands {m write} (h : Undoes w (rightSlots b) m write) :
    Undoes w (seq rmSlots (rightSlots b)) (Field.rmOperands (sz := sz) m)
      (Encode.rmOperands write) := by
  cases b <;> exact ⟨.isRegister
    (fun _ => .step rmReg (fun _ => .step h (fun | .reg _ | .imm _ => .pure rfl) rfl) rfl)
    (.step mem (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl⟩
theorem rmwOperands {m write} (h : Undoes w (rightSlots b) m write) :
    Undoes w (.lock :: seq rmSlots (rightSlots b)) (Field.rmwOperands (sz := sz) m)
      (Encode.rmwOperands write) := by
  cases b <;> exact ⟨.widen (.step (U := [.lock]) (rmOperands h) (fun
    | .reg .. => .widen (.pure rfl) rfl
    | .mem .. => .widen (.step lock (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
theorem ndd {m : DecodeM α} {write} (h : Undoes w T m write)
    (k : widens none T (nddSlots ++ rmSlots)) :
    Undoes w (nddSlots ++ rmSlots) (Field.ndd (sz := sz) m) (Encode.ndd write) :=
  ⟨.ifNd (fun g => .widen (.add g (.step vvvvGpr (fun _ => .step rm (fun _ => .pure rfl) rfl) rfl)
    rfl) rfl) (.widen (.map h.gets) k)⟩
theorem gprDest : Undoes w [.nd, .vvvv, .reg, .modrm] Field.gprDest Encode.gprDest :=
  ⟨.ifNd (fun g => .widen (.add g (.step vvvvGpr (fun _ => .step regGpr (fun _ => .pure rfl) rfl)
    rfl) rfl) rfl) (.widen (.map regGpr.gets) rfl)⟩
theorem vecMem : Undoes w (lastSlots false) Field.vecMem Encode.vecMem :=
  ⟨.isRegister (fun _ => .map vecRm.gets) (.map mem.gets) rfl⟩
theorem gprMem : Undoes w (lastSlots false) Field.gprMem Encode.gprMem :=
  ⟨.isRegister (fun _ => vectorGpr.possible fun
    | .reg _, _ | .anyRsp, _ => rfl
    | .mem _, n => nomatch n) (.map mem.gets) rfl⟩
theorem vecSource : Undoes w (lastSlots true) Field.vecSource Encode.vecSource :=
  ⟨.isRegister (fun _ => .map vecRm.gets) (.memOrBroadcast (fun _ => rfl) fun _ => rfl) rfl⟩
theorem floatSource {m write} (h : Undoes w roundSlots m write) :
    Undoes w (lastSlots true) (Field.floatSource m) (Encode.floatSource write) :=
  ⟨.isRegister (fun _ => .step h (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl)
    (.memOrBroadcast (fun _ => rfl) fun _ => rfl) rfl⟩
theorem floatScalar {m write} (h : Undoes w roundSlots m write) :
    Undoes w (lastSlots false) (Field.floatScalar m) (Encode.floatScalar write) :=
  ⟨.isRegister (fun _ => .step h (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) (.map
    mem.gets) rfl⟩
theorem scalarSource {m write} (h : Undoes w roundSlots m write) :
    Undoes w (lastSlots false) (Field.scalarSource m) (Encode.scalarSource write) :=
  ⟨.byEncoding (.step vecMem (fun _ => .pure rfl) rfl) (.step vecMem (fun _ => .pure rfl) rfl)
    (.step (floatScalar h) (fun _ => .pure rfl) rfl) rfl⟩
theorem form {m : DecodeM α} {write} (h : Undoes w T m write) (k : widens none T maskSlots) :
    Undoes w formSlots (Field.form m) (Encode.form write) :=
  ⟨.byEncoding (.pure rfl) (.step vexLength (fun _ => .pure rfl) rfl) (.step length (fun _ => .step
    ⟨h.gets.widen k⟩ (fun _ => .pure rfl) rfl) rfl) rfl⟩
theorem form_invalid :
    Undoes w formSlots (Field.form (α := α) DecodeM.invalid) (Encode.form Encode.invalid) :=
  form (T := maskSlots) invalid rfl
theorem scalarForm {m : DecodeM α} {write} (h : Undoes w T m write) (k : widens none T maskSlots) :
    Undoes w maskSlots (Decode.scalarForm m) (Encode.scalarForm write) :=
  ⟨.byEncoding (.pure rfl) (.pure rfl) (.step ⟨h.gets.widen k⟩ (fun _ => .pure rfl) rfl) rfl⟩
theorem unary {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
    Undoes w (vectorSlots b) (Field.unary m) (Encode.unary write) := by
  cases b <;> exact ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) (.step vexLength (fun _ => .step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step vecReg (fun _ => .step h (fun _
    => .pure rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem unary_invalid : Undoes w (vectorSlots false)
    (Field.unary (α := α) DecodeM.invalid) (Encode.unary Encode.invalid) :=
  unary invalid
theorem packed {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
    Undoes w (vectorSlots b) (Field.packed m) (Encode.packed write) := by
  cases b <;> exact ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) (.step vexLength (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecMem
    (fun _ => .pure rfl) rfl) rfl) rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step
    vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl)
    rfl⟩
theorem packed_invalid : Undoes w (vectorSlots false)
    (Field.packed (α := α) DecodeM.invalid) (Encode.packed Encode.invalid) :=
  packed invalid
theorem unmasked : Undoes w (vectorSlots false) Field.unmasked Encode.unmasked :=
  ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) (.step vexLength
    (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecMem (fun _ => .pure rfl) rfl)
    rfl) rfl) rfl) (.step length (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step
    vecMem (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem scalar {m : DecodeM α} {write} (h : Undoes w (lastSlots false) m write) :
    Undoes w (laneSlots false) (Field.scalar m) (Encode.scalar write) :=
  ⟨.byEncoding (.step vecReg (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) (.step vecReg
    (fun _ => .step vvvvVec (fun _ => .step vecMem (fun _ => .pure rfl) rfl) rfl) rfl) (.step
    masking (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl)
    rfl) rfl) rfl) rfl) rfl⟩
theorem scalar_invalid : Undoes w (laneSlots false)
    (Field.scalar (α := α) DecodeM.invalid) (Encode.scalar Encode.invalid) :=
  scalar invalid
theorem maskOperands {m : DecodeM α} {write} (h : Undoes w (lastSlots b) m write) :
    Undoes w (vectorSlots b) (Field.maskOperands m) (Encode.maskOperands write) := by
  cases b <;> exact ⟨.widen (.step length (fun _ => .step mergeMask (fun _ => .step maskReg (fun _
    => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem mergeInto {m : DecodeM α} {write} (h : Undoes w (lastSlots false) m write) :
    Undoes w (laneSlots false) (Field.mergeInto m) (Encode.mergeInto write) :=
  ⟨.byEncoding (.step vecReg (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) (.step vecReg (fun _
    => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) (.step pure (fun _ =>
    .step vecReg (fun _ => .step vvvvVec (fun _ => .step h (fun _ => .pure rfl) rfl) rfl) rfl) rfl)
    rfl⟩
theorem orMmx {m : DecodeM α} {write} (h : Undoes w (vectorSlots b) m write) :
    Undoes w (.split :: vectorSlots b) (Field.orMmx m) (Encode.orMmx write) := by
  cases b <;> exact ⟨.ifMmx (.step mmxReg (fun _ => .step mmxMem (fun _ => .pure rfl) rfl) rfl)
    (.widen (.step h (fun _ => .pure rfl) rfl) rfl) rfl⟩
theorem vecDest : Undoes w (vectorSlots false) Field.vecDest Encode.vecDest :=
  ⟨.isRegister (fun _ => .step (form masking rfl) (fun _ => .step vecRm (fun _ => .step vecReg (fun
    _ => .pure rfl) rfl) rfl) rfl) (.step (form mergeMask rfl) (fun _ => .step mem (fun _ => .step
    vecReg (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩
theorem merged_load : Undoes w ([.reg, .vvvv, .mask, .zeroing] ++ inRmSlots)
    (Field.merged Field.masking Field.vecReg Field.vecRm)
    (Encode.merged Encode.masking Encode.vecReg Encode.vecRm) :=
  ⟨.byEncoding (.step vecReg (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) (.step vecReg
    (fun _ => .step vvvvVec (fun _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) rfl) (.step
    masking (fun _ => .step vecReg (fun _ => .step vvvvVec (fun _ => .step vecRm (fun _ => .pure
    rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem merged_store : Undoes w ([.reg, .vvvv, .mask, .zeroing] ++ inRmSlots)
    (Field.merged Field.masking Field.vecRm Field.vecReg)
    (Encode.merged Encode.masking Encode.vecRm Encode.vecReg) :=
  ⟨.byEncoding (.step vecRm (fun _ => .step vecReg (fun _ => .pure rfl) rfl) rfl) (.step vecRm (fun
    _ => .step vvvvVec (fun _ => .step vecReg (fun _ => .pure rfl) rfl) rfl) rfl) (.step masking
    (fun _ => .step vecRm (fun _ => .step vvvvVec (fun _ => .step vecReg (fun _ => .pure rfl) rfl)
    rfl) rfl) rfl) rfl⟩
theorem shifted : Undoes w (.split :: shiftSlots) Decode.shifted Encode.shifted :=
  ⟨.ifMmx (.step mmxRm (fun _ => .pure rfl) rfl) (.byEncoding (.step vecRm (fun _ => .pure rfl)
    rfl) (.step vexLength (fun _ => .step vvvvVec (fun _ => .step vecRm (fun _ => .pure rfl) rfl)
    rfl) rfl) (.step length (fun _ => .step masking (fun _ => .step vvvvVec (fun _ => .step
    vecSource (fun _ => .pure rfl) rfl) rfl) rfl) rfl) rfl) rfl⟩
theorem shiftedUnmasked : Undoes w shiftSlots Decode.shiftedUnmasked Encode.shiftedUnmasked :=
  ⟨.byEncoding (.step vecRm (fun _ => .pure rfl) rfl) (.step vexLength (fun _ => .step vvvvVec (fun
    _ => .step vecRm (fun _ => .pure rfl) rfl) rfl) rfl) (.step length (fun _ => .step vvvvVec (fun
    _ => .step vecSource (fun _ => .pure rfl) rfl) rfl) rfl) rfl⟩

end Undoes

namespace Gets

theorem anyKind {k : Bool → DecodeM α} {R} (h : ∀ b, Gets w T (k b) R) (e : T.contains .modrm) :
    Gets w T (DecodeM.isRegister >>= k) R :=
  ⟨fun p a => .bind (.map (.peek (a.modrm e) ((h _).out p a)))⟩

theorem fromGprRounding {z p} {k : Rounding → DecodeM α} {R}
    (a : ∀ x, Gives w roundSlots (Encode.fromGprRounding z p (.static x)) 0 →
      Gets w T (k (.static x)) R) (b : Gets w T (k .mxcsr) R) (e : T.contains .modrm) :
    Gets w T (Decode.fromGprRounding z p >>= k) R := by
  cases z <;> cases p <;>
    first | exact ifRounds (fun r x => a x (.rounding r)) b e | exact ifRounds (fun _ _ => b) b e

theorem rmSource {R} (a : ∀ r, R (.reg r) (Encode.rmSource (.reg r)))
    (b : ∀ x, R (.mem x) (Encode.rmSource (sz := sz) (.mem x))) :
    Gets w rmSlots (Field.rmSource (sz := sz)) R :=
  isRegister (fun _ => map (undoes .rmReg a)) (map (undoes .mem b)) rfl
theorem farConstant {R} (k : ∀ s x, R (.imm s x) (Encode.farConstant (.imm s x))) :
    Gets w immSlots (Decode.farConstant sz) R :=
  .widen (.step .unsigned (fun _ => .step .unsigned (fun _ => .pure (k ..)) rfl) rfl) rfl
theorem ignoringOperand_register {x : α} {R} (k : R x anyRegister) :
    Gets w (.loose :: inRmSlots) (Field.ignoringOperand x) R :=
  map (g := fun _ => x) (skipOperand_register k)
theorem ignoringOperand_memory {x : α} {R} (k : R x anyMemory) :
    Gets w (.loose :: memSlots) (Field.ignoringOperand x) R :=
  map (g := fun _ => x) (skipOperand_memory k)
theorem nddOperands_reg {x : Reg sz} {y R}
    (a : R (.inPlace (.reg x y)) (nddOperands (.inPlace (.reg x y))))
    (b : ∀ g, R (.into g (.reg x y)) (nddOperands (.into g (.reg x y)))) :
    Gets w nddSlots (Field.nddOperands (.reg x y)) R :=
  ifNd (fun g => .widen (.add g (.step .vvvvGpr (fun _ => .pure (b _)) rfl) rfl) rfl) (.widen
    (.pure a) rfl)
theorem nddOperands_mem {x} {y : RegImm sz} {R}
    (a : ∀ l, R (.inPlace (.mem l x y)) (nddOperands (.inPlace (.mem l x y))))
    (b : ∀ g, R (.into g (.mem x y)) (nddOperands (.into g (.mem x y)))) :
    Gets w nddSlots (Field.nddOperands (.mem x y)) R :=
  ifNd (fun g => .widen (.add g (.step .vvvvGpr (fun _ => .pure (b _)) rfl) rfl) rfl) (.widen (.map
    (.map (.undoes .lock a))) rfl)
theorem movbeStore {s R}
    (a : ∀ r g, R (.movbeLoad s g (.reg (.low r))) (join [regGpr r, rmGpr g]))
    (b : ∀ r x, R (.movbeStore s x r) (join [regGpr r, mem x])) :
    Gets w (.reg :: rmSlots) (Decode.movbeStore s) R :=
  .widen (.step .regGpr (fun _ => .isRegister (V := rmSlots) (fun e => .step (.knownGpr e) (fun _
    => .pure (a ..)) rfl) (.step .mem (fun _ => .pure (b ..)) rfl) rfl) rfl) rfl
theorem promotedMove {c s R}
    (a : ∀ r x, R (.cfcmovcc c s (.toReg r x)) (join [regGpr r, rm x]))
    (b : ∀ r g, R (.cfcmovcc c s (.toReg g (.reg (.low r)))) (join [regGpr r, nf, rmGpr g]))
    (d : ∀ r x, R (.cfcmovcc c s (.toMem x r)) (join [regGpr r, nf, mem x]))
    (e : ∀ r g x, R (.cmovcc c s (.into g r) x) (join [regGpr r, nd, vvvvGpr g, rm x]))
    (f : ∀ r g x, R (.cfcmovcc c s (.select g r x)) (join [regGpr r, nd, nf, vvvvGpr g, rm x])) :
    Gets w ([.reg, .nd, .mask, .vvvv] ++ rmSlots) (Decode.promotedMove c s) R :=
  .widen (.step (U := [.nd, .mask, .vvvv] ++ rmSlots) .regGpr (fun _ => .ifNd (fun x => .ifNf (fun
    y => .widen (.add x (.add y (.step .vvvvGpr (fun _ => .step .rm (fun _ => .pure (f ..)) rfl)
    rfl) rfl) rfl) rfl) (.widen (.add x (.step .vvvvGpr (fun _ => .step .rm (fun _ => .pure (e ..))
    rfl) rfl) rfl) rfl)) (.ifNf (fun y => .widen (.add y (.map (.isRegister (V := rmSlots) (fun r
    => .step (.knownGpr r) (fun _ => .pure (b ..)) rfl) (.step .mem (fun _ => .pure (d ..)) rfl)
    rfl)) rfl) rfl) (.widen (.step .rm (fun _ => .pure (a ..)) rfl) rfl))) rfl) rfl
theorem registerPair {R} (k : ∀ a b, R (a, b) (Encode.registerPair a b)) :
    Gets w ([.nd, .vvvv, .loose] ++ inRmSlots) Decode.registerPair R :=
  consume (.widen (.step .vvvvGpr (fun x => .step .rmGpr (fun y => .head fun _ => .require fun e =>
    have e := Bool.and_eq_true_iff.1 (Bool.and_assoc .. ▸ e); .give (by have := k x y; rwa
    [Encode.registerPair, e.2] at this) (.ndBit e.1) rfl) rfl) rfl) rfl)
theorem setOrSetzu {R} (a : ∀ c g, R (.setzucc c g) (join [nd, Encode.cond c, rmGpr g]))
    (b : ∀ c x, R (.setcc c x) (join [Encode.cond c, rm x])) :
    Gets w ([.nd, .low, .low16] ++ rmSlots) Decode.setOrSetzu R :=
  ifNd (fun g => .isRegister (fun r => .add g (.step .cond (fun _ => .step (.knownGpr r) (fun _ =>
    .pure (a ..)) rfl) rfl) rfl) (.step .cond (fun _ => .step .rm (fun _ => .pure (b ..)) rfl) rfl)
    rfl) (.anyKind (fun _ => .widen (.step .cond (fun _ => .step .rm (fun _ => .pure (b ..)) rfl)
    rfl) rfl) rfl)

section
variable {m : (sz : Size) → DecodeM (Bits sz.bits)} {R : Arithmetic → Operands → Prop}

theorem multiply {s : Size16Up} {write} (h : Undoes w immSlots (m s.size) write)
    (b : ∀ g x v e, R (.imulImm s g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (do
      return .imulImm s (← Field.regGpr) (← Field.rm) (← m s.size) (← Field.flagEffect)) R :=
  .widen (.step .regGpr (fun _ => .step .rm (fun _ => .step h (fun _ => .step .flagEffect (fun _ =>
    .pure (b ..)) rfl) rfl) rfl) rfl) rfl

theorem multiplyBy_b16 {write} (h : Undoes w immSlots (m .b16) write)
    (a : ∀ g x v e, R (.imulzu g x v e) (join [nd, regGpr g, rm x, write v, flagEffect e]))
    (b : ∀ g x v e, R (.imulImm .b16 g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (multiplyBy m .b16) R :=
  ifNd (fun g => .widen (.add g (.step .regGpr (fun _ => .step .rm (fun _ => .step h (fun _ =>
    .step .flagEffect (fun _ => .pure (a ..)) rfl) rfl) rfl) rfl) rfl) rfl) (multiply h b)
theorem multiplyBy_b32 {write} (h : Undoes w immSlots (m .b32) write)
    (b : ∀ g x v e, R (.imulImm .b32 g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (multiplyBy m .b32) R :=
  ifNd (fun _ => multiply h b) (multiply h b)
theorem multiplyBy_b64 {write} (h : Undoes w immSlots (m .b64) write)
    (b : ∀ g x v e, R (.imulImm .b64 g x v e) (join [regGpr g, rm x, write v, flagEffect e])) :
    Gets w ([.nd, .reg, .mask, .imm] ++ rmSlots) (multiplyBy m .b64) R :=
  ifNd (fun _ => multiply h b) (multiply h b)

end

theorem gprToMask {R} (k : ∀ x g, R (.fromGpr x g) (join [maskReg x, rmGpr g])) :
    Gets w (.reg :: inRmSlots) Decode.gprToMask R :=
  .widen (.step .maskReg (fun _ => .step .checkedGpr (fun _ => .pure (k ..)) rfl) rfl) rfl
theorem intoMask {R} (a : ∀ x y, R (.copy x y) (join [maskReg x, maskRm y]))
    (b : ∀ x y, R (.fromMem x y) (join [maskReg x, mem y])) :
    Gets w (.reg :: rmSlots) Decode.intoMask R :=
  .widen (.step .maskReg (fun _ => .isRegister (V := rmSlots) (fun _ => .step .maskRm (fun _ =>
    .pure (a ..)) rfl) (.step .mem (fun _ => .pure (b ..)) rfl) rfl) rfl) rfl
theorem convertFromGpr {s p R}
    (a : ∀ z x, R (.fromGpr s z p x) (join [opSize32or64 z, mergeInto gprMem x]))
    (b : ∀ z mode x y g, R (.fromGprStatic s z p mode x y g) (join [opSize32or64 z,
      Encode.fromGprRounding z p (.static mode), vecReg x, vvvvVec y, vectorGpr g])) :
    Gets w (.w :: laneSlots false) (Decode.convertFromGpr s p) R :=
  step (U := laneSlots false) .opSize32or64 (fun _ => fromGprRounding (fun _ g => .widen (.add g
    (.step .vecReg (fun _ => .step .vvvvVec (fun _ => .step .vectorGpr (fun _ => .pure (b ..)) rfl)
    rfl) rfl) rfl) rfl) (.widen (.step (.mergeInto .gprMem) (fun _ => .pure (a ..)) rfl) rfl) rfl)
    rfl
theorem convertToHalves {R}
    (a : ∀ x mode, R (.vcvtps2ph x mode) (join [vecDest x, imm8 (modeByte mode)]))
    (b : ∀ k x y mode, R (.vcvtps2phSae k x y mode) (join [sae .sae, encoding .evex, length .v512,
      masking k, vecRm x, vecReg y, imm8 (modeByte mode)])) :
    Gets w (.imm :: vectorSlots false) Decode.convertToHalves R :=
  ifRounds (fun r _ => .widen (.add (.rounding (x := .sae) r) (.add (.need (c := .encoding .evex)
    (evex_of (.inr (.inr r.1))) rfl) (.add (.longest r) (.step .masking (fun _ => .step .vecRm (fun
    _ => .step .vecReg (fun _ => .step .modeByte (fun _ => .pure (b ..)) rfl) rfl) rfl) rfl) rfl)
    rfl) rfl) rfl) (.widen (.step .vecDest (fun _ => .step .modeByte (fun _ => .pure (a ..)) rfl)
    rfl) rfl) rfl

end Gets
end X86.Encode
