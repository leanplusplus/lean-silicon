-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsOperand
public import X86.Proofs.Encode.PutsConstant

/-! Readers of general-purpose operands, built from the rules. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size} {T : Slots} {o : Operands}

namespace Puts

theorem opSize16or32 : {s : _} → Puts sizeSlots Field.opSize16or32 s (Encode.opSize16or32 s)
  | .b16 => (opSize (s := .b16)).map
  | .b32 => (opSize (s := .b32)).map

theorem x87Layout : {s : _} → Puts sizeSlots Decode.x87Layout s (Encode.x87Layout s)
  | .b16 => (opSize (s := .b16)).map
  | .b32 => (opSize (s := .b32)).map

theorem portSize : {s : _} → Puts [.size, .w, .low, .low2] Decode.portSize s (Encode.portSize s)
  | .b8 => (opSizeOrByte (sz := .b8)).map
  | .b16 => (opSizeOrByte (sz := .b16)).map
  | .b32 => (opSizeOrByte (sz := .b32)).map

theorem moffs : {a : _} → Puts (.addr :: .seg :: immSlots) DecodeM.moffs a (Encode.moffs a)
  | ⟨_, .regs none none, _, s⟩ =>
    Steps.to (addressSize.next <| dataSeg.next <|
      (offset (by cases s <;> simp [Width])).next .done) (by rfl)
  | ⟨_, .regs none (some _), _, _⟩ | ⟨_, .regs (some _) _, _, _⟩ | ⟨_, .rip, _, _⟩ => impossible rfl

theorem narrowed {n bits} {v : Bits n} {g : Bits n → α} (k : bits % 8 == 0 && bits ≤ᵇ 64) :
    Puts immSlots (do return g (Bits.zext n (← Field.unsigned bits))) (g v) (narrowed bits v) :=
  Steps.to ((unsigned k).next <| .doneIf fun e => congrArg g (eq_of_beq e)) (by rfl)

theorem ignoringOperand_register {x : α} : Puts inRmSlots (Field.ignoringOperand x) x anyRegister :=
  skipOperand_register.map (g := fun _ => x)
theorem ignoringOperand_at {x : α} {y} : Puts memSlots (Field.ignoringOperand x) x (memoryAt y) :=
  skipOperand_at.map (g := fun _ => x)
theorem ignoringOperand_memory {x : α} : Puts memSlots (Field.ignoringOperand x) x anyMemory :=
  skipOperand_memory.map (g := fun _ => x)

theorem rm : {x : RegMem sz} → Puts rmSlots Field.rm x (Encode.rm x)
  | .reg _ => rmReg.map.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl

theorem rmSource : {x : RegMemImm sz} → Puts rmSlots Field.rmSource x (Encode.rmSource x)
  | .reg _ => rmReg.map.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl
  | .imm _ => impossible rfl

theorem regMem16 : {x : _} → Puts (.size :: .w :: rmSlots) Field.regMem16 x (Encode.regMem16 x)
  | .reg .. => Steps.ifReg (opSize.next <| rmGpr.next .done) (by rfl)
  | .mem _ => mem.map.one.ifMem rfl

theorem _root_.X86.Encode.Twin.regMem16 :
    {x : _} → Twin (.size :: .w :: rmSlots) Field.regMem16 (Encode.regMem16 x)
  | .reg s _ => Twins.ifReg (Twin.opSize.next s fun _ => rmGpr.still rfl fun _ => .done) (by rfl)
  | .mem _ => (Twin.same mem.map rfl).one.ifMem rfl

theorem gprMem : {x : _} → Puts rmSlots Field.gprMem x (Encode.gprMem x)
  | .reg _ | .anyRsp => vectorGpr.one.ifReg rfl
  | .mem _ => mem.map.one.ifMem rfl

theorem regSource : {x : RegImm sz} → Puts regSlots Field.regSource x (Encode.regSource x)
  | .reg _ => reg.map
  | .imm _ => impossible rfl

theorem immSource {m w} (last : ∀ a, Puts immSlots m a (w a)) :
    {x : RegImm sz} → Puts immSlots (Field.immSource m) x (Encode.immSource w x)
  | .reg _ => impossible rfl
  | .imm v => (last v).map

theorem fullImm {x : RegImm sz} : Puts immSlots Field.fullImm x (Encode.fullImm x) :=
  immSource fun _ => imm
theorem byteImm {x : RegImm sz} : Puts immSlots Field.byteImm x (Encode.byteImm x) :=
  immSource fun _ => signedImm8
theorem bitIndex {x : RegImm sz} : Puts immSlots Decode.bitIndex x (Encode.bitIndex x) :=
  immSource fun _ => narrowed (g := id) rfl
theorem rowInImm {x} : Puts immSlots Decode.rowInImm x (Encode.rowInImm x) :=
  immSource fun _ => narrowed (g := id) rfl

theorem rmwDest : {x : RmwDest sz} → Puts (.lock :: rmSlots) Field.rmwDest x (Encode.rmwDest x)
  | .reg _ => rmReg.map.one.ifReg rfl
  | .mem .. => Steps.ifMem (lock.next <| mem.next .done) (by rfl)

theorem rmOperands {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fitReg [inRmSlots, T] (seq rmSlots T))
    (k₂ : fitMem [memSlots, T] (seq rmSlots T)) (k₃ : wellFormed (seq rmSlots T)) :
    {x : TwoOperands sz} → Puts (seq rmSlots T) (Field.rmOperands m) x (Encode.rmOperands w x)
  | .reg _ (.reg r) => Steps.ifReg (rmReg.next <| (last (.reg r)).next .done) k₁
  | .reg _ (.imm v) => Steps.ifReg (rmReg.next <| (last (.imm v)).next .done) k₁
  | .reg _ (.mem _) => impossible k₃
  | .mem _ r => Steps.ifMem (mem.next <| (last r).next .done) k₂

theorem inPlace : {x : RmwOperands sz} →
    Puts [.lock] (Field.inPlace (unlocked x)) x (Encode.inPlace x)
  | .reg .. => Steps.done.to rfl
  | .mem .. => lock.map

theorem rmwOperands {m w} {x : RmwOperands sz} (last : ∀ a, Puts T m a (w a))
    (k₁ : fitReg [inRmSlots, T] (seq rmSlots T)) (k₂ : fitMem [memSlots, T] (seq rmSlots T))
    (k₃ : wellFormed (seq rmSlots T)) (k₄ : apart (seq rmSlots T) [.lock]) :
    Puts (seq (seq rmSlots T) [.lock]) (Field.rmwOperands m) x (Encode.rmwOperands w x) :=
  (rmOperands last k₁ k₂ k₃).bind inPlace.last k₄

theorem nddOperands : {x : Ndd (RmwOperands sz) (TwoOperands sz)} →
    Puts [.nd, .vvvv, .lock] (Field.nddOperands (sources x)) x (Encode.nddOperands x)
  | .inPlace _ => Steps.to (nd_off.over inPlace.map.one) (by rfl)
  | .into .. => Steps.to (nd_on.next <| vvvvGpr.next .done) (by rfl)

theorem flagEffect : {e : _} → Puts [.mask] Field.flagEffect e (Encode.flagEffect e)
  | .set => nf_off.map
  | .keep => nf_on.map

theorem ndd {m w} (last : ∀ a, Puts T m a (w a)) (k₁ : fit none [[.nd], T] (.nd :: .vvvv :: T))
    (k₂ : fit none [[.nd], [.vvvv], rmSlots] (.nd :: .vvvv :: T)) :
    {x : Ndd α (RegMem sz)} → Puts (.nd :: .vvvv :: T) (Field.ndd m) x (Encode.ndd w x)
  | .inPlace x => Steps.to (nd_off.over (last x).map.one) k₁
  | .into .. => Steps.to (nd_on.next <| vvvvGpr.next <| rm.next .done) k₂

theorem gprDest : {x : _} → Puts (.nd :: .vvvv :: regSlots) Field.gprDest x (Encode.gprDest x)
  | .inPlace _ => Steps.to (nd_off.over regGpr.map.one) (by rfl)
  | .into .. => Steps.to (nd_on.next <| vvvvGpr.next <| regGpr.next .done) (by rfl)

theorem orReg {m} {g : Address → α} {a} (h : Puts inRmSlots m a o) :
    Puts inRmSlots (regOrMem m g) a o := h.one.ifReg rfl
theorem orMem {m} {g : Address → α} {a} : Puts memSlots (regOrMem m g) (g a) (Encode.mem a) :=
  mem.map.one.ifMem rfl

theorem movbeStore_reg {s dst src} : Puts (.reg :: inRmSlots) (Decode.movbeStore s)
    (.movbeLoad s dst (.reg (.low src))) (join [Encode.regGpr src, Encode.rmGpr dst]) :=
  Steps.to (regGpr.next (orReg rmGpr.map).last.one) (by rfl)
theorem movbeStore_mem {s dst src} : Puts (.reg :: memSlots) (Decode.movbeStore s)
    (.movbeStore s dst src) (join [Encode.regGpr src, Encode.mem dst]) :=
  Steps.to (regGpr.next orMem.last.one) (by rfl)

section
variable {c s} {dst other : Gpr}

theorem promotedMove_load {src} : Puts (.reg :: .nd :: .mask :: rmSlots) (Decode.promotedMove c s)
    (.cfcmovcc c s (.toReg dst src)) (join [Encode.regGpr dst, Encode.rm src]) :=
  Steps.to (regGpr.next <| nd_off.over <| nf_off.over <| rm.next .done) (by rfl)
theorem promotedMove_copy : Puts (.reg :: .nd :: .mask :: inRmSlots) (Decode.promotedMove c s)
    (.cfcmovcc c s (.toReg dst (.reg (.low other))))
    (join [Encode.regGpr other, nf, Encode.rmGpr dst]) :=
  Steps.to (regGpr.next <| nd_off.over <| nf_on.next <| (orReg rmGpr.map).next .done) (by rfl)
theorem promotedMove_store {a} : Puts (.reg :: .nd :: .mask :: memSlots) (Decode.promotedMove c s)
    (.cfcmovcc c s (.toMem a other)) (join [Encode.regGpr other, nf, Encode.mem a]) :=
  Steps.to (regGpr.next <| nd_off.over <| nf_on.next <| orMem.next .done) (by rfl)
theorem promotedMove_into {src} :
    Puts (.reg :: .nd :: .mask :: .vvvv :: rmSlots) (Decode.promotedMove c s)
      (.cmovcc c s (.into dst other) src)
      (join [Encode.regGpr other, nd, Encode.vvvvGpr dst, Encode.rm src]) :=
  Steps.to (regGpr.next <| nd_on.next <| nf_off.over <| vvvvGpr.next <| rm.next .done) (by rfl)
theorem promotedMove_select {src} :
    Puts (.reg :: .nd :: .mask :: .vvvv :: rmSlots) (Decode.promotedMove c s)
      (.cfcmovcc c s (.select dst other src))
      (join [Encode.regGpr other, nd, nf, Encode.vvvvGpr dst, Encode.rm src]) :=
  Steps.to (regGpr.next <| nd_on.next <| nf_on.next <| vvvvGpr.next <| rm.next .done) (by rfl)

theorem multiplyBy_plain {m src v e} (h : Puts immSlots (m s.size) v o) :
    Puts (.nd :: .reg :: .imm :: .mask :: rmSlots) (Decode.multiplyBy m s) (.imulImm s dst src v e)
      (join [Encode.regGpr dst, Encode.rm src, o, Encode.flagEffect e]) :=
  Steps.to (nd_off.over <| regGpr.next <| rm.next <| h.next <| flagEffect.next .done) (by rfl)
theorem multiplyBy_zu {m src v e} (h : Puts immSlots (m .b16) v o) :
    Puts (.nd :: .reg :: .imm :: .mask :: rmSlots) (Decode.multiplyBy m .b16) (.imulzu dst src v e)
      (join [nd, Encode.regGpr dst, Encode.rm src, o, Encode.flagEffect e]) :=
  Steps.to (nd_on.next <| regGpr.next <| rm.next <| h.next <| flagEffect.next .done) (by rfl)

theorem setOrSetzu_set {x} : Puts (.nd :: .low :: .low16 :: rmSlots) Decode.setOrSetzu (.setcc c x)
    (join [Encode.cond c, Encode.rm x]) :=
  Steps.to (nd_off.over <| .peek fun _ => cond.next <| rm.next .done) (by rfl)
theorem setOrSetzu_zu : Puts (.nd :: .low :: .low16 :: inRmSlots) Decode.setOrSetzu (.setzucc c dst)
    (join [nd, Encode.cond c, Encode.rmGpr dst]) :=
  nd_on.bind (Steps.ifReg (U := .low :: .low16 :: inRmSlots)
    (cond.next <| rmGpr.next .done) (by rfl)) rfl

end

theorem exchanged : {x : RegMem sz} → Puts rmSlots Decode.exchanged x (Encode.exchanged x)
  | .reg _ => (orReg rmReg.map).one.ifReg rfl
  | .mem _ => Steps.ifMem (consume.over orMem.one) (by rfl)

theorem farConstant : {x : FarPointer sz} →
    Puts immSlots (Decode.farConstant sz) x (Encode.farConstant x)
  | .imm .. => Steps.to ((unsigned (size_bytes sz)).next <| (unsigned rfl).next .done) (by rfl)
  | .mem _ => impossible rfl

theorem stackPos {i} : Puts inRmSlots Decode.stackPos i (Encode.stackPos i) := rmBits.map

end Puts
end X86.Encode
