/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.BitVecOps

/-!
# ARMv9 SVE / SVE2 Instruction Abstract Syntax (`Arm64.Trusted.ISA.SveSyntax`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Defines element-size vocabulary (`SveElemSize`), operation enums,
  and the `SveInstr` AST embedded into `Arm64.Instr` via `Instr.sve`. Covers ARMv9 SVE and SVE2
  vector-length / predicate / FFR control, contiguous/broadcast/interleaved memory operations,
  integer ALU / bitwise / shift / multiply-accumulate / dot-product, comparisons / moves /
  permutes / table lookups / reductions, SVE2 widening / narrowing / saturating / halving /
  bitwise-ternary DSP operations, and SVE floating-point arithmetic, FMA, conversions, compares,
  and reductions.
-/

@[expose] public section

namespace Arm64

/-- SVE vector/predicate element size (`size : BitVec 2`: `00 = B/8`, `01 = H/16`, `10 = S/32`, `11 = D/64`). -/
inductive SveElemSize where
  | B8
  | H16
  | S32
  | D64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SveElemSize

/-- Decode a 2-bit `size` field into `SveElemSize`. -/
@[inline] def ofBits (b : BitVec 2) : SveElemSize :=
  match b.toNat with
  | 0 => .B8
  | 1 => .H16
  | 2 => .S32
  | _ => .D64

/-- Encode `SveElemSize` back into its 2-bit `size` field. -/
@[inline] def toBits : SveElemSize → BitVec 2
  | .B8  => 0#2
  | .H16 => 1#2
  | .S32 => 2#2
  | .D64 => 3#2

/-- Element width in bits (`8`, `16`, `32`, or `64`). -/
@[inline] def bits : SveElemSize → Nat
  | .B8  => 8
  | .H16 => 16
  | .S32 => 32
  | .D64 => 64

/-- Element width in bytes (`1`, `2`, `4`, or `8`), also the predicate bit stride. -/
@[inline] def bytes : SveElemSize → Nat
  | .B8  => 1
  | .H16 => 2
  | .S32 => 4
  | .D64 => 8

/-- Shift exponent `log2(bytes)` (`0, 1, 2, 3`). -/
@[inline] def shift : SveElemSize → Nat
  | .B8  => 0
  | .H16 => 1
  | .S32 => 2
  | .D64 => 3

/-- Number of elements of this size in a vector of `vlBytes` bytes. -/
@[inline] def lanes (es : SveElemSize) (vlBytes : Nat) : Nat :=
  vlBytes / es.bytes

end SveElemSize

/-! ## Group A: VL / Element-Count / Predicate / While / FFR Operation Enums -/

/-- Scalar/vector count-based increment/decrement saturation mode. -/
inductive SveIncMode where
  /-- Wrapping 64-bit (`INCB`/`DECB`/...) -/
  | wrap
  /-- Signed saturating (`SQINC*`/`SQDEC*`) -/
  | sq
  /-- Unsigned saturating (`UQINC*`/`UQDEC*`) -/
  | uq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- `WHILE*` predicate comparison operator (`WHILELT`/`LE`/`LO`/`LS` + SVE2 `WHILEGT`/`GE`/`HI`/`HS`). -/
inductive SveWhileOp where
  | lt | le | lo | ls
  | ge | gt | hs | hi
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicate binary logical operation (`AND`/`BIC`/`EOR`/`ORR`/`ORN`/`NOR`/`NAND`). -/
inductive SvePredLogicOp where
  | and | bic | eor | orr | orn | nor | nand
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicate/vector permute operation (`ZIP1`/`ZIP2`/`UZP1`/`UZP2`/`TRN1`/`TRN2`). -/
inductive SvePermuteOp where
  | zip1 | zip2 | uzp1 | uzp2 | trn1 | trn2
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Group B: Memory Operation Enums -/

/-- SVE contiguous load variant (`LD1`, `LDNT1`, `LDFF1`, `LDNF1`). -/
inductive SveLoadKind where
  | normal
  | nonTemporal
  | firstFault
  | nonFault
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Group C: Integer ALU, Bitwise, Shift, MLA, & Dot Enums -/

/-- Unpredicated integer vector binary op (`ADD`/`SUB`/`SQADD`/`UQADD`/`SQSUB`/`UQSUB`). -/
inductive SveIntBinUnpredOp where
  | add | sub | sqadd | uqadd | sqsub | uqsub
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Unpredicated integer immediate op (`ADD`/`SUB`/`SUBR`/`SQADD`/`UQADD`/`SQSUB`/`UQSUB`/`SMAX`/`UMAX`/`SMIN`/`UMIN`/`MUL`). -/
inductive SveIntImmOp where
  | add | sub | subr | sqadd | uqadd | sqsub | uqsub
  | smax | umax | smin | umin | mul
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Bitwise binary op (`AND`/`ORR`/`EOR`/`BIC`). -/
inductive SveBitOp where
  | and | orr | eor | bic
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicated integer/bitwise/SVE2-halving/saturating/pairwise binary op. -/
inductive SveIntBinPredOp where
  | add | sub | subr
  | mul | smulh | umulh
  | smax | umax | smin | umin | sabd | uabd
  | sdiv | udiv | sdivr | udivr
  | and | orr | eor | bic
  -- SVE2 halving add/sub
  | shadd | uhadd | srhadd | urhadd | shsub | uhsub | shsubr | uhsubr
  -- SVE2 predicated saturating add/sub
  | sqadd | uqadd | sqsub | uqsub | sqsubr | uqsubr | suqadd | usqadd
  -- SVE2 predicated integer pairwise
  | addp | smaxp | umaxp | sminp | uminp
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicated integer/bitwise unary op (`ABS`/`NEG`/`NOT`/`CLS`/`CLZ`/`CNT`/`CNOT`/`SXT*`/`UXT*`/`RBIT`/`REV*` + SVE2 `SQABS`/`SQNEG`). -/
inductive SveIntUnaryOp where
  | abs | neg | not | cls | clz | cnt | cnot
  | sxtb | sxth | sxtw | uxtb | uxth | uxtw
  | rbit | revb | revh | revw
  | sqabs | sqneg
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicated integer multiply-accumulate op (`MLA`/`MLS`/`MAD`/`MSB`). -/
inductive SveIntMlaOp where
  | mla | mls | mad | msb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicated immediate shift op (SVE `ASR`/`LSR`/`LSL`/`ASRD` + SVE2 `SRSHR`/`URSHR`/`SQSHL`/`UQSHL`/`SQSHLU`). -/
inductive SveShiftImmPredOp where
  | asr | lsr | lsl | asrd
  | srshr | urshr | sqshl | uqshl | sqshlu
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Simple shift direction (`ASR`/`LSR`/`LSL`). -/
inductive SveShiftDir where
  | asr | lsr | lsl
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicated vector shift op (SVE `ASR`/`LSR`/`LSL`/`ASRR`/`LSRR`/`LSLR` + SVE2 saturating/rounding shift left). -/
inductive SveShiftVecPredOp where
  | asr | lsr | lsl | asrr | lsrr | lslr
  | srshl | urshl | srshlr | urshlr
  | sqshl | uqshl | sqshlr | uqshlr
  | sqrshl | uqrshl | sqrshlr | uqrshlr
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 shift-right-accumulate / shift-insert / shift-left-long immediate op. -/
inductive Sve2ShiftAccOp where
  | ssra | usra | srsra | ursra | sli | sri
  | sshllb | sshllt | ushllb | ushllt
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Group D: Compares, Moves, Permutes, Reductions -/

/-- Integer comparison condition (`EQ`/`NE`/`GT`/`GE`/`LT`/`LE`/`HI`/`HS`/`LO`/`LS`). -/
inductive SveIntCmpOp where
  | eq | ne | gt | ge | lt | le | hi | hs | lo | ls
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Horizontal integer/bitwise reduction op (`SADDV`/`UADDV`/`SMAXV`/`UMAXV`/`SMINV`/`UMINV`/`ORV`/`ANDV`/`EORV`). -/
inductive SveIntReduceOp where
  | saddv | uaddv | smaxv | umaxv | sminv | uminv | orv | andv | eorv
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Unpack vector elements (`SUNPKLO`/`SUNPKHI`/`UUNPKLO`/`UUNPKHI`). -/
inductive SveUnpkOp where
  | sunpklo | sunpkhi | uunpklo | uunpkhi
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Group E: SVE2 Widening, Narrowing, DSP, & Bitwise Ternary Enums -/

/-- SVE2 widening binary op (long, wide, interleaved long, multiply long, bitwise interleaved). -/
inductive Sve2WideBinOp where
  | saddlb | saddlt | uaddlb | uaddlt
  | ssublb | ssublt | usublb | usublt
  | sabdlb | sabdlt | uabdlb | uabdlt
  | saddwb | saddwt | uaddwb | uaddwt
  | ssubwb | ssubwt | usubwb | usubwt
  | saddlbt | ssublbt | ssubltb
  | smullb | smullt | umullb | umullt | sqdmullb | sqdmullt | pmullb | pmullt
  | eorbt | eortb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 widening / absolute-difference multiply-accumulate (3-vector, unpredicated). -/
inductive Sve2WideMlaOp where
  | smlalb | smlalt | umlalb | umlalt
  | smlslb | smlslt | umlslb | umlslt
  | sqdmlalb | sqdmlalt | sqdmlslb | sqdmlslt
  | sqdmlalbt | sqdmlslbt
  | sabalb | sabalt | uabalb | uabalt
  | saba | uaba
  | sqrdmlah | sqrdmlsh
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 unpredicated vector multiply / high-multiply op. -/
inductive Sve2MulUnpredOp where
  | mul | smulh | umulh | pmul | sqdmulh | sqrdmulh
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 indexed multiply / multiply-add / widening multiply(-add) op. -/
inductive Sve2IndexedOp where
  | mul | mla | mls
  | smullb | smullt | umullb | umullt | sqdmullb | sqdmullt
  | smlalb | smlalt | umlalb | umlalt
  | smlslb | smlslt | umlslb | umlslt
  | sqdmlalb | sqdmlalt | sqdmlslb | sqdmlslt
  | sqdmulh | sqrdmulh | sqrdmlah | sqrdmlsh
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 shift-right-narrow op (`SHRNB/T`..`UQRSHRNT`). -/
inductive Sve2ShiftNarrowOp where
  | shrnb | shrnt | rshrnb | rshrnt
  | sqshrnb | sqshrnt | sqrshrnb | sqrshrnt
  | uqshrnb | uqshrnt | uqrshrnb | uqrshrnt
  | sqshrunb | sqshrunt | sqrshrunb | sqrshrunt
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 add/subtract narrow high-part op (`ADDHNB/T`..`RSUBHNT`). -/
inductive Sve2AddSubNarrowOp where
  | addhnb | addhnt | raddhnb | raddhnt
  | subhnb | subhnt | rsubhnb | rsubhnt
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 saturating extract narrow op (`SQXTNB/T`, `UQXTNB/T`, `SQXTUNB/T`). -/
inductive Sve2ExtractNarrowOp where
  | sqxtnb | sqxtnt | uqxtnb | uqxtnt | sqxtunb | sqxtunt
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE2 bitwise ternary op (`BSL`, `BSL1N`, `BSL2N`, `NBSL`, `EOR3`, `BCAX`). -/
inductive Sve2BitTernaryOp where
  | bsl | bsl1n | bsl2n | nbsl | eor3 | bcax
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Group F: SVE Floating-Point Enums -/

/-- SVE unpredicated FP binary op (`FADD`/`FSUB`/`FMUL`). -/
inductive SveFpBinUnpredOp where
  | fadd | fsub | fmul
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE predicated FP binary op. -/
inductive SveFpBinPredOp where
  | fadd | fsub | fsubr | fmul | fdiv | fdivr
  | fmin | fmax | fminnm | fmaxnm | fabd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE predicated FP immediate binary op (1-bit immediate `#0.0`/`#0.5`/`#1.0`/`#2.0`). -/
inductive SveFpBinImmOp where
  | fadd | fsub | fsubr | fmul | fmin | fmax | fminnm | fmaxnm
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE predicated FP unary / conversion op. -/
inductive SveFpUnaryOp where
  | fabs | fneg | fsqrt
  /-- Precision conversion `FCVT` from `srcSz` to `dstSz`. -/
  | fcvt (srcSz dstSz : SveElemSize)
  /-- Integer to FP conversion (`SCVTF`/`UCVTF`): `unsigned`, `intSz`, `fpSz`. -/
  | intToFp (unsigned : Bool) (intSz fpSz : SveElemSize)
  /-- FP to integer conversion toward zero (`FCVTZS`/`FCVTZU`): `unsigned`, `fpSz`, `intSz`. -/
  | fpToInt (unsigned : Bool) (fpSz intSz : SveElemSize)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE predicated FP fused multiply-accumulate op. -/
inductive SveFpMlaOp where
  | fmla | fmls | fnmla | fnmls
  | fmad | fmsb | fnmad | fnmsb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE indexed FP multiply / FMA op (`FMUL`/`FMLA`/`FMLS`). -/
inductive SveFpIdxOp where
  | fmul | fmla | fmls
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE FP comparison condition (`EQ`/`NE`/`GT`/`GE`/`LT`/`LE`/`UO`). -/
inductive SveFpCmpOp where
  | eq | ne | gt | ge | lt | le | uo
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SVE FP reduction op (`FADDV`/`FMINV`/`FMAXV`/`FMINNMV`/`FMAXNMV`). -/
inductive SveFpReduceOp where
  | faddv | fminv | fmaxv | fminnmv | fmaxnmv
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Unified SVE / SVE2 Instruction AST (`SveInstr`) -/

/-- ARMv9 SVE and SVE2 instruction AST (`op0 = 0b0010` encoding space).
    Register conventions follow official ARM A64 XML:
    - `zd, zn, zm, za, zt : BitVec 5` denote scalable vector registers `Z0..Z31`.
    - `pd, pn, pm, pt : BitVec 4` denote predicate registers `P0..P15`.
    - `pg : BitVec 3` denotes a governing predicate register `P0..P7`.
    - `rd`/`rn` of `addvl`/`addpl` (`<Xd|SP>`, `<Xn|SP>`), load/store base `rn`, and the scalar
      source `rn` of `dupGpr`/`cpyGpr` (`<R><n|SP>`) treat `31#5` as `SP`; all other GPR fields
      (`rd`, `rn`, `rm`) treat `31#5` as `XZR`. -/
inductive SveInstr where
  -- Group A: VL, Element-Count, Predicates, While, FFR
  | rdvl (rd : BitVec 5) (imm6 : BitVec 6)
  | addvl (rd rn : BitVec 5) (imm6 : BitVec 6)
  | addpl (rd rn : BitVec 5) (imm6 : BitVec 6)
  | cntElem (es : SveElemSize) (rd : BitVec 5) (pat : BitVec 5) (imm4 : BitVec 4)
  | incDecScalar (es : SveElemSize) (mode : SveIncMode) (isDec is32 : Bool)
      (rdn : BitVec 5) (pat : BitVec 5) (imm4 : BitVec 4)
  | incDecVec (es : SveElemSize) (mode : SveIncMode) (isDec : Bool)
      (zdn : BitVec 5) (pat : BitVec 5) (imm4 : BitVec 4)
  | cntp (es : SveElemSize) (pg pn : BitVec 4) (rd : BitVec 5)
  | incDecPScalar (es : SveElemSize) (mode : SveIncMode) (isDec is32 : Bool)
      (pm : BitVec 4) (rdn : BitVec 5)
  | incDecPVec (es : SveElemSize) (mode : SveIncMode) (isDec : Bool)
      (pm : BitVec 4) (zdn : BitVec 5)
  | ptrue (es : SveElemSize) (setFlags : Bool) (pat : BitVec 5) (pd : BitVec 4)
  | pfalse (pd : BitVec 4)
  | ptest (pg pn : BitVec 4)
  | whileCmp (es : SveElemSize) (op : SveWhileOp) (is64 : Bool)
      (rn rm : BitVec 5) (pd : BitVec 4)
  | cterm (is64 isNe : Bool) (rn rm : BitVec 5)
  | predLogic (op : SvePredLogicOp) (setFlags zeroing : Bool)
      (pg pn pm pd : BitVec 4)
  | predSel (pg pn pm pd : BitVec 4)
  | predUnpk (high : Bool) (pn pd : BitVec 4)
  | predRev (es : SveElemSize) (pn pd : BitVec 4)
  | predPermute (es : SveElemSize) (op : SvePermuteOp) (pn pm pd : BitVec 4)
  | pfirst (pg pdn : BitVec 4)
  | pnext (es : SveElemSize) (pg pdn : BitVec 4)
  | predBrk (before setFlags merging : Bool) (pg pn pd : BitVec 4)
  | predBrkp (before setFlags : Bool) (pg pn pm pd : BitVec 4)
  | predBrkn (setFlags : Bool) (pg pn pdm : BitVec 4)
  | setffr
  | wrffr (pn : BitVec 4)
  | rdffr (pred : Option (BitVec 4)) (setFlags : Bool) (pd : BitVec 4)

  -- Group B: Memory (Spill/Fill, Contiguous, Broadcast, Multi-Structure, Prefetch)
  | ldrZ (zt rn : BitVec 5) (imm9 : BitVec 9)
  | strZ (zt rn : BitVec 5) (imm9 : BitVec 9)
  | ldrP (pt : BitVec 4) (rn : BitVec 5) (imm9 : BitVec 9)
  | strP (pt : BitVec 4) (rn : BitVec 5) (imm9 : BitVec 9)
  | ld1Imm (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
      (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4)
  | ld1Reg (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
      (pg : BitVec 3) (rn rm zt : BitVec 5)
  | st1Imm (nonTemporal : Bool) (es msz : SveElemSize)
      (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4)
  | st1Reg (nonTemporal : Bool) (es msz : SveElemSize)
      (pg : BitVec 3) (rn rm zt : BitVec 5)
  | ld1r (es msz : SveElemSize) (signed : Bool)
      (pg : BitVec 3) (rn zt : BitVec 5) (imm6 : BitVec 6)
  | ld1rqImm (es : SveElemSize) (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4)
  | ld1rqReg (es : SveElemSize) (pg : BitVec 3) (rn rm zt : BitVec 5)
  | ldNImm (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4)
  | ldNReg (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (rn rm zt : BitVec 5)
  | stNImm (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4)
  | stNReg (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (rn rm zt : BitVec 5)
  | ld1GatherScalarVec (is64 : Bool) (msz : SveElemSize) (signed firstFault scaled offSigned offIs64 : Bool)
      (pg : BitVec 3) (rn zm zt : BitVec 5)
  | ld1GatherVecImm (is64 : Bool) (msz : SveElemSize) (signed firstFault : Bool)
      (pg : BitVec 3) (zn zt : BitVec 5) (imm5 : BitVec 5)
  | st1ScatterScalarVec (is64 : Bool) (msz : SveElemSize) (scaled offSigned offIs64 : Bool)
      (pg : BitVec 3) (rn zm zt : BitVec 5)
  | st1ScatterVecImm (is64 : Bool) (msz : SveElemSize)
      (pg : BitVec 3) (zn zt : BitVec 5) (imm5 : BitVec 5)
  | prf (w : BitVec 32)

  -- Group C: Integer ALU, Bitwise, Shifts, MLA, Dot
  | intBinUnpred (es : SveElemSize) (op : SveIntBinUnpredOp) (zn zm zd : BitVec 5)
  | intBinImm (es : SveElemSize) (op : SveIntImmOp) (zdn : BitVec 5) (imm8 : BitVec 8) (sh : Bool)
  | bitBinUnpred (op : SveBitOp) (zn zm zd : BitVec 5)
  | bitBinImm (op : SveBitOp) (zdn : BitVec 5) (imm13 : BitVec 13) (mask : BitVec 64)
  | intBinPred (es : SveElemSize) (op : SveIntBinPredOp) (pg : BitVec 3) (zm zdn : BitVec 5)
  | intUnaryPred (es : SveElemSize) (op : SveIntUnaryOp) (zeroing : Bool) (pg : BitVec 3) (zn zd : BitVec 5)
  | intMlaPred (es : SveElemSize) (op : SveIntMlaOp) (pg : BitVec 3) (zn zm zda : BitVec 5)
  | intDotVec (is64 unsigned : Bool) (zn zm zda : BitVec 5)
  | intDotIdx (is64 unsigned : Bool) (zn zm zda : BitVec 5) (idx : Nat)
  | shiftImmPred (es : SveElemSize) (op : SveShiftImmPredOp) (pg : BitVec 3) (zdn : BitVec 5) (shift : Nat)
  | shiftImmUnpred (es : SveElemSize) (dir : SveShiftDir) (zn zd : BitVec 5) (shift : Nat)
  | shiftVecPred (es : SveElemSize) (op : SveShiftVecPredOp) (pg : BitVec 3) (zm zdn : BitVec 5)
  | shiftWide (es : SveElemSize) (dir : SveShiftDir) (pg : Option (BitVec 3)) (zn zm zd : BitVec 5)
  | sraImm (es : SveElemSize) (op : Sve2ShiftAccOp) (zn zd : BitVec 5) (shift : Nat)

  -- Group D: Compares, Moves, Broadcasts, Permutes, Reductions
  | intCmpVec (es : SveElemSize) (op : SveIntCmpOp) (pg : BitVec 3) (zn zm : BitVec 5) (pd : BitVec 4)
  | intCmpImm (es : SveElemSize) (op : SveIntCmpOp) (pg : BitVec 3) (zn : BitVec 5) (imm7 : BitVec 7) (pd : BitVec 4)
  | intCmpWide (es : SveElemSize) (op : SveIntCmpOp) (pg : BitVec 3) (zn zm : BitVec 5) (pd : BitVec 4)
  | dupImm (es : SveElemSize) (zd : BitVec 5) (imm8 : BitVec 8) (sh : Bool)
  | dupm (zd : BitVec 5) (imm13 : BitVec 13) (mask : BitVec 64)
  | dupGpr (es : SveElemSize) (rn zd : BitVec 5)
  | dupElem (es : SveElemSize) (zn zd : BitVec 5) (idx : Nat)
  | index (es : SveElemSize) (startIsReg stepIsReg : Bool) (startVal stepVal zd : BitVec 5)
  | cpyImm (es : SveElemSize) (zeroing : Bool) (pg : BitVec 4) (zd : BitVec 5) (imm8 : BitVec 8) (sh : Bool)
  | cpyGpr (es : SveElemSize) (pg : BitVec 3) (rn zd : BitVec 5)
  | cpySimd (es : SveElemSize) (pg : BitVec 3) (vn zd : BitVec 5)
  | movprfxUnpred (zn zd : BitVec 5)
  | movprfxPred (es : SveElemSize) (zeroing : Bool) (pg : BitVec 3) (zn zd : BitVec 5)
  | selVec (es : SveElemSize) (pg : BitVec 4) (zn zm zd : BitVec 5)
  | permuteVec (es : SveElemSize) (op : SvePermuteOp) (zn zm zd : BitVec 5)
  | extDes (zdn zm : BitVec 5) (imm8 : BitVec 8)
  | extCon (zn zd : BitVec 5) (imm8 : BitVec 8)
  | tbl1 (es : SveElemSize) (zn zm zd : BitVec 5)
  | tbl2 (es : SveElemSize) (zn zm zd : BitVec 5)
  | tbx (es : SveElemSize) (zn zm zd : BitVec 5)
  | splice (es : SveElemSize) (constructive : Bool) (pg : BitVec 3) (zn zm zd : BitVec 5)
  | revVec (es : SveElemSize) (zn zd : BitVec 5)
  | unpkVec (es : SveElemSize) (op : SveUnpkOp) (zn zd : BitVec 5)
  | compact (is64 : Bool) (pg : BitVec 3) (zn zd : BitVec 5)
  | insrGpr (es : SveElemSize) (rm zdn : BitVec 5)
  | insrSimd (es : SveElemSize) (vm zdn : BitVec 5)
  | lastGpr (es : SveElemSize) (isAfter : Bool) (pg : BitVec 3) (zn rd : BitVec 5)
  | lastSimd (es : SveElemSize) (isAfter : Bool) (pg : BitVec 3) (zn vd : BitVec 5)
  | clastVec (es : SveElemSize) (isAfter : Bool) (pg : BitVec 3) (zm zdn : BitVec 5)
  | clastGpr (es : SveElemSize) (isAfter : Bool) (pg : BitVec 3) (zm rdn : BitVec 5)
  | clastSimd (es : SveElemSize) (isAfter : Bool) (pg : BitVec 3) (zm vdn : BitVec 5)
  | intReduce (es : SveElemSize) (op : SveIntReduceOp) (pg : BitVec 3) (zn vd : BitVec 5)
  | adr (is64 isSigned isUnpacked : Bool) (shift : Nat) (zn zm zd : BitVec 5)

  -- Group E: SVE2 Widening, Narrowing, DSP, Ternary
  | sve2WideBin (es : SveElemSize) (op : Sve2WideBinOp) (zn zm zd : BitVec 5)
  | sve2WideMla (es : SveElemSize) (op : Sve2WideMlaOp) (zn zm zda : BitVec 5)
  | sve2Adalp (es : SveElemSize) (unsigned : Bool) (pg : BitVec 3) (zn zda : BitVec 5)
  | sve2MulUnpred (es : SveElemSize) (op : Sve2MulUnpredOp) (zn zm zd : BitVec 5)
  | sve2Indexed (es : SveElemSize) (op : Sve2IndexedOp) (zn zm zd : BitVec 5) (idx : Nat)
  | sve2ShiftNarrow (es : SveElemSize) (op : Sve2ShiftNarrowOp) (zn zd : BitVec 5) (shift : Nat)
  | sve2AddSubNarrow (es : SveElemSize) (op : Sve2AddSubNarrowOp) (zn zm zd : BitVec 5)
  | sve2ExtractNarrow (es : SveElemSize) (op : Sve2ExtractNarrowOp) (zn zd : BitVec 5)
  | sve2BitTernary (op : Sve2BitTernaryOp) (zn zm zda : BitVec 5)
  | sve2Xar (es : SveElemSize) (zm zdn : BitVec 5) (rot : Nat)

  -- Group F: SVE Floating-Point
  | fpBinUnpred (es : SveElemSize) (op : SveFpBinUnpredOp) (zn zm zd : BitVec 5)
  | fpBinPred (es : SveElemSize) (op : SveFpBinPredOp) (pg : BitVec 3) (zm zdn : BitVec 5)
  | fpBinImmPred (es : SveElemSize) (op : SveFpBinImmOp) (pg : BitVec 3) (zdn : BitVec 5) (i1 : Bool)
  | fpUnaryPred (es : SveElemSize) (op : SveFpUnaryOp) (pg : BitVec 3) (zn zd : BitVec 5)
  | fpMlaPred (es : SveElemSize) (op : SveFpMlaOp) (pg : BitVec 3) (zn zm zda : BitVec 5)
  | fpMlaIdx (es : SveElemSize) (op : SveFpIdxOp) (zn zm zd : BitVec 5) (idx : Nat)
  | fpCmpVec (es : SveElemSize) (op : SveFpCmpOp) (pg : BitVec 3) (zn zm : BitVec 5) (pd : BitVec 4)
  | fpCmpZero (es : SveElemSize) (op : SveFpCmpOp) (pg : BitVec 3) (zn : BitVec 5) (pd : BitVec 4)
  | fpDupImm (es : SveElemSize) (zd : BitVec 5) (imm8 : BitVec 8)
  | fpCpyImm (es : SveElemSize) (pg : BitVec 4) (zd : BitVec 5) (imm8 : BitVec 8)
  | fpReduce (es : SveElemSize) (op : SveFpReduceOp) (pg : BitVec 3) (zn vd : BitVec 5)
  deriving DecidableEq, Repr, Inhabited, BEq

end Arm64
