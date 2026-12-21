/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Float

/-!
# ARMv9 SVE / SVE2 Floating-Point Semantics (`Arm64.Trusted.ISA.SveEvalFp`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Architectural execution semantics `Arm64.Sve.execFp?` for `SveInstr`
  Group F (unpredicated and predicated SVE floating-point arithmetic, immediate arithmetic, unary
  and mixed-size precision/integer conversions, predicated and indexed fused multiply-accumulate,
  vector and zero comparisons, 8-bit FP immediate broadcast/copy, and recursive horizontal
  reductions `FADDV`/`FMINV`/`FMAXV`/`FMINNMV`/`FMAXNMV`) under default `FPCR = 0` (`RNE`,
  `FZ = 0`, `DN = 0`, `AH = 0`, `AHP = 0`, untrapped `FPSR` exception accumulation).
- **Kernel-Evaluation Design**: All lane and reduction-tree loops use structural recursion on `Nat`
  so `decide +kernel` evaluates cleanly without well-founded recursion overhead.
-/

@[expose] public section

namespace Arm64

namespace Sve

/-! ## Format & Immediate Helpers -/

/-- Map an SVE element size to its IEEE-754 `FpFormat` (`H16`, `S32`, `D64`); `B8` is invalid. -/
@[inline] def fpFormat? : SveElemSize → Option FpFormat
  | .H16 => some fpFormat16
  | .S32 => some fpFormat32
  | .D64 => some fpFormat64
  | .B8  => none

/-- Return the larger of two SVE element sizes (container lane size for mixed-width conversions). -/
@[inline] def maxElemSize (a b : SveElemSize) : SveElemSize :=
  if a.bits ≥ b.bits then a else b

/-- Positive zero (`+0.0`) in `fmt`. -/
@[inline] def fpZeroPos (fmt : FpFormat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packZero false)

/-- Positive `0.5` (`FPPointFive('0')`) in `fmt`. -/
@[inline] def fpPointFive (fmt : FpFormat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packNat false (fmt.bias.toNat - 1) 0)

/-- Positive `1.0` (`FPOne('0')`) in `fmt`. -/
@[inline] def fpOne (fmt : FpFormat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packNat false fmt.bias.toNat 0)

/-- Positive `2.0` (`FPTwo('0')`) in `fmt`. -/
@[inline] def fpTwo (fmt : FpFormat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packNat false (fmt.bias.toNat + 1) 0)

/-- Signed infinity (`FPInfinity(neg)`) in `fmt`. -/
@[inline] def fpInfVal (fmt : FpFormat) (neg : Bool) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packInf neg)

/-- Default quiet NaN (`FPDefaultNaN`) in `fmt`. -/
@[inline] def fpDefaultNaNVal (fmt : FpFormat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (defaultNaN fmt)

/-- Expand an 8-bit floating-point immediate (`VFPExpandImm{N}`) into `fmt`
    (`binary16`, `binary32`, or `binary64`). -/
def sveVfpExpandImm (fmt : FpFormat) (imm8 : BitVec 8) : BitVec fmt.width :=
  let sign : Bool := imm8.getLsbD 7
  let b6 : Bool := imm8.getLsbD 6
  let notB6Bit : Nat := if b6 then 0 else 1
  let repMask : Nat := if b6 then (1 <<< (fmt.expBits - 3)) - 1 else 0
  let exp : Nat :=
    (notB6Bit <<< (fmt.expBits - 1)) |||
    (repMask <<< 2) |||
    ((imm8.toNat >>> 4) &&& 0x3)
  let frac : Nat := (imm8.toNat &&& 0xf) <<< (fmt.fracBits - 4)
  BitVec.ofNat fmt.width (fmt.packNat sign exp frac)

/-- Smallest `d` such that `2^d ≥ n` for SVE FP lane counts `n ≤ 128` (`d ∈ 0..7`). -/
def ceilLog2Lanes (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else if n ≤ 2 then 1
  else if n ≤ 4 then 2
  else if n ≤ 8 then 3
  else if n ≤ 16 then 4
  else if n ≤ 32 then 5
  else if n ≤ 64 then 6
  else 7

/-! ## Per-Lane Floating-Point Operations -/

/-- Evaluate an unpredicated binary FP lane operation (`FADD`/`FSUB`/`FMUL`). -/
def evalFpBinUnpredOp (fmt : FpFormat) (op : SveFpBinUnpredOp) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match op with
  | .fadd => fpAdd fmt .RNE a b
  | .fsub => fpSub fmt .RNE a b
  | .fmul => fpMul fmt .RNE a b

/-- Evaluate a predicated binary FP lane operation (`FADD`..`FABD`). -/
def evalFpBinPredOp (fmt : FpFormat) (op : SveFpBinPredOp) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match op with
  | .fadd   => fpAdd fmt .RNE a b
  | .fsub   => fpSub fmt .RNE a b
  | .fsubr  => fpSub fmt .RNE b a
  | .fmul   => fpMul fmt .RNE a b
  | .fdiv   => fpDiv fmt .RNE a b
  | .fdivr  => fpDiv fmt .RNE b a
  | .fmin   => fpMinMax fmt false false a b
  | .fmax   => fpMinMax fmt true false a b
  | .fminnm => fpMinMax fmt false true a b
  | .fmaxnm => fpMinMax fmt true true a b
  | .fabd   =>
    let (diff, flags) := fpSub fmt .RNE a b
    (fpAbs fmt diff, flags)

/-- Evaluate a predicated immediate binary FP lane operation per ARM ASL:
    - `FADD`/`FSUB`/`FSUBR`: `i1 = false => +0.5`, `i1 = true => +1.0`
    - `FMUL`: `i1 = false => +0.5`, `i1 = true => +2.0`
    - `FMIN`/`FMAX`/`FMINNM`/`FMAXNM`: `i1 = false => +0.0`, `i1 = true => +1.0` -/
def evalFpBinImmOp (fmt : FpFormat) (op : SveFpBinImmOp) (i1 : Bool) (a : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match op with
  | .fadd   => fpAdd fmt .RNE a (if i1 then fpOne fmt else fpPointFive fmt)
  | .fsub   => fpSub fmt .RNE a (if i1 then fpOne fmt else fpPointFive fmt)
  | .fsubr  => fpSub fmt .RNE (if i1 then fpOne fmt else fpPointFive fmt) a
  | .fmul   => fpMul fmt .RNE a (if i1 then fpTwo fmt else fpPointFive fmt)
  | .fmin   => fpMinMax fmt false false a (if i1 then fpOne fmt else fpZeroPos fmt)
  | .fmax   => fpMinMax fmt true false a (if i1 then fpOne fmt else fpZeroPos fmt)
  | .fminnm => fpMinMax fmt false true a (if i1 then fpOne fmt else fpZeroPos fmt)
  | .fmaxnm => fpMinMax fmt true true a (if i1 then fpOne fmt else fpZeroPos fmt)

/-- Evaluate a predicated FP fused multiply-accumulate lane per ARM ASL:
    - `FMLA`/`FMLS`/`FNMLA`/`FNMLS` write addend (`zda = Zda = op3`, `zn = Zn = op1`, `zm = Zm = op2`):
      `FMLA`: `Zda + Zn*Zm`, `FMLS`: `Zda + (-Zn)*Zm`,
      `FNMLA`: `(-Zda) + (-Zn)*Zm`, `FNMLS`: `(-Zda) + Zn*Zm`.
    - `FMAD`/`FMSB`/`FNMAD`/`FNMSB` write multiplicand (normalized by `SveDecode` so
      `zda = Zdn = op1`, `zn = Za = addend`, `zm = Zm = multiplier`):
      `FMAD`: `Za + Zdn*Zm`, `FMSB`: `Za + (-Zdn)*Zm`,
      `FNMAD`: `(-Za) + (-Zdn)*Zm`, `FNMSB`: `(-Za) + Zdn*Zm`. -/
def evalFpMlaOp (fmt : FpFormat) (op : SveFpMlaOp) (zda zn zm : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match op with
  | .fmla  => fpFma fmt .RNE zda zn zm
  | .fmls  => fpFma fmt .RNE zda (fpNeg fmt zn) zm
  | .fnmla => fpFma fmt .RNE (fpNeg fmt zda) (fpNeg fmt zn) zm
  | .fnmls => fpFma fmt .RNE (fpNeg fmt zda) zn zm
  | .fmad  => fpFma fmt .RNE zn zda zm
  | .fmsb  => fpFma fmt .RNE zn (fpNeg fmt zda) zm
  | .fnmad => fpFma fmt .RNE (fpNeg fmt zn) (fpNeg fmt zda) zm
  | .fnmsb => fpFma fmt .RNE (fpNeg fmt zn) zda zm

/-- Evaluate an SVE floating-point comparison lane per ARM ASL
    `FPCompareEQ`/`FPCompareNE`/`FPCompareGT`/`FPCompareGE`/`FPCompareUN`:
    - `EQ`/`NE`/`UO`: raise `IOC` only on signaling NaN (`NE` and `UO` return `true` on any NaN).
    - `GT`/`GE`/`LT`/`LE`: return `false` and raise `IOC` on any NaN. -/
def evalFpCmpOp (fmt : FpFormat) (op : SveFpCmpOp) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  match op with
  | .eq =>
    if fpIsNaN fmt a || fpIsNaN fmt b then
      (false, if fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b then fpsrIOC else 0#32)
    else
      (fpEq fmt a b, 0#32)
  | .ne =>
    if fpIsNaN fmt a || fpIsNaN fmt b then
      (true, if fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b then fpsrIOC else 0#32)
    else
      (!fpEq fmt a b, 0#32)
  | .gt =>
    if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
    else (fpLt fmt b a, 0#32)
  | .ge =>
    if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
    else (fpEq fmt a b || fpLt fmt b a, 0#32)
  | .lt =>
    if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
    else (fpLt fmt a b, 0#32)
  | .le =>
    if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
    else (fpEq fmt a b || fpLt fmt a b, 0#32)
  | .uo =>
    if fpIsNaN fmt a || fpIsNaN fmt b then
      (true, if fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b then fpsrIOC else 0#32)
    else
      (false, 0#32)

/-- Identity element used for inactive lanes in `FPReducePredicated` per ARM ASL:
    `FADDV => +0.0`, `FMINV => +Inf`, `FMAXV => -Inf`, `FMINNMV`/`FMAXNMV => FPDefaultNaN`. -/
def fpReduceIdentity (fmt : FpFormat) (op : SveFpReduceOp) : BitVec fmt.width :=
  match op with
  | .faddv   => fpZeroPos fmt
  | .fminv   => fpInfVal fmt false
  | .fmaxv   => fpInfVal fmt true
  | .fminnmv => fpDefaultNaNVal fmt
  | .fmaxnmv => fpDefaultNaNVal fmt

/-- Binary combine step for `FPReduce` (`lo` combined with `hi`). -/
def evalFpReduceBin (fmt : FpFormat) (op : SveFpReduceOp) (lo hi : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match op with
  | .faddv   => fpAdd fmt .RNE lo hi
  | .fminv   => fpMinMax fmt false false lo hi
  | .fmaxv   => fpMinMax fmt true false lo hi
  | .fminnmv => fpMinMax fmt false true lo hi
  | .fmaxnmv => fpMinMax fmt true true lo hi

/-! ## Structurally Recursive Lane & Reduction Loops -/

/-- Lane loop for unpredicated binary FP operations (`FADD`/`FSUB`/`FMUL`). -/
def loopFpBinUnpred (fmt : FpFormat) (op : SveFpBinUnpredOp) (op1 op2 : BitVec 2048)
    (rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) : BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    let e1 := getZElem op1 e fmt.width
    let e2 := getZElem op2 e fmt.width
    let (r, f) := evalFpBinUnpredOp fmt op e1 e2
    loopFpBinUnpred fmt op op1 op2 k (e + 1) (setZElem acc e fmt.width r) (flags ||| f)

/-- Lane loop for predicated merging binary FP operations (`FADD`..`FABD`). -/
def loopFpBinPred (fmt : FpFormat) (op : SveFpBinPredOp) (mask : BitVec 256)
    (op1 op2 : BitVec 2048) (eBytes rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) :
    BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e eBytes then
      let e1 := getZElem op1 e fmt.width
      let e2 := getZElem op2 e fmt.width
      let (r, f) := evalFpBinPredOp fmt op e1 e2
      loopFpBinPred fmt op mask op1 op2 eBytes k (e + 1) (setZElem acc e fmt.width r) (flags ||| f)
    else
      loopFpBinPred fmt op mask op1 op2 eBytes k (e + 1) acc flags

/-- Lane loop for predicated merging immediate binary FP operations. -/
def loopFpBinImmPred (fmt : FpFormat) (op : SveFpBinImmOp) (i1 : Bool) (mask : BitVec 256)
    (op1 : BitVec 2048) (eBytes rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) :
    BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e eBytes then
      let e1 := getZElem op1 e fmt.width
      let (r, f) := evalFpBinImmOp fmt op i1 e1
      loopFpBinImmPred fmt op i1 mask op1 eBytes k (e + 1) (setZElem acc e fmt.width r) (flags ||| f)
    else
      loopFpBinImmPred fmt op i1 mask op1 eBytes k (e + 1) acc flags

/-- Lane loop for same-width predicated merging FP unary operations (`FABS`/`FNEG`/`FSQRT`). -/
def loopFpUnarySame (fmt : FpFormat) (fn : BitVec fmt.width → BitVec fmt.width × BitVec 32)
    (mask : BitVec 256) (src : BitVec 2048) (eBytes rem e : Nat)
    (acc : BitVec 2048) (flags : BitVec 32) : BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e eBytes then
      let (r, f) := fn (getZElem src e fmt.width)
      loopFpUnarySame fmt fn mask src eBytes k (e + 1) (setZElem acc e fmt.width r) (flags ||| f)
    else
      loopFpUnarySame fmt fn mask src eBytes k (e + 1) acc flags

/-- Lane loop for predicated merging FP precision conversion (`FCVT`). Narrow values sit in the
    low bits of each container lane (`cBits = max(srcFmt.width, dstFmt.width)`) and narrowing
    writes zero-extend to `cBits`. -/
def loopFpCvt (srcFmt dstFmt : FpFormat) (mask : BitVec 256) (src : BitVec 2048)
    (cBits cBytes rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) : BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e cBytes then
      let raw : BitVec 64 := getZLane64 src e cBits
      let (r, f) := fpConvert srcFmt dstFmt .RNE (raw.truncate srcFmt.width)
      loopFpCvt srcFmt dstFmt mask src cBits cBytes k (e + 1)
        (setZLane64 acc e cBits (r.zeroExtend 64)) (flags ||| f)
    else
      loopFpCvt srcFmt dstFmt mask src cBits cBytes k (e + 1) acc flags

/-- Lane loop for predicated merging integer-to-FP conversion (`SCVTF`/`UCVTF`). Narrowing writes
    zero-extend to container width `cBits`. -/
def loopIntToFp (intBits : Nat) (dstFmt : FpFormat) (unsigned : Bool) (mask : BitVec 256)
    (src : BitVec 2048) (cBits cBytes rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) :
    BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e cBytes then
      let raw : BitVec 64 := getZLane64 src e cBits
      let (r, f) := fixedToFp dstFmt unsigned .RNE 0 (raw.truncate intBits)
      loopIntToFp intBits dstFmt unsigned mask src cBits cBytes k (e + 1)
        (setZLane64 acc e cBits (r.zeroExtend 64)) (flags ||| f)
    else
      loopIntToFp intBits dstFmt unsigned mask src cBits cBytes k (e + 1) acc flags

/-- Lane loop for predicated merging FP-to-integer conversion toward zero (`FCVTZS`/`FCVTZU`).
    Per ARM ASL `Extend{esize}(res, unsigned)`, narrowing writes sign-extend for `FCVTZS`
    (`unsigned = false`) and zero-extend for `FCVTZU` (`unsigned = true`). -/
def loopFpToInt (srcFmt : FpFormat) (intBits : Nat) (unsigned : Bool) (mask : BitVec 256)
    (src : BitVec 2048) (cBits cBytes rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) :
    BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e cBytes then
      let raw : BitVec 64 := getZLane64 src e cBits
      let (r, f) := fpToInt srcFmt intBits unsigned .RTZ 0 (raw.truncate srcFmt.width)
      let ext64 : BitVec 64 := if unsigned then r.zeroExtend 64 else r.signExtend 64
      loopFpToInt srcFmt intBits unsigned mask src cBits cBytes k (e + 1)
        (setZLane64 acc e cBits ext64) (flags ||| f)
    else
      loopFpToInt srcFmt intBits unsigned mask src cBits cBytes k (e + 1) acc flags

/-- Lane loop for predicated merging FP fused multiply-accumulate (`FMLA`..`FNMSB`). -/
def loopFpMlaPred (fmt : FpFormat) (op : SveFpMlaOp) (mask : BitVec 256)
    (opZda opZn opZm : BitVec 2048) (eBytes rem e : Nat)
    (acc : BitVec 2048) (flags : BitVec 32) : BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e eBytes then
      let eZda := getZElem opZda e fmt.width
      let eZn  := getZElem opZn e fmt.width
      let eZm  := getZElem opZm e fmt.width
      let (r, f) := evalFpMlaOp fmt op eZda eZn eZm
      loopFpMlaPred fmt op mask opZda opZn opZm eBytes k (e + 1)
        (setZElem acc e fmt.width r) (flags ||| f)
    else
      loopFpMlaPred fmt op mask opZda opZn opZm eBytes k (e + 1) acc flags

/-- Lane loop for unpredicated indexed FP multiply / FMA within each 128-bit segment
    (`FMUL`/`FMLA`/`FMLS` by indexed element). -/
def loopFpMlaIdx (fmt : FpFormat) (op : SveFpIdxOp) (op1 op2 op3 : BitVec 2048)
    (eltsPerSeg idx rem e : Nat) (acc : BitVec 2048) (flags : BitVec 32) :
    BitVec 2048 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    let segBase := e - (e % eltsPerSeg)
    let sIdx := segBase + idx
    let e1 := getZElem op1 e fmt.width
    let e2 := getZElem op2 sIdx fmt.width
    let (r, f) :=
      match op with
      | .fmul => fpMul fmt .RNE e1 e2
      | .fmla => fpFma fmt .RNE (getZElem op3 e fmt.width) e1 e2
      | .fmls => fpFma fmt .RNE (getZElem op3 e fmt.width) (fpNeg fmt e1) e2
    loopFpMlaIdx fmt op op1 op2 op3 eltsPerSeg idx k (e + 1)
      (setZElem acc e fmt.width r) (flags ||| f)

/-- Lane loop for predicated FP vector comparison (`FCM<cc>` vectors). Inactive predicate lanes
    are zeroed and do not raise FP exceptions. -/
def loopFpCmpVec (fmt : FpFormat) (op : SveFpCmpOp) (mask : BitVec 256)
    (op1 op2 : BitVec 2048) (eBytes rem e : Nat) (acc : BitVec 256) (flags : BitVec 32) :
    BitVec 256 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e eBytes then
      let e1 := getZElem op1 e fmt.width
      let e2 := getZElem op2 e fmt.width
      let (b, f) := evalFpCmpOp fmt op e1 e2
      loopFpCmpVec fmt op mask op1 op2 eBytes k (e + 1)
        (setPredElem acc e eBytes b) (flags ||| f)
    else
      loopFpCmpVec fmt op mask op1 op2 eBytes k (e + 1) acc flags

/-- Lane loop for predicated FP comparison with `+0.0` (`FCM<cc>` zero). -/
def loopFpCmpZero (fmt : FpFormat) (op : SveFpCmpOp) (mask : BitVec 256)
    (op1 : BitVec 2048) (eBytes rem e : Nat) (acc : BitVec 256) (flags : BitVec 32) :
    BitVec 256 × BitVec 32 :=
  match rem with
  | 0 => (acc, flags)
  | k + 1 =>
    if activePredElem mask e eBytes then
      let e1 := getZElem op1 e fmt.width
      let (b, f) := evalFpCmpOp fmt op e1 (fpZeroPos fmt)
      loopFpCmpZero fmt op mask op1 eBytes k (e + 1)
        (setPredElem acc e eBytes b) (flags ||| f)
    else
      loopFpCmpZero fmt op mask op1 eBytes k (e + 1) acc flags

/-- Lane loop for unpredicated FP immediate broadcast (`FDUP`). -/
def loopFpDupImm (w : Nat) (imm : BitVec w) (rem e : Nat) (acc : BitVec 2048) : BitVec 2048 :=
  match rem with
  | 0 => acc
  | k + 1 => loopFpDupImm w imm k (e + 1) (setZElem acc e w imm)

/-- Lane loop for predicated merging FP immediate copy (`FCPY`). -/
def loopFpCpyImm (w : Nat) (imm : BitVec w) (mask : BitVec 256) (eBytes rem e : Nat)
    (acc : BitVec 2048) : BitVec 2048 :=
  match rem with
  | 0 => acc
  | k + 1 =>
    let acc' := if activePredElem mask e eBytes then setZElem acc e w imm else acc
    loopFpCpyImm w imm mask eBytes k (e + 1) acc'

/-- Recursive pairwise reduction tree matching ARM ASL `FPReducePredicated` + `FPReduce`.
    Recurses structurally on tree depth `d` (`0..7`), substituting `identity` for inactive or
    out-of-range lanes and combining `(lo, hi)` bottom-up while accumulating `FPSR` flags. -/
def loopFpReduceTree (fmt : FpFormat) (op : SveFpReduceOp) (src : BitVec 2048) (mask : BitVec 256)
    (elements eBytes : Nat) (identity : BitVec fmt.width) :
    Nat → Nat → BitVec fmt.width × BitVec 32
  | 0, idx =>
    if idx < elements && activePredElem mask idx eBytes then
      (getZElem src idx fmt.width, 0#32)
    else
      (identity, 0#32)
  | d + 1, base =>
    let half := 1 <<< d
    let (lo, fLo) := loopFpReduceTree fmt op src mask elements eBytes identity d base
    let (hi, fHi) := loopFpReduceTree fmt op src mask elements eBytes identity d (base + half)
    let (res, fOp) := evalFpReduceBin fmt op lo hi
    (res, fLo ||| fHi ||| fOp)

/-! ## Top-Level Group F SVE Floating-Point Executor -/

/-- Execute `SveInstr` Group F floating-point instructions under default `FPCR = 0`.
    Returns `some s'` for every Group F constructor (advancing `PC` on normal execution, or
    entering `.Exception` on an invalid `.B8` FP element size), and `none` for Groups A–E. -/
def execFp? {OsExt VmExt : Type} (op : SveInstr) (s : CpuState OsExt VmExt) :
    Option (CpuState OsExt VmExt) :=
  match op with
  | .fpBinUnpred es bop zn zm zd =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let op1 := s.readZReg zn
      let op2 := s.readZReg zm
      let (res, flags) := loopFpBinUnpred fmt bop op1 op2 lanes 0 0#2048 0#32
      some (((s.writeZReg zd res).orFpsr flags).advancePC)

  | .fpBinPred es bop pg zm zdn =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let mask := s.readPReg (pg.zeroExtend 4)
      let op1 := s.readZReg zdn
      let op2 := s.readZReg zm
      let (res, flags) := loopFpBinPred fmt bop mask op1 op2 es.bytes lanes 0 op1 0#32
      some (((s.writeZReg zdn res).orFpsr flags).advancePC)

  | .fpBinImmPred es bop pg zdn i1 =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let mask := s.readPReg (pg.zeroExtend 4)
      let op1 := s.readZReg zdn
      let (res, flags) := loopFpBinImmPred fmt bop i1 mask op1 es.bytes lanes 0 op1 0#32
      some (((s.writeZReg zdn res).orFpsr flags).advancePC)

  | .fpUnaryPred es uop pg zn zd =>
    let mask := s.readPReg (pg.zeroExtend 4)
    let src := s.readZReg zn
    let dst := s.readZReg zd
    match uop with
    | .fabs =>
      match fpFormat? es with
      | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
      | some fmt =>
        let lanes := es.lanes s.sve.vlBytes
        let (res, flags) :=
          loopFpUnarySame fmt (fun x => (fpAbs fmt x, 0#32)) mask src es.bytes lanes 0 dst 0#32
        some (((s.writeZReg zd res).orFpsr flags).advancePC)
    | .fneg =>
      match fpFormat? es with
      | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
      | some fmt =>
        let lanes := es.lanes s.sve.vlBytes
        let (res, flags) :=
          loopFpUnarySame fmt (fun x => (fpNeg fmt x, 0#32)) mask src es.bytes lanes 0 dst 0#32
        some (((s.writeZReg zd res).orFpsr flags).advancePC)
    | .fsqrt =>
      match fpFormat? es with
      | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
      | some fmt =>
        let lanes := es.lanes s.sve.vlBytes
        let (res, flags) :=
          loopFpUnarySame fmt (fpSqrt fmt .RNE) mask src es.bytes lanes 0 dst 0#32
        some (((s.writeZReg zd res).orFpsr flags).advancePC)
    | .fcvt srcSz dstSz =>
      match fpFormat? srcSz, fpFormat? dstSz with
      | some srcFmt, some dstFmt =>
        let cSz := maxElemSize srcSz dstSz
        let lanes := cSz.lanes s.sve.vlBytes
        let (res, flags) :=
          loopFpCvt srcFmt dstFmt mask src cSz.bits cSz.bytes lanes 0 dst 0#32
        some (((s.writeZReg zd res).orFpsr flags).advancePC)
      | _, _ => some (s.setStatus (.Exception "SVE FP: unsupported conversion size"))
    | .intToFp unsigned intSz fpSz =>
      match intSz, fpFormat? fpSz with
      | .B8, _ | _, none => some (s.setStatus (.Exception "SVE FP: unsupported conversion size"))
      | _, some dstFmt =>
        let cSz := maxElemSize intSz fpSz
        let lanes := cSz.lanes s.sve.vlBytes
        let (res, flags) :=
          loopIntToFp intSz.bits dstFmt unsigned mask src cSz.bits cSz.bytes lanes 0 dst 0#32
        some (((s.writeZReg zd res).orFpsr flags).advancePC)
    | .fpToInt unsigned fpSz intSz =>
      match fpFormat? fpSz, intSz with
      | none, _ | _, .B8 => some (s.setStatus (.Exception "SVE FP: unsupported conversion size"))
      | some srcFmt, _ =>
        let cSz := maxElemSize fpSz intSz
        let lanes := cSz.lanes s.sve.vlBytes
        let (res, flags) :=
          loopFpToInt srcFmt intSz.bits unsigned mask src cSz.bits cSz.bytes lanes 0 dst 0#32
        some (((s.writeZReg zd res).orFpsr flags).advancePC)

  | .fpMlaPred es mop pg zn zm zda =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let mask := s.readPReg (pg.zeroExtend 4)
      let opZda := s.readZReg zda
      let opZn := s.readZReg zn
      let opZm := s.readZReg zm
      let (res, flags) := loopFpMlaPred fmt mop mask opZda opZn opZm es.bytes lanes 0 opZda 0#32
      some (((s.writeZReg zda res).orFpsr flags).advancePC)

  | .fpMlaIdx es iop zn zm zd idx =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let eltsPerSeg := 128 / es.bits
      let op1 := s.readZReg zn
      let op2 := s.readZReg zm
      let op3 := s.readZReg zd
      let (res, flags) := loopFpMlaIdx fmt iop op1 op2 op3 eltsPerSeg idx lanes 0 0#2048 0#32
      some (((s.writeZReg zd res).orFpsr flags).advancePC)

  | .fpCmpVec es cop pg zn zm pd =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      -- Per ARM ASL `fcmeq_p_p_zz`, SVE FP compares write `P[pd]` and accumulate `FPSR`,
      -- and do NOT modify `PSTATE` condition flags.
      let lanes := es.lanes s.sve.vlBytes
      let mask := s.readPReg (pg.zeroExtend 4)
      let op1 := s.readZReg zn
      let op2 := s.readZReg zm
      let (res, flags) := loopFpCmpVec fmt cop mask op1 op2 es.bytes lanes 0 0#256 0#32
      some (((s.writePReg pd res).orFpsr flags).advancePC)

  | .fpCmpZero es cop pg zn pd =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      -- Per ARM ASL `fcmeq_p_p_z0`, SVE FP zero compares write `P[pd]` and accumulate `FPSR`,
      -- and do NOT modify `PSTATE` condition flags.
      let lanes := es.lanes s.sve.vlBytes
      let mask := s.readPReg (pg.zeroExtend 4)
      let op1 := s.readZReg zn
      let (res, flags) := loopFpCmpZero fmt cop mask op1 es.bytes lanes 0 0#256 0#32
      some (((s.writePReg pd res).orFpsr flags).advancePC)

  | .fpDupImm es zd imm8 =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let imm := sveVfpExpandImm fmt imm8
      let res := loopFpDupImm fmt.width imm lanes 0 0#2048
      some ((s.writeZReg zd res).advancePC)

  | .fpCpyImm es pg zd imm8 =>
    match fpFormat? es with
    | none => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | some fmt =>
      let lanes := es.lanes s.sve.vlBytes
      let mask := s.readPReg pg
      let imm := sveVfpExpandImm fmt imm8
      let dst := s.readZReg zd
      let res := loopFpCpyImm fmt.width imm mask es.bytes lanes 0 dst
      some ((s.writeZReg zd res).advancePC)

  | .fpReduce es rop pg zn vd =>
    let mask := s.readPReg (pg.zeroExtend 4)
    let src := s.readZReg zn
    match es with
    | .B8 => some (s.setStatus (.Exception "SVE FP: unsupported element size"))
    | .H16 =>
      let lanes := SveElemSize.H16.lanes s.sve.vlBytes
      let depth := ceilLog2Lanes lanes
      let idVal := fpReduceIdentity fpFormat16 rop
      let (res, flags) := loopFpReduceTree fpFormat16 rop src mask lanes 2 idVal depth 0
      some (((s.writeVReg16 vd res).orFpsr flags).advancePC)
    | .S32 =>
      let lanes := SveElemSize.S32.lanes s.sve.vlBytes
      let depth := ceilLog2Lanes lanes
      let idVal := fpReduceIdentity fpFormat32 rop
      let (res, flags) := loopFpReduceTree fpFormat32 rop src mask lanes 4 idVal depth 0
      some (((s.writeVReg32 vd res).orFpsr flags).advancePC)
    | .D64 =>
      let lanes := SveElemSize.D64.lanes s.sve.vlBytes
      let depth := ceilLog2Lanes lanes
      let idVal := fpReduceIdentity fpFormat64 rop
      let (res, flags) := loopFpReduceTree fpFormat64 rop src mask lanes 8 idVal depth 0
      some (((s.writeVReg64 vd res).orFpsr flags).advancePC)

  -- Groups A–E handled by sibling SVE evaluators
  | _ => none

end Sve

end Arm64
