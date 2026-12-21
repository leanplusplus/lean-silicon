/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.State

/-!
# ARMv9 SVE / SVE2 Integer, Permute, & SVE2 DSP Semantics (`Arm64.Trusted.ISA.SveEvalArith`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Architectural execution semantics `Arm64.Sve.execArith?` for
  `SveInstr` Group C (integer ALU, bitwise, shifts, multiply-accumulate, dot product), Group D
  (integer compares, broadcasts, moves, `MOVPRFX`, permutes, table lookups, `SPLICE`, `COMPACT`,
  `INSR`, `LAST*`/`CLAST*`, horizontal integer/bitwise reductions, `ADR`), and Group E (SVE2
  widening/narrowing, saturating/rounding multiply-accumulate, indexed multiply, bitwise ternary,
  and `XAR`).
- **Kernel-Evaluation Design**: All lane and bit loops use structural recursion on `Nat` (`foldNat`
  and structurally recursive helpers) so `decide +kernel` evaluates cleanly without well-founded
  recursion overhead.
-/

@[expose] public section

namespace Arm64

namespace Sve

namespace Arith

/-! ## Low-Level Structural Loops & Lane Primitives -/

/-- Structural fold over indices `0, 1, ..., n - 1` (recursing structurally on `Nat` for fast
    `decide +kernel` reduction). -/
@[inline] def foldNat {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  let rec go (rem i : Nat) (acc : α) : α :=
    match rem with
    | 0 => acc
    | k + 1 => go k (i + 1) (f i acc)
  go n 0 init

/-- Bitmask selecting the low `w` bits (`w ∈ {8, 16, 32, 64}`) of a 64-bit lane container. -/
@[inline] def laneMask64 (w : Nat) : BitVec 64 :=
  BitVec.allOnes 64 >>> (64 - w)

/-- Interpret the low `w` bits of `x` as an unsigned `Nat`. -/
@[inline] def laneUInt (w : Nat) (x : BitVec 64) : Nat :=
  (x &&& laneMask64 w).toNat

/-- Interpret the low `w` bits of `x` (`w ≥ 1`) as a two's-complement signed `Int`. -/
@[inline] def laneSInt (w : Nat) (x : BitVec 64) : Int :=
  if w == 0 then 0
  else
    let u := laneUInt w x
    let signBit := 1 <<< (w - 1)
    if u >= signBit then Int.ofNat u - Int.ofNat (1 <<< w) else Int.ofNat u

/-- Truncate an arbitrary-precision `Int` to its low `w` two's-complement bits in a `BitVec 64`. -/
@[inline] def ofIntLane (w : Nat) (x : Int) : BitVec 64 :=
  (BitVec.ofInt 64 x) &&& laneMask64 w

/-- Clamp `x` into the signed `w`-bit two's-complement range `[-2^(w-1), 2^(w-1) - 1]`. -/
def satSignedLane (w : Nat) (x : Int) : BitVec 64 :=
  if w == 0 then 0#64
  else
    let lo : Int := -(Int.ofNat (1 <<< (w - 1)))
    let hi : Int := Int.ofNat ((1 <<< (w - 1)) - 1)
    let clamped : Int := if x < lo then lo else if x > hi then hi else x
    ofIntLane w clamped

/-- Clamp `x` into the unsigned `w`-bit range `[0, 2^w - 1]`. -/
def satUnsignedLane (w : Nat) (x : Int) : BitVec 64 :=
  if x < 0 then
    0#64
  else
    let hi : Nat := (1 <<< w) - 1
    let n : Nat := x.toNat
    if n > hi then laneMask64 w else BitVec.ofNat 64 n

/-- Exact integer arithmetic left shift `x * 2^sh`. -/
@[inline] def intShl (x : Int) (sh : Nat) : Int :=
  x * Int.ofNat (1 <<< sh)

/-- Exact ARM ASL integer arithmetic right shift `x >> sh` (floor division by `2^sh`). -/
@[inline] def intAsr (x : Int) (sh : Nat) : Int :=
  if sh == 0 then x else Int.ediv x (Int.ofNat (1 <<< sh))

/-- Integer absolute value as `Int`. -/
@[inline] def intAbs (x : Int) : Int :=
  Int.ofNat x.natAbs

/-- ARM ASL `ShiftSat(shift, esize)`: clamp a signed shift count to `[-(esize + 1), esize + 1]`. -/
@[inline] def shiftSat (sh : Int) (esize : Nat) : Int :=
  let lim : Int := Int.ofNat (esize + 1)
  if sh > lim then lim
  else if sh < -lim then -lim
  else sh

/-- ARM ASL signed division (`SDIV`) on `w`-bit lanes: returns `0` on divide-by-zero and truncates
    quotients toward zero (`INT_MIN / -1` wraps to `INT_MIN` modulo `2^w`). -/
def evalSDivLane (w : Nat) (dividendRaw divisorRaw : BitVec 64) : BitVec 64 :=
  let dividend := laneSInt w dividendRaw
  let divisor := laneSInt w divisorRaw
  if divisor == 0 then
    0#64
  else
    let qNat : Nat := dividend.natAbs / divisor.natAbs
    let sameSign : Bool := (dividend < 0) == (divisor < 0)
    let q : Int := if sameSign then Int.ofNat qNat else -(Int.ofNat qNat)
    ofIntLane w q

/-- Count leading zeros in the low `w` bits of `x` (structural recursion on `w`). -/
def clzLane (w : Nat) (x : BitVec 64) : Nat :=
  let rec go (rem : Nat) : Nat :=
    match rem with
    | 0 => w
    | k + 1 => if x.getLsbD k then w - 1 - k else go k
  go w

/-- Count leading sign bits below bit `w - 1` in the low `w` bits of `x`. -/
def clsLane (w : Nat) (x : BitVec 64) : Nat :=
  if w <= 1 then 0
  else
    let sign := x.getLsbD (w - 1)
    let rec go (rem : Nat) : Nat :=
      match rem with
      | 0 => w - 1
      | k + 1 => if x.getLsbD k != sign then (w - 1) - 1 - k else go k
    go (w - 1)

/-- Population count of the low `w` bits of `x`. -/
def popCountLane (w : Nat) (x : BitVec 64) : Nat :=
  foldNat w 0 fun i acc => if x.getLsbD i then acc + 1 else acc

/-- Bit-reverse the low `w` bits of `x`. -/
def bitReverseLane (w : Nat) (x : BitVec 64) : BitVec 64 :=
  foldNat w 0#64 fun i acc =>
    if x.getLsbD i then acc ||| (1#64 <<< (w - 1 - i)) else acc

/-- Reverse sub-elements of width `swsize` (`8, 16, 32`) inside a `w`-bit element (`REVB/H/W`). -/
def subElemReverseLane (w swsize : Nat) (x : BitVec 64) : BitVec 64 :=
  if swsize == 0 || w < swsize then x &&& laneMask64 w
  else
    let chunks := w / swsize
    let subMask := laneMask64 swsize
    foldNat chunks 0#64 fun c acc =>
      let part := (x >>> (c * swsize)) &&& subMask
      let dstShift := (chunks - 1 - c) * swsize
      acc ||| (part <<< dstShift)

/-- Carryless polynomial multiplication `PolynomialMult{w, w}` over `GF(2)[x]` (`w ≤ 64`). -/
def polyMul128 (w : Nat) (a b : BitVec 64) : BitVec 128 :=
  let bExt : BitVec 128 := (b &&& laneMask64 w).zeroExtend 128
  foldNat w 0#128 fun i acc =>
    if a.getLsbD i then acc ^^^ (bExt <<< i) else acc

/-- Replicate a `w`-bit lane value (`val`) across `lanes` lanes of a 2048-bit `Z` register. -/
def replicateLane (w lanes : Nat) (val : BitVec 64) : BitVec 2048 :=
  let masked := val &&& laneMask64 w
  foldNat lanes 0#2048 fun e acc => setZLane64 acc e w masked

/-- Replicate a 64-bit pattern across `2 * vlQuads` 64-bit lanes. -/
def replicate64 (vlQuads : Nat) (val : BitVec 64) : BitVec 2048 :=
  replicateLane 64 (2 * vlQuads) val

/-- Apply a simple shift direction (`ASR`, `LSR`, `LSL`) by `sh` on a `w`-bit lane. -/
def evalSimpleShift (dir : SveShiftDir) (w : Nat) (x : BitVec 64) (sh : Nat) : BitVec 64 :=
  match dir with
  | .asr => ofIntLane w (intAsr (laneSInt w x) sh)
  | .lsr => if sh >= w then 0#64 else (x &&& laneMask64 w) >>> sh
  | .lsl => if sh >= w then 0#64 else ((x &&& laneMask64 w) <<< sh) &&& laneMask64 w

/-- Apply a whole-vector bitwise operation (`AND`, `ORR`, `EOR`, `BIC`). -/
@[inline] def evalBitVec2048 (op : SveBitOp) (a b : BitVec 2048) : BitVec 2048 :=
  match op with
  | .and => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b
  | .bic => a &&& ~~~b

/-- Evaluate an integer comparison condition on signed or unsigned operands. -/
@[inline] def evalIntCmpCond (op : SveIntCmpOp) (a b : Int) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .gt | .hi => a > b
  | .ge | .hs => a >= b
  | .lt | .lo => a < b
  | .le | .ls => a <= b

/-- Whether an integer comparison operator uses unsigned interpretation (`HI/HS/LO/LS`). -/
@[inline] def isUnsignedCmp (op : SveIntCmpOp) : Bool :=
  match op with
  | .hi | .hs | .lo | .ls => true
  | _ => false

/-- Return `some idx` for the highest active lane index in `[0, lanes)`, or `none` if none active. -/
def lastActiveLane (pgVal : BitVec 256) (lanes eBytes : Nat) : Option Nat :=
  let rec go (rem : Nat) : Option Nat :=
    match rem with
    | 0 => none
    | k + 1 => if activePredElem pgVal k eBytes then some k else go k
  go lanes

/-- Evaluate a single active lane for `SveIntBinPredOp`. -/
def evalIntBinPredLane (w : Nat) (op : SveIntBinPredOp) (a b : BitVec 64) : BitVec 64 :=
  let m := laneMask64 w
  match op with
  | .add    => (a + b) &&& m
  | .sub    => (a - b) &&& m
  | .subr   => (b - a) &&& m
  | .mul    => (a * b) &&& m
  | .smulh  => ofIntLane w (intAsr (laneSInt w a * laneSInt w b) w)
  | .umulh  => BitVec.ofNat 64 ((laneUInt w a * laneUInt w b) >>> w) &&& m
  | .smax   => if laneSInt w a >= laneSInt w b then a &&& m else b &&& m
  | .umax   => if laneUInt w a >= laneUInt w b then a &&& m else b &&& m
  | .smin   => if laneSInt w a <= laneSInt w b then a &&& m else b &&& m
  | .umin   => if laneUInt w a <= laneUInt w b then a &&& m else b &&& m
  | .sabd   => ofIntLane w (intAbs (laneSInt w a - laneSInt w b))
  | .uabd   => ofIntLane w (intAbs (Int.ofNat (laneUInt w a) - Int.ofNat (laneUInt w b)))
  | .sdiv   => evalSDivLane w a b
  | .udiv   =>
    let d := laneUInt w b
    if d == 0 then 0#64 else BitVec.ofNat 64 (laneUInt w a / d) &&& m
  | .sdivr  => evalSDivLane w b a
  | .udivr  =>
    let d := laneUInt w a
    if d == 0 then 0#64 else BitVec.ofNat 64 (laneUInt w b / d) &&& m
  | .and    => (a &&& b) &&& m
  | .orr    => (a ||| b) &&& m
  | .eor    => (a ^^^ b) &&& m
  | .bic    => (a &&& ~~~b) &&& m
  | .shadd  => ofIntLane w (intAsr (laneSInt w a + laneSInt w b) 1)
  | .uhadd  => BitVec.ofNat 64 ((laneUInt w a + laneUInt w b) >>> 1) &&& m
  | .srhadd => ofIntLane w (intAsr (laneSInt w a + laneSInt w b + 1) 1)
  | .urhadd => BitVec.ofNat 64 ((laneUInt w a + laneUInt w b + 1) >>> 1) &&& m
  | .shsub  => ofIntLane w (intAsr (laneSInt w a - laneSInt w b) 1)
  | .uhsub  => ofIntLane w (intAsr (Int.ofNat (laneUInt w a) - Int.ofNat (laneUInt w b)) 1)
  | .shsubr => ofIntLane w (intAsr (laneSInt w b - laneSInt w a) 1)
  | .uhsubr => ofIntLane w (intAsr (Int.ofNat (laneUInt w b) - Int.ofNat (laneUInt w a)) 1)
  | .sqadd  => satSignedLane w (laneSInt w a + laneSInt w b)
  | .uqadd  => satUnsignedLane w (Int.ofNat (laneUInt w a) + Int.ofNat (laneUInt w b))
  | .sqsub  => satSignedLane w (laneSInt w a - laneSInt w b)
  | .uqsub  => satUnsignedLane w (Int.ofNat (laneUInt w a) - Int.ofNat (laneUInt w b))
  | .sqsubr => satSignedLane w (laneSInt w b - laneSInt w a)
  | .uqsubr => satUnsignedLane w (Int.ofNat (laneUInt w b) - Int.ofNat (laneUInt w a))
  | .suqadd => satSignedLane w (laneSInt w a + Int.ofNat (laneUInt w b))
  | .usqadd => satUnsignedLane w (Int.ofNat (laneUInt w a) + laneSInt w b)
  | .addp   => (a + b) &&& m
  | .smaxp  => if laneSInt w a >= laneSInt w b then a &&& m else b &&& m
  | .umaxp  => if laneUInt w a >= laneUInt w b then a &&& m else b &&& m
  | .sminp  => if laneSInt w a <= laneSInt w b then a &&& m else b &&& m
  | .uminp  => if laneUInt w a <= laneUInt w b then a &&& m else b &&& m

/-- Whether a `SveIntBinPredOp` is an SVE2 pairwise operation (`ADDP/SMAXP/UMAXP/SMINP/UMINP`). -/
@[inline] def isPairwiseBinPred (op : SveIntBinPredOp) : Bool :=
  match op with
  | .addp | .smaxp | .umaxp | .sminp | .uminp => true
  | _ => false

/-- Evaluate a single active lane for `SveIntUnaryOp`. -/
def evalIntUnaryLane (w : Nat) (op : SveIntUnaryOp) (x : BitVec 64) : BitVec 64 :=
  let m := laneMask64 w
  match op with
  | .abs   => ofIntLane w (intAbs (laneSInt w x))
  | .neg   => ofIntLane w (-(laneSInt w x))
  | .not   => (~~~x) &&& m
  | .cls   => BitVec.ofNat 64 (clsLane w x) &&& m
  | .clz   => BitVec.ofNat 64 (clzLane w x) &&& m
  | .cnt   => BitVec.ofNat 64 (popCountLane w x) &&& m
  | .cnot  => if (x &&& m) == 0#64 then 1#64 else 0#64
  | .sxtb  => ofIntLane w (laneSInt 8 x)
  | .sxth  => ofIntLane w (laneSInt 16 x)
  | .sxtw  => ofIntLane w (laneSInt 32 x)
  | .uxtb  => (x &&& 0xff#64) &&& m
  | .uxth  => (x &&& 0xffff#64) &&& m
  | .uxtw  => (x &&& 0xffffffff#64) &&& m
  | .rbit  => bitReverseLane w x
  | .revb  => subElemReverseLane w 8 x
  | .revh  => subElemReverseLane w 16 x
  | .revw  => subElemReverseLane w 32 x
  | .sqabs => satSignedLane w (intAbs (laneSInt w x))
  | .sqneg => satSignedLane w (-(laneSInt w x))

/-- Evaluate a single active lane for `SveShiftImmPredOp`. -/
def evalShiftImmPredLane (w : Nat) (op : SveShiftImmPredOp) (x : BitVec 64) (sh : Nat) : BitVec 64 :=
  let m := laneMask64 w
  match op with
  | .asr   => evalSimpleShift .asr w x sh
  | .lsr   => evalSimpleShift .lsr w x sh
  | .lsl   => evalSimpleShift .lsl w x sh
  | .asrd  =>
    let sx := laneSInt w x
    let adj := if sx < 0 then sx + Int.ofNat ((1 <<< sh) - 1) else sx
    ofIntLane w (intAsr adj sh)
  | .srshr =>
    let sx := laneSInt w x
    let round : Int := if sh == 0 then 0 else Int.ofNat (1 <<< (sh - 1))
    ofIntLane w (intAsr (sx + round) sh)
  | .urshr =>
    let ux := laneUInt w x
    let round : Nat := if sh == 0 then 0 else 1 <<< (sh - 1)
    BitVec.ofNat 64 ((ux + round) >>> sh) &&& m
  | .sqshl  => satSignedLane w (intShl (laneSInt w x) sh)
  | .uqshl  => satUnsignedLane w (Int.ofNat (laneUInt w x <<< sh))
  | .sqshlu => satUnsignedLane w (intShl (laneSInt w x) sh)

/-- Evaluate an SVE2 variable signed-shift-left (`SRSHL/URSHL/SQSHL/UQSHL/SQRSHL/UQRSHL`) lane.
    Per ARM ASL (`sqshl_z_p_zz` etc.), the shift count is `ShiftSat(SInt(shSrc), esize)`. -/
def evalSve2SignedVarShift (w : Nat) (signed rounding sat : Bool) (val shSrc : BitVec 64) : BitVec 64 :=
  let elem : Int := if signed then laneSInt w val else Int.ofNat (laneUInt w val)
  let sh : Int := shiftSat (laneSInt w shSrc) w
  let res : Int :=
    if sh >= 0 then
      intShl elem sh.toNat
    else
      let rsh : Nat := (-sh).toNat
      if rounding then
        intAsr (elem + Int.ofNat (1 <<< (rsh - 1))) rsh
      else
        intAsr elem rsh
  if sat then
    if signed then satSignedLane w res else satUnsignedLane w res
  else
    ofIntLane w res

/-- Evaluate a single active lane for `SveShiftVecPredOp` (`a = Zdn[e]`, `b = Zm[e]`). -/
def evalShiftVecPredLane (w : Nat) (op : SveShiftVecPredOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .asr     => evalSimpleShift .asr w a (min (laneUInt w b) w)
  | .lsr     => evalSimpleShift .lsr w a (min (laneUInt w b) w)
  | .lsl     => evalSimpleShift .lsl w a (min (laneUInt w b) w)
  | .asrr    => evalSimpleShift .asr w b (min (laneUInt w a) w)
  | .lsrr    => evalSimpleShift .lsr w b (min (laneUInt w a) w)
  | .lslr    => evalSimpleShift .lsl w b (min (laneUInt w a) w)
  | .srshl   => evalSve2SignedVarShift w true  true  false a b
  | .urshl   => evalSve2SignedVarShift w false true  false a b
  | .srshlr  => evalSve2SignedVarShift w true  true  false b a
  | .urshlr  => evalSve2SignedVarShift w false true  false b a
  | .sqshl   => evalSve2SignedVarShift w true  false true  a b
  | .uqshl   => evalSve2SignedVarShift w false false true  a b
  | .sqshlr  => evalSve2SignedVarShift w true  false true  b a
  | .uqshlr  => evalSve2SignedVarShift w false false true  b a
  | .sqrshl  => evalSve2SignedVarShift w true  true  true  a b
  | .uqrshl  => evalSve2SignedVarShift w false true  true  a b
  | .sqrshlr => evalSve2SignedVarShift w true  true  true  b a
  | .uqrshlr => evalSve2SignedVarShift w false true  true  b a

/-- Evaluate a 4-way integer dot product step on wide lane `e` (`zn` at `4*e`, `zm` at `4*sIdx`). -/
def evalDotLane (esize nsize : Nat) (unsigned : Bool)
    (znVal zmVal zdaVal : BitVec 2048) (e sIdx : Nat) : BitVec 64 :=
  let acc0 : BitVec 64 := getZLane64 zdaVal e esize
  let delta : Int := foldNat 4 0 fun i sum =>
    let aRaw := getZLane64 znVal (4 * e + i) nsize
    let bRaw := getZLane64 zmVal (4 * sIdx + i) nsize
    let a : Int := if unsigned then Int.ofNat (laneUInt nsize aRaw) else laneSInt nsize aRaw
    let b : Int := if unsigned then Int.ofNat (laneUInt nsize bRaw) else laneSInt nsize bRaw
    sum + a * b
  (acc0 + ofIntLane esize delta) &&& laneMask64 esize

/-- Evaluate SVE `EXT` byte extraction on `op1` (low `VL` bytes) concatenated with `op2` (high `VL`
    bytes) starting at byte `posBytes`. -/
def evalExtBytes (vlBytes posBytes : Nat) (op1 op2 : BitVec 2048) : BitVec 2048 :=
  if posBytes >= vlBytes then
    op1
  else
    foldNat vlBytes 0#2048 fun b acc =>
      let srcIdx := posBytes + b
      let byteVal :=
        if srcIdx < vlBytes then getZLane64 op1 srcIdx 8
        else getZLane64 op2 (srcIdx - vlBytes) 8
      setZLane64 acc b 8 byteVal

/-- Evaluate `LAST*`/`CLAST*` selected lane index given `last = lastActiveLane` and `isAfter`. -/
@[inline] def selectLastIdx (lanes : Nat) (isAfter : Bool) (last : Option Nat) : Nat :=
  if isAfter then
    match last with
    | none   => 0
    | some l => if l + 1 >= lanes then 0 else l + 1
  else
    match last with
    | none   => lanes - 1
    | some l => l

/-- Evaluate SVE2 unpredicated same-width multiply/high-multiply lane (`Sve2MulUnpredOp`). -/
def evalSve2MulLane (w : Nat) (op : Sve2MulUnpredOp) (a b : BitVec 64) : BitVec 64 :=
  let m := laneMask64 w
  match op with
  | .mul      => (a * b) &&& m
  | .smulh    => ofIntLane w (intAsr (laneSInt w a * laneSInt w b) w)
  | .umulh    => BitVec.ofNat 64 ((laneUInt w a * laneUInt w b) >>> w) &&& m
  | .pmul     => (polyMul128 w a b).truncate 64 &&& m
  | .sqdmulh  =>
    let prod : Int := 2 * laneSInt w a * laneSInt w b
    satSignedLane w (intAsr prod w)
  | .sqrdmulh =>
    let prod : Int := 2 * laneSInt w a * laneSInt w b
    satSignedLane w (intAsr (prod + Int.ofNat (1 <<< (w - 1))) w)

/-- Evaluate SVE2 saturating rounding doubling multiply-add/sub high (`SQRDMLAH`/`SQRDMLSH`). -/
def evalSqrdmlaLane (w : Nat) (isSub : Bool) (acc a b : BitVec 64) : BitVec 64 :=
  let prod : Int := 2 * laneSInt w a * laneSInt w b
  let accShifted : Int := intShl (laneSInt w acc) w
  let res : Int := if isSub then accShifted - prod else accShifted + prod
  satSignedLane w (intAsr (res + Int.ofNat (1 <<< (w - 1))) w)

/-- Evaluate SVE2 saturating doubling multiply-add/sub long (`SQDMLAL*`/`SQDMLSL*`) on wide width `w`
    from narrow width `nw = w / 2` inputs. Saturates the doubled product first, then the sum/diff. -/
def evalSqdmlalLane (w nw : Nat) (isSub : Bool) (acc a b : BitVec 64) : BitVec 64 :=
  let prodSat : Int := laneSInt w (satSignedLane w (2 * laneSInt nw a * laneSInt nw b))
  let accS : Int := laneSInt w acc
  let res : Int := if isSub then accS - prodSat else accS + prodSat
  satSignedLane w res

/-- Evaluate a single lane for SVE2 shift-right-narrow (`SHRNB/T`..`UQRSHRNT`), returning a narrow
    `nsize`-bit result from a wide `wsize = 2 * nsize` input. -/
def evalShiftNarrowLane (nsize wsize : Nat) (op : Sve2ShiftNarrowOp) (elem : BitVec 64) (sh : Nat) :
    BitVec 64 :=
  let m := laneMask64 nsize
  let roundNat : Nat := if sh == 0 then 0 else 1 <<< (sh - 1)
  let roundInt : Int := Int.ofNat roundNat
  match op with
  | .shrnb | .shrnt =>
    BitVec.ofNat 64 (laneUInt wsize elem >>> sh) &&& m
  | .rshrnb | .rshrnt =>
    BitVec.ofNat 64 ((laneUInt wsize elem + roundNat) >>> sh) &&& m
  | .sqshrnb | .sqshrnt =>
    satSignedLane nsize (intAsr (laneSInt wsize elem) sh)
  | .sqrshrnb | .sqrshrnt =>
    satSignedLane nsize (intAsr (laneSInt wsize elem + roundInt) sh)
  | .uqshrnb | .uqshrnt =>
    satUnsignedLane nsize (Int.ofNat (laneUInt wsize elem >>> sh))
  | .uqrshrnb | .uqrshrnt =>
    satUnsignedLane nsize (Int.ofNat ((laneUInt wsize elem + roundNat) >>> sh))
  | .sqshrunb | .sqshrunt =>
    satUnsignedLane nsize (intAsr (laneSInt wsize elem) sh)
  | .sqrshrunb | .sqrshrunt =>
    satUnsignedLane nsize (intAsr (laneSInt wsize elem + roundInt) sh)

/-- Whether a `Sve2ShiftNarrowOp` targets Top (odd) narrow lanes (preserving even lanes). -/
@[inline] def isTopShiftNarrow (op : Sve2ShiftNarrowOp) : Bool :=
  match op with
  | .shrnt | .rshrnt | .sqshrnt | .sqrshrnt | .uqshrnt | .uqrshrnt | .sqshrunt | .sqrshrunt => true
  | _ => false

/-- Evaluate a single lane for SVE2 add/subtract high-half narrow (`ADDHNB/T`..`RSUBHNT`). -/
def evalAddSubNarrowLane (w nw : Nat) (op : Sve2AddSubNarrowOp) (a b : BitVec 64) : BitVec 64 :=
  let u1 : Int := Int.ofNat (laneUInt w a)
  let u2 : Int := Int.ofNat (laneUInt w b)
  let round : Int := if nw == 0 then 0 else Int.ofNat (1 <<< (nw - 1))
  match op with
  | .addhnb | .addhnt   => ofIntLane nw (intAsr (u1 + u2) nw)
  | .raddhnb | .raddhnt => ofIntLane nw (intAsr (u1 + u2 + round) nw)
  | .subhnb | .subhnt   => ofIntLane nw (intAsr (u1 - u2) nw)
  | .rsubhnb | .rsubhnt => ofIntLane nw (intAsr (u1 - u2 + round) nw)

/-- Whether a `Sve2AddSubNarrowOp` targets Top (odd) narrow lanes (preserving even lanes). -/
@[inline] def isTopAddSubNarrow (op : Sve2AddSubNarrowOp) : Bool :=
  match op with
  | .addhnt | .raddhnt | .subhnt | .rsubhnt => true
  | _ => false

/-- Whether a `Sve2ExtractNarrowOp` targets Top (odd) narrow lanes (preserving even lanes). -/
@[inline] def isTopExtractNarrow (op : Sve2ExtractNarrowOp) : Bool :=
  match op with
  | .sqxtnt | .uqxtnt | .sqxtunt => true
  | _ => false

/-- Evaluate SVE2 widening binary op (`Sve2WideBinOp`) across `vlBits`. -/
def evalSve2WideBin (es : SveElemSize) (op : Sve2WideBinOp) (vlBits : Nat)
    (znVal zmVal zdVal : BitVec 2048) : BitVec 2048 :=
  match op with
  | .eorbt =>
    let w := es.bits
    let pairs := vlBits / (2 * w)
    foldNat pairs zdVal fun e acc =>
      let a := getZLane64 znVal (2 * e) w
      let b := getZLane64 zmVal (2 * e + 1) w
      setZLane64 acc (2 * e) w ((a ^^^ b) &&& laneMask64 w)
  | .eortb =>
    let w := es.bits
    let pairs := vlBits / (2 * w)
    foldNat pairs zdVal fun e acc =>
      let a := getZLane64 znVal (2 * e + 1) w
      let b := getZLane64 zmVal (2 * e) w
      setZLane64 acc (2 * e + 1) w ((a ^^^ b) &&& laneMask64 w)
  | .pmullb | .pmullt =>
    let sel : Nat := match op with | .pmullt => 1 | _ => 0
    if es == .B8 then
      -- 128-bit quadword variant (`size = 00`: 64-bit × 64-bit → 128-bit `Q`)
      let quads := vlBits / 128
      foldNat quads 0#2048 fun e acc =>
        let a := getZLane64 znVal (2 * e + sel) 64
        let b := getZLane64 zmVal (2 * e + sel) 64
        let prod := polyMul128 64 a b
        let acc1 := setZLane64 acc (2 * e) 64 (prod.truncate 64)
        setZLane64 acc1 (2 * e + 1) 64 ((prod >>> 64).truncate 64)
    else
      let w := es.bits
      let nw := w / 2
      let lanes := vlBits / w
      foldNat lanes 0#2048 fun e acc =>
        let a := getZLane64 znVal (2 * e + sel) nw
        let b := getZLane64 zmVal (2 * e + sel) nw
        let prod := (polyMul128 nw a b).truncate 64 &&& laneMask64 w
        setZLane64 acc e w prod
  | _ =>
    let w := es.bits
    let nw := w / 2
    if nw == 0 then 0#2048
    else
      let lanes := vlBits / w
      foldNat lanes 0#2048 fun e acc =>
        let res : BitVec 64 :=
          match op with
          | .saddlb   => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e) nw) + laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .saddlt   => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e + 1) nw) + laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .uaddlb   => BitVec.ofNat 64 (laneUInt nw (getZLane64 znVal (2 * e) nw) + laneUInt nw (getZLane64 zmVal (2 * e) nw)) &&& laneMask64 w
          | .uaddlt   => BitVec.ofNat 64 (laneUInt nw (getZLane64 znVal (2 * e + 1) nw) + laneUInt nw (getZLane64 zmVal (2 * e + 1) nw)) &&& laneMask64 w
          | .ssublb   => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e) nw) - laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .ssublt   => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e + 1) nw) - laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .usublb   => ofIntLane w (Int.ofNat (laneUInt nw (getZLane64 znVal (2 * e) nw)) - Int.ofNat (laneUInt nw (getZLane64 zmVal (2 * e) nw)))
          | .usublt   => ofIntLane w (Int.ofNat (laneUInt nw (getZLane64 znVal (2 * e + 1) nw)) - Int.ofNat (laneUInt nw (getZLane64 zmVal (2 * e + 1) nw)))
          | .sabdlb   => ofIntLane w (intAbs (laneSInt nw (getZLane64 znVal (2 * e) nw) - laneSInt nw (getZLane64 zmVal (2 * e) nw)))
          | .sabdlt   => ofIntLane w (intAbs (laneSInt nw (getZLane64 znVal (2 * e + 1) nw) - laneSInt nw (getZLane64 zmVal (2 * e + 1) nw)))
          | .uabdlb   => ofIntLane w (intAbs (Int.ofNat (laneUInt nw (getZLane64 znVal (2 * e) nw)) - Int.ofNat (laneUInt nw (getZLane64 zmVal (2 * e) nw))))
          | .uabdlt   => ofIntLane w (intAbs (Int.ofNat (laneUInt nw (getZLane64 znVal (2 * e + 1) nw)) - Int.ofNat (laneUInt nw (getZLane64 zmVal (2 * e + 1) nw))))
          | .saddwb   => ofIntLane w (laneSInt w (getZLane64 znVal e w) + laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .saddwt   => ofIntLane w (laneSInt w (getZLane64 znVal e w) + laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .uaddwb   => BitVec.ofNat 64 (laneUInt w (getZLane64 znVal e w) + laneUInt nw (getZLane64 zmVal (2 * e) nw)) &&& laneMask64 w
          | .uaddwt   => BitVec.ofNat 64 (laneUInt w (getZLane64 znVal e w) + laneUInt nw (getZLane64 zmVal (2 * e + 1) nw)) &&& laneMask64 w
          | .ssubwb   => ofIntLane w (laneSInt w (getZLane64 znVal e w) - laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .ssubwt   => ofIntLane w (laneSInt w (getZLane64 znVal e w) - laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .usubwb   => ofIntLane w (Int.ofNat (laneUInt w (getZLane64 znVal e w)) - Int.ofNat (laneUInt nw (getZLane64 zmVal (2 * e) nw)))
          | .usubwt   => ofIntLane w (Int.ofNat (laneUInt w (getZLane64 znVal e w)) - Int.ofNat (laneUInt nw (getZLane64 zmVal (2 * e + 1) nw)))
          | .saddlbt  => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e) nw) + laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .ssublbt  => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e) nw) - laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .ssubltb  => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e + 1) nw) - laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .smullb   => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e) nw) * laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .smullt   => ofIntLane w (laneSInt nw (getZLane64 znVal (2 * e + 1) nw) * laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | .umullb   => BitVec.ofNat 64 (laneUInt nw (getZLane64 znVal (2 * e) nw) * laneUInt nw (getZLane64 zmVal (2 * e) nw)) &&& laneMask64 w
          | .umullt   => BitVec.ofNat 64 (laneUInt nw (getZLane64 znVal (2 * e + 1) nw) * laneUInt nw (getZLane64 zmVal (2 * e + 1) nw)) &&& laneMask64 w
          | .sqdmullb => satSignedLane w (2 * laneSInt nw (getZLane64 znVal (2 * e) nw) * laneSInt nw (getZLane64 zmVal (2 * e) nw))
          | .sqdmullt => satSignedLane w (2 * laneSInt nw (getZLane64 znVal (2 * e + 1) nw) * laneSInt nw (getZLane64 zmVal (2 * e + 1) nw))
          | _ => 0#64
        setZLane64 acc e w res

/-- Evaluate SVE2 widening / absolute-difference / rounding-doubling MLA (`Sve2WideMlaOp`). -/
def evalSve2WideMla (es : SveElemSize) (op : Sve2WideMlaOp) (vlBits : Nat)
    (znVal zmVal zdaVal : BitVec 2048) : BitVec 2048 :=
  let w := es.bits
  let m := laneMask64 w
  let lanes := vlBits / w
  match op with
  | .saba | .uaba | .sqrdmlah | .sqrdmlsh =>
    foldNat lanes 0#2048 fun e acc =>
      let a := getZLane64 znVal e w
      let b := getZLane64 zmVal e w
      let d := getZLane64 zdaVal e w
      let res : BitVec 64 :=
        match op with
        | .saba     => (d + ofIntLane w (intAbs (laneSInt w a - laneSInt w b))) &&& m
        | .uaba     => (d + ofIntLane w (intAbs (Int.ofNat (laneUInt w a) - Int.ofNat (laneUInt w b)))) &&& m
        | .sqrdmlah => evalSqrdmlaLane w false d a b
        | .sqrdmlsh => evalSqrdmlaLane w true  d a b
        | _ => d
      setZLane64 acc e w res
  | _ =>
    let nw := w / 2
    if nw == 0 then zdaVal
    else
      foldNat lanes 0#2048 fun e acc =>
        let d := getZLane64 zdaVal e w
        let znB := getZLane64 znVal (2 * e) nw
        let znT := getZLane64 znVal (2 * e + 1) nw
        let zmB := getZLane64 zmVal (2 * e) nw
        let zmT := getZLane64 zmVal (2 * e + 1) nw
        let res : BitVec 64 :=
          match op with
          | .smlalb    => (d + ofIntLane w (laneSInt nw znB * laneSInt nw zmB)) &&& m
          | .smlalt    => (d + ofIntLane w (laneSInt nw znT * laneSInt nw zmT)) &&& m
          | .umlalb    => (d + BitVec.ofNat 64 (laneUInt nw znB * laneUInt nw zmB)) &&& m
          | .umlalt    => (d + BitVec.ofNat 64 (laneUInt nw znT * laneUInt nw zmT)) &&& m
          | .smlslb    => (d - ofIntLane w (laneSInt nw znB * laneSInt nw zmB)) &&& m
          | .smlslt    => (d - ofIntLane w (laneSInt nw znT * laneSInt nw zmT)) &&& m
          | .umlslb    => (d - BitVec.ofNat 64 (laneUInt nw znB * laneUInt nw zmB)) &&& m
          | .umlslt    => (d - BitVec.ofNat 64 (laneUInt nw znT * laneUInt nw zmT)) &&& m
          | .sqdmlalb  => evalSqdmlalLane w nw false d znB zmB
          | .sqdmlalt  => evalSqdmlalLane w nw false d znT zmT
          | .sqdmlslb  => evalSqdmlalLane w nw true  d znB zmB
          | .sqdmlslt  => evalSqdmlalLane w nw true  d znT zmT
          | .sqdmlalbt => evalSqdmlalLane w nw false d znB zmT
          | .sqdmlslbt => evalSqdmlalLane w nw true  d znB zmT
          | .sabalb    => (d + ofIntLane w (intAbs (laneSInt nw znB - laneSInt nw zmB))) &&& m
          | .sabalt    => (d + ofIntLane w (intAbs (laneSInt nw znT - laneSInt nw zmT))) &&& m
          | .uabalb    => (d + ofIntLane w (intAbs (Int.ofNat (laneUInt nw znB) - Int.ofNat (laneUInt nw zmB)))) &&& m
          | .uabalt    => (d + ofIntLane w (intAbs (Int.ofNat (laneUInt nw znT) - Int.ofNat (laneUInt nw zmT)))) &&& m
          | _ => d
        setZLane64 acc e w res

/-- Evaluate SVE2 indexed multiply / MLA / widening multiply(-add) (`Sve2IndexedOp`) within each
    128-bit segment of `Zm`. For widening ops, `es` is the wide destination element size. -/
def evalSve2Indexed (es : SveElemSize) (op : Sve2IndexedOp) (vlBits idx : Nat)
    (znVal zmVal zdVal : BitVec 2048) : BitVec 2048 :=
  let w := es.bits
  let m := laneMask64 w
  let lanes := vlBits / w
  let eltsPerSeg := 128 / w
  match op with
  | .mul | .mla | .mls | .sqdmulh | .sqrdmulh | .sqrdmlah | .sqrdmlsh =>
    foldNat lanes 0#2048 fun e acc =>
      let segBase := e - (e % eltsPerSeg)
      let sIdx := segBase + idx
      let a := getZLane64 znVal e w
      let b := getZLane64 zmVal sIdx w
      let d := getZLane64 zdVal e w
      let res : BitVec 64 :=
        match op with
        | .mul      => (a * b) &&& m
        | .mla      => (d + a * b) &&& m
        | .mls      => (d - a * b) &&& m
        | .sqdmulh  => satSignedLane w (intAsr (2 * laneSInt w a * laneSInt w b) w)
        | .sqrdmulh => satSignedLane w (intAsr (2 * laneSInt w a * laneSInt w b + Int.ofNat (1 <<< (w - 1))) w)
        | .sqrdmlah => evalSqrdmlaLane w false d a b
        | .sqrdmlsh => evalSqrdmlaLane w true  d a b
        | _ => d
      setZLane64 acc e w res
  | _ =>
    let nw := w / 2
    if nw == 0 then 0#2048
    else
      let sel : Nat :=
        match op with
        | .smullt | .umullt | .sqdmullt | .smlalt | .umlalt | .smlslt | .umlslt | .sqdmlalt | .sqdmlslt => 1
        | _ => 0
      foldNat lanes 0#2048 fun e acc =>
        let segBase := e - (e % eltsPerSeg)
        let sIdx := 2 * segBase + idx
        let a := getZLane64 znVal (2 * e + sel) nw
        let b := getZLane64 zmVal sIdx nw
        let d := getZLane64 zdVal e w
        let res : BitVec 64 :=
          match op with
          | .smullb | .smullt     => ofIntLane w (laneSInt nw a * laneSInt nw b)
          | .umullb | .umullt     => BitVec.ofNat 64 (laneUInt nw a * laneUInt nw b) &&& m
          | .sqdmullb | .sqdmullt => satSignedLane w (2 * laneSInt nw a * laneSInt nw b)
          | .smlalb | .smlalt     => (d + ofIntLane w (laneSInt nw a * laneSInt nw b)) &&& m
          | .umlalb | .umlalt     => (d + BitVec.ofNat 64 (laneUInt nw a * laneUInt nw b)) &&& m
          | .smlslb | .smlslt     => (d - ofIntLane w (laneSInt nw a * laneSInt nw b)) &&& m
          | .umlslb | .umlslt     => (d - BitVec.ofNat 64 (laneUInt nw a * laneUInt nw b)) &&& m
          | .sqdmlalb | .sqdmlalt => evalSqdmlalLane w nw false d a b
          | .sqdmlslb | .sqdmlslt => evalSqdmlalLane w nw true  d a b
          | _ => d
        setZLane64 acc e w res

/-- Evaluate horizontal integer/bitwise reduction (`SADDV`/`UADDV`/`SMAXV`/`UMAXV`/`SMINV`/`UMINV`/
    `ORV`/`ANDV`/`EORV`) into a 64-bit scalar value for `V[vd]`. -/
def evalIntReduce (es : SveElemSize) (redOp : SveIntReduceOp) (lanes : Nat)
    (pgVal : BitVec 256) (znVal : BitVec 2048) : BitVec 64 :=
  let w := es.bits
  let m := laneMask64 w
  match redOp with
  | .saddv =>
    let sum : Int := foldNat lanes 0 fun e acc =>
      if activePredElem pgVal e es.bytes then acc + laneSInt w (getZLane64 znVal e w) else acc
    BitVec.ofInt 64 sum
  | .uaddv =>
    let sum : Nat := foldNat lanes 0 fun e acc =>
      if activePredElem pgVal e es.bytes then acc + laneUInt w (getZLane64 znVal e w) else acc
    BitVec.ofNat 64 sum
  | .smaxv =>
    let init : Int := -(Int.ofNat (1 <<< (w - 1)))
    let res : Int := foldNat lanes init fun e acc =>
      if activePredElem pgVal e es.bytes then
        let v := laneSInt w (getZLane64 znVal e w)
        if v > acc then v else acc
      else acc
    ofIntLane w res
  | .umaxv =>
    let res : Nat := foldNat lanes 0 fun e acc =>
      if activePredElem pgVal e es.bytes then
        let v := laneUInt w (getZLane64 znVal e w)
        if v > acc then v else acc
      else acc
    BitVec.ofNat 64 res &&& m
  | .sminv =>
    let init : Int := Int.ofNat ((1 <<< (w - 1)) - 1)
    let res : Int := foldNat lanes init fun e acc =>
      if activePredElem pgVal e es.bytes then
        let v := laneSInt w (getZLane64 znVal e w)
        if v < acc then v else acc
      else acc
    ofIntLane w res
  | .uminv =>
    let init : Nat := (1 <<< w) - 1
    let res : Nat := foldNat lanes init fun e acc =>
      if activePredElem pgVal e es.bytes then
        let v := laneUInt w (getZLane64 znVal e w)
        if v < acc then v else acc
      else acc
    BitVec.ofNat 64 res &&& m
  | .orv =>
    (foldNat lanes 0#64 fun e acc =>
      if activePredElem pgVal e es.bytes then acc ||| getZLane64 znVal e w else acc) &&& m
  | .andv =>
    (foldNat lanes m fun e acc =>
      if activePredElem pgVal e es.bytes then acc &&& getZLane64 znVal e w else acc) &&& m
  | .eorv =>
    (foldNat lanes 0#64 fun e acc =>
      if activePredElem pgVal e es.bytes then acc ^^^ getZLane64 znVal e w else acc) &&& m

end Arith

/-! ## Unified SVE / SVE2 Arithmetic, Permute, & DSP Evaluator -/

/-- Execute SVE / SVE2 Group C (integer ALU, bitwise, shifts, MLA, dot), Group D (compares,
    broadcasts, moves, permutes, table lookups, `SPLICE`/`COMPACT`/`INSR`/`LAST*`/`CLAST*`,
    horizontal integer reductions, `ADR`), and Group E (SVE2 widening, narrowing, DSP, bitwise
    ternary, `XAR`) instructions. Returns `none` for Groups A, B, and F. -/
def execArith? {OsExt VmExt : Type} (op : SveInstr) (s : CpuState OsExt VmExt) :
    Option (CpuState OsExt VmExt) :=
  open Arith in
  match op with
  -- Group C: Integer ALU, Bitwise, Shifts, MLA, Dot

  | .intBinUnpred es binOp zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let m := laneMask64 w
    let res := foldNat lanes 0#2048 fun e acc =>
      let a := getZLane64 znVal e w
      let b := getZLane64 zmVal e w
      let r : BitVec 64 :=
        match binOp with
        | .add   => (a + b) &&& m
        | .sub   => (a - b) &&& m
        | .sqadd => satSignedLane w (laneSInt w a + laneSInt w b)
        | .uqadd => satUnsignedLane w (Int.ofNat (laneUInt w a) + Int.ofNat (laneUInt w b))
        | .sqsub => satSignedLane w (laneSInt w a - laneSInt w b)
        | .uqsub => satUnsignedLane w (Int.ofNat (laneUInt w a) - Int.ofNat (laneUInt w b))
      setZLane64 acc e w r
    some ((s.writeZReg zd res).advancePC)

  | .intBinImm es immOp zdn imm8 sh =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let zdnVal := s.readZReg zdn
    let m := laneMask64 w
    let uimm : Nat := if sh then imm8.toNat <<< 8 else imm8.toNat
    let uimm64 : BitVec 64 := BitVec.ofNat 64 uimm
    let simm : Int := laneSInt 8 (imm8.zeroExtend 64)
    let res := foldNat lanes 0#2048 fun e acc =>
      let a := getZLane64 zdnVal e w
      let r : BitVec 64 :=
        match immOp with
        | .add   => (a + uimm64) &&& m
        | .sub   => (a - uimm64) &&& m
        | .subr  => (uimm64 - a) &&& m
        | .sqadd => satSignedLane w (laneSInt w a + Int.ofNat uimm)
        | .uqadd => satUnsignedLane w (Int.ofNat (laneUInt w a + uimm))
        | .sqsub => satSignedLane w (laneSInt w a - Int.ofNat uimm)
        | .uqsub => satUnsignedLane w (Int.ofNat (laneUInt w a) - Int.ofNat uimm)
        | .smax  => ofIntLane w (if laneSInt w a >= simm then laneSInt w a else simm)
        | .umax  => BitVec.ofNat 64 (if laneUInt w a >= uimm then laneUInt w a else uimm) &&& m
        | .smin  => ofIntLane w (if laneSInt w a <= simm then laneSInt w a else simm)
        | .umin  => BitVec.ofNat 64 (if laneUInt w a <= uimm then laneUInt w a else uimm) &&& m
        | .mul   => ofIntLane w (laneSInt w a * simm)
      setZLane64 acc e w r
    some ((s.writeZReg zdn res).advancePC)

  | .bitBinUnpred bitOp zn zm zd =>
    let res := evalBitVec2048 bitOp (s.readZReg zn) (s.readZReg zm)
    some ((s.writeZReg zd res).advancePC)

  | .bitBinImm bitOp zdn _imm13 mask =>
    let maskVec := replicate64 s.sve.vlQuads mask
    let res := evalBitVec2048 bitOp (s.readZReg zdn) maskVec
    some ((s.writeZReg zdn res).advancePC)

  | .intBinPred es binOp pg zm zdn =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let zdnVal := s.readZReg zdn
    let zmVal := s.readZReg zm
    let pairwise := isPairwiseBinPred binOp
    let res := foldNat lanes 0#2048 fun e acc =>
      let r : BitVec 64 :=
        if activePredElem pgVal e es.bytes then
          if pairwise then
            if e % 2 == 0 then
              evalIntBinPredLane w binOp (getZLane64 zdnVal e w) (getZLane64 zdnVal (e + 1) w)
            else
              evalIntBinPredLane w binOp (getZLane64 zmVal (e - 1) w) (getZLane64 zmVal e w)
          else
            evalIntBinPredLane w binOp (getZLane64 zdnVal e w) (getZLane64 zmVal e w)
        else
          getZLane64 zdnVal e w
      setZLane64 acc e w r
    some ((s.writeZReg zdn res).advancePC)

  | .intUnaryPred es unOp zeroing pg zn zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let initVal := if zeroing then 0#2048 else s.readZReg zd
    let res := foldNat lanes initVal fun e acc =>
      if activePredElem pgVal e es.bytes then
        setZLane64 acc e w (evalIntUnaryLane w unOp (getZLane64 znVal e w))
      else
        acc
    some ((s.writeZReg zd res).advancePC)

  | .intMlaPred es mlaOp pg zn zm zda =>
    -- Matches `SveDecode`: `MLA/MLS` pass `(Zn, Zm, Zda)`, `MAD/MSB` pass `(Za, Zm, Zdn)`.
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let zdaVal := s.readZReg zda
    let m := laneMask64 w
    let res := foldNat lanes 0#2048 fun e acc =>
      let d := getZLane64 zdaVal e w
      let r : BitVec 64 :=
        if activePredElem pgVal e es.bytes then
          let n := getZLane64 znVal e w
          let mv := getZLane64 zmVal e w
          match mlaOp with
          | .mla => (d + n * mv) &&& m
          | .mls => (d - n * mv) &&& m
          | .mad => (n + d * mv) &&& m
          | .msb => (n - d * mv) &&& m
        else
          d
      setZLane64 acc e w r
    some ((s.writeZReg zda res).advancePC)

  | .intDotVec is64 unsigned zn zm zda =>
    let esize := if is64 then 64 else 32
    let nsize := esize / 4
    let lanes := s.sve.vlBits / esize
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let zdaVal := s.readZReg zda
    let res := foldNat lanes 0#2048 fun e acc =>
      setZLane64 acc e esize (evalDotLane esize nsize unsigned znVal zmVal zdaVal e e)
    some ((s.writeZReg zda res).advancePC)

  | .intDotIdx is64 unsigned zn zm zda idx =>
    let esize := if is64 then 64 else 32
    let nsize := esize / 4
    let lanes := s.sve.vlBits / esize
    let eltsPerSeg := 128 / esize
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let zdaVal := s.readZReg zda
    let res := foldNat lanes 0#2048 fun e acc =>
      let segBase := e - (e % eltsPerSeg)
      setZLane64 acc e esize (evalDotLane esize nsize unsigned znVal zmVal zdaVal e (segBase + idx))
    some ((s.writeZReg zda res).advancePC)

  | .shiftImmPred es shOp pg zdn sh =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let zdnVal := s.readZReg zdn
    let res := foldNat lanes zdnVal fun e acc =>
      if activePredElem pgVal e es.bytes then
        setZLane64 acc e w (evalShiftImmPredLane w shOp (getZLane64 zdnVal e w) sh)
      else
        acc
    some ((s.writeZReg zdn res).advancePC)

  | .shiftImmUnpred es dir zn zd sh =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let res := foldNat lanes 0#2048 fun e acc =>
      setZLane64 acc e w (evalSimpleShift dir w (getZLane64 znVal e w) sh)
    some ((s.writeZReg zd res).advancePC)

  | .shiftVecPred es shOp pg zm zdn =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let zdnVal := s.readZReg zdn
    let zmVal := s.readZReg zm
    let res := foldNat lanes zdnVal fun e acc =>
      if activePredElem pgVal e es.bytes then
        let r := evalShiftVecPredLane w shOp (getZLane64 zdnVal e w) (getZLane64 zmVal e w)
        setZLane64 acc e w r
      else
        acc
    some ((s.writeZReg zdn res).advancePC)

  | .shiftWide es dir optPg zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let zdVal := s.readZReg zd
    let pgVal? := optPg.map fun pg => s.readPReg (pg.zeroExtend 4)
    let initAcc := match optPg with | none => 0#2048 | some _ => zdVal
    let res := foldNat lanes initAcc fun e acc =>
      let active : Bool :=
        match pgVal? with
        | none       => true
        | some pgVal => activePredElem pgVal e es.bytes
      if active then
        let sh64 := getZLane64 zmVal ((e * w) / 64) 64
        let sh := min sh64.toNat w
        setZLane64 acc e w (evalSimpleShift dir w (getZLane64 znVal e w) sh)
      else
        acc
    some ((s.writeZReg zd res).advancePC)

  | .sraImm es accOp zn zd sh =>
    let znVal := s.readZReg zn
    let zdVal := s.readZReg zd
    match accOp with
    | .sshllb | .sshllt | .ushllb | .ushllt =>
      let nw := es.bits
      let w := 2 * nw
      if w > 64 then
        some (s.advancePC)
      else
        let lanes := s.sve.vlBits / w
        let sel : Nat := match accOp with | .sshllt | .ushllt => 1 | _ => 0
        let unsigned : Bool := match accOp with | .ushllb | .ushllt => true | _ => false
        let res := foldNat lanes 0#2048 fun e acc =>
          let raw := getZLane64 znVal (2 * e + sel) nw
          let v : Int := if unsigned then Int.ofNat (laneUInt nw raw) else laneSInt nw raw
          setZLane64 acc e w (ofIntLane w (intShl v sh))
        some ((s.writeZReg zd res).advancePC)
    | _ =>
      let w := es.bits
      let m := laneMask64 w
      let lanes := es.lanes s.sve.vlBytes
      let roundNat : Nat := if sh == 0 then 0 else 1 <<< (sh - 1)
      let roundInt : Int := Int.ofNat roundNat
      let res := foldNat lanes 0#2048 fun e acc =>
        let src := getZLane64 znVal e w
        let dst := getZLane64 zdVal e w
        let r : BitVec 64 :=
          match accOp with
          | .ssra  => (dst + ofIntLane w (intAsr (laneSInt w src) sh)) &&& m
          | .usra  => (dst + evalSimpleShift .lsr w src sh) &&& m
          | .srsra => (dst + ofIntLane w (intAsr (laneSInt w src + roundInt) sh)) &&& m
          | .ursra => (dst + (BitVec.ofNat 64 ((laneUInt w src + roundNat) >>> sh) &&& m)) &&& m
          | .sli   =>
            let mask : BitVec 64 := if sh >= w then 0#64 else (m <<< sh) &&& m
            let sval : BitVec 64 := if sh >= w then 0#64 else ((src &&& m) <<< sh) &&& m
            ((dst &&& ~~~mask) &&& m) ||| sval
          | .sri   =>
            let mask : BitVec 64 := if sh >= w then 0#64 else m >>> sh
            let sval : BitVec 64 := if sh >= w then 0#64 else (src &&& m) >>> sh
            ((dst &&& ~~~mask) &&& m) ||| sval
          | _ => dst
        setZLane64 acc e w r
      some ((s.writeZReg zd res).advancePC)

  -- Group D: Compares, Moves, Broadcasts, Permutes, Reductions

  | .intCmpVec es cmpOp pg zn zm pd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let unsigned := isUnsignedCmp cmpOp
    let res := foldNat lanes 0#256 fun e acc =>
      let cond : Bool :=
        if activePredElem pgVal e es.bytes then
          let aRaw := getZLane64 znVal e w
          let bRaw := getZLane64 zmVal e w
          let a : Int := if unsigned then Int.ofNat (laneUInt w aRaw) else laneSInt w aRaw
          let b : Int := if unsigned then Int.ofNat (laneUInt w bRaw) else laneSInt w bRaw
          evalIntCmpCond cmpOp a b
        else
          false
      setPredElem acc e es.bytes cond
    let ps := predTestPState pgVal res lanes es.bytes
    some (((s.writePReg pd res).setPState ps).advancePC)

  | .intCmpImm es cmpOp pg zn imm7 pd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let unsigned := isUnsignedCmp cmpOp
    let imm : Int :=
      if unsigned then Int.ofNat imm7.toNat
      else laneSInt 5 (imm7.zeroExtend 64)
    let res := foldNat lanes 0#256 fun e acc =>
      let cond : Bool :=
        if activePredElem pgVal e es.bytes then
          let aRaw := getZLane64 znVal e w
          let a : Int := if unsigned then Int.ofNat (laneUInt w aRaw) else laneSInt w aRaw
          evalIntCmpCond cmpOp a imm
        else
          false
      setPredElem acc e es.bytes cond
    let ps := predTestPState pgVal res lanes es.bytes
    some (((s.writePReg pd res).setPState ps).advancePC)

  | .intCmpWide es cmpOp pg zn zm pd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let unsigned := isUnsignedCmp cmpOp
    let res := foldNat lanes 0#256 fun e acc =>
      let cond : Bool :=
        if activePredElem pgVal e es.bytes then
          let aRaw := getZLane64 znVal e w
          let bRaw := getZLane64 zmVal ((e * w) / 64) 64
          let a : Int := if unsigned then Int.ofNat (laneUInt w aRaw) else laneSInt w aRaw
          let b : Int := if unsigned then Int.ofNat (laneUInt 64 bRaw) else laneSInt 64 bRaw
          evalIntCmpCond cmpOp a b
        else
          false
      setPredElem acc e es.bytes cond
    let ps := predTestPState pgVal res lanes es.bytes
    some (((s.writePReg pd res).setPState ps).advancePC)

  | .dupImm es zd imm8 sh =>
    let s8 : Int := laneSInt 8 (imm8.zeroExtend 64)
    let imm : Int := if sh then intShl s8 8 else s8
    let res := replicateLane es.bits (es.lanes s.sve.vlBytes) (ofIntLane es.bits imm)
    some ((s.writeZReg zd res).advancePC)

  | .dupm zd _imm13 mask =>
    let res := replicate64 s.sve.vlQuads mask
    some ((s.writeZReg zd res).advancePC)

  | .dupGpr es rn zd =>
    -- `DUP <Zd>.<T>, <R><n|SP>`: `Rn = 31` reads `SP` (ASL `if n == 31 then SP[] else X[n]`).
    let val := s.readReg64 (Reg.fromSPBits rn)
    let res := replicateLane es.bits (es.lanes s.sve.vlBytes) val
    some ((s.writeZReg zd res).advancePC)

  | .dupElem es zn zd idx =>
    let lanes := es.lanes s.sve.vlBytes
    let elem := if idx < lanes then getZLane64 (s.readZReg zn) idx es.bits else 0#64
    let res := replicateLane es.bits lanes elem
    some ((s.writeZReg zd res).advancePC)

  | .index es startIsReg stepIsReg startVal stepVal zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let startI : Int :=
      if startIsReg then laneSInt w (s.readReg64 (Reg.fromZRBits startVal))
      else laneSInt 5 (startVal.zeroExtend 64)
    let stepI : Int :=
      if stepIsReg then laneSInt w (s.readReg64 (Reg.fromZRBits stepVal))
      else laneSInt 5 (stepVal.zeroExtend 64)
    let res := foldNat lanes 0#2048 fun e acc =>
      setZLane64 acc e w (ofIntLane w (startI + Int.ofNat e * stepI))
    some ((s.writeZReg zd res).advancePC)

  | .cpyImm es zeroing pg zd imm8 sh =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg pg
    let s8 : Int := laneSInt 8 (imm8.zeroExtend 64)
    let imm : Int := if sh then intShl s8 8 else s8
    let immLane := ofIntLane w imm
    let initVal := if zeroing then 0#2048 else s.readZReg zd
    let res := foldNat lanes initVal fun e acc =>
      if activePredElem pgVal e es.bytes then setZLane64 acc e w immLane else acc
    some ((s.writeZReg zd res).advancePC)

  | .cpyGpr es pg rn zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    -- `CPY <Zd>.<T>, <Pg>/M, <R><n|SP>`: `Rn = 31` reads `SP` (ASL `if n == 31 then SP[] else X[n]`).
    let val := s.readReg64 (Reg.fromSPBits rn) &&& laneMask64 w
    let res := foldNat lanes (s.readZReg zd) fun e acc =>
      if activePredElem pgVal e es.bytes then setZLane64 acc e w val else acc
    some ((s.writeZReg zd res).advancePC)

  | .cpySimd es pg vn zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let val := s.readVReg64 vn &&& laneMask64 w
    let res := foldNat lanes (s.readZReg zd) fun e acc =>
      if activePredElem pgVal e es.bytes then setZLane64 acc e w val else acc
    some ((s.writeZReg zd res).advancePC)

  | .movprfxUnpred zn zd =>
    some ((s.writeZReg zd (s.readZReg zn)).advancePC)

  | .movprfxPred es zeroing pg zn zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let initVal := if zeroing then 0#2048 else s.readZReg zd
    let res := foldNat lanes initVal fun e acc =>
      if activePredElem pgVal e es.bytes then setZLane64 acc e w (getZLane64 znVal e w) else acc
    some ((s.writeZReg zd res).advancePC)

  | .selVec es pg zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg pg
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let res := foldNat lanes 0#2048 fun e acc =>
      let v :=
        if activePredElem pgVal e es.bytes then getZLane64 znVal e w
        else getZLane64 zmVal e w
      setZLane64 acc e w v
    some ((s.writeZReg zd res).advancePC)

  | .permuteVec es permOp zn zm zd =>
    let w := es.bits
    let pairs := es.lanes s.sve.vlBytes / 2
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let res := foldNat pairs 0#2048 fun p acc =>
      match permOp with
      | .zip1 =>
        let a1 := setZLane64 acc (2 * p) w (getZLane64 znVal p w)
        setZLane64 a1 (2 * p + 1) w (getZLane64 zmVal p w)
      | .zip2 =>
        let a1 := setZLane64 acc (2 * p) w (getZLane64 znVal (pairs + p) w)
        setZLane64 a1 (2 * p + 1) w (getZLane64 zmVal (pairs + p) w)
      | .uzp1 =>
        let a1 := setZLane64 acc p w (getZLane64 znVal (2 * p) w)
        setZLane64 a1 (pairs + p) w (getZLane64 zmVal (2 * p) w)
      | .uzp2 =>
        let a1 := setZLane64 acc p w (getZLane64 znVal (2 * p + 1) w)
        setZLane64 a1 (pairs + p) w (getZLane64 zmVal (2 * p + 1) w)
      | .trn1 =>
        let a1 := setZLane64 acc (2 * p) w (getZLane64 znVal (2 * p) w)
        setZLane64 a1 (2 * p + 1) w (getZLane64 zmVal (2 * p) w)
      | .trn2 =>
        let a1 := setZLane64 acc (2 * p) w (getZLane64 znVal (2 * p + 1) w)
        setZLane64 a1 (2 * p + 1) w (getZLane64 zmVal (2 * p + 1) w)
    some ((s.writeZReg zd res).advancePC)

  | .extDes zdn zm imm8 =>
    let res := evalExtBytes s.sve.vlBytes imm8.toNat (s.readZReg zdn) (s.readZReg zm)
    some ((s.writeZReg zdn res).advancePC)

  | .extCon zn zd imm8 =>
    let res := evalExtBytes s.sve.vlBytes imm8.toNat (s.readZReg zn) (s.readZReg (zn + 1#5))
    some ((s.writeZReg zd res).advancePC)

  | .tbl1 es zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let res := foldNat lanes 0#2048 fun e acc =>
      let idx := laneUInt w (getZLane64 zmVal e w)
      let v := if idx < lanes then getZLane64 znVal idx w else 0#64
      setZLane64 acc e w v
    some ((s.writeZReg zd res).advancePC)

  | .tbl2 es zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let zn0 := s.readZReg zn
    let zn1 := s.readZReg (zn + 1#5)
    let zmVal := s.readZReg zm
    let res := foldNat lanes 0#2048 fun e acc =>
      let idx := laneUInt w (getZLane64 zmVal e w)
      let v :=
        if idx < lanes then getZLane64 zn0 idx w
        else if idx < 2 * lanes then getZLane64 zn1 (idx - lanes) w
        else 0#64
      setZLane64 acc e w v
    some ((s.writeZReg zd res).advancePC)

  | .tbx es zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let res := foldNat lanes (s.readZReg zd) fun e acc =>
      let idx := laneUInt w (getZLane64 zmVal e w)
      if idx < lanes then setZLane64 acc e w (getZLane64 znVal idx w) else acc
    some ((s.writeZReg zd res).advancePC)

  | .splice es _constructive pg zn zm zd =>
    -- Matches `SveDecode`: both destructive and constructive forms normalize to `(s1=zn, s2=zm, dst=zd)`.
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let op1 := s.readZReg zn
    let op2 := s.readZReg zm
    let (res1, count) : BitVec 2048 × Nat :=
      match lastActiveLane pgVal lanes es.bytes with
      | none => (0#2048, 0)
      | some lastIdx =>
        let (accOut, xOut, _) :=
          foldNat (lastIdx + 1) (0#2048, 0, false) fun e st =>
            let (acc, x, started) := st
            let started' := started || activePredElem pgVal e es.bytes
            if started' then
              (setZLane64 acc x w (getZLane64 op1 e w), x + 1, true)
            else
              (acc, x, false)
        (accOut, xOut)
    let res := foldNat (lanes - count) res1 fun e acc =>
      setZLane64 acc (count + e) w (getZLane64 op2 e w)
    some ((s.writeZReg zd res).advancePC)

  | .revVec es zn zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let res := foldNat lanes 0#2048 fun e acc =>
      setZLane64 acc e w (getZLane64 znVal (lanes - 1 - e) w)
    some ((s.writeZReg zd res).advancePC)

  | .unpkVec es unpkOp zn zd =>
    let w := es.bits
    let nw := w / 2
    if nw == 0 then
      some (s.advancePC)
    else
      let lanes := es.lanes s.sve.vlBytes
      let offset : Nat := match unpkOp with | .sunpkhi | .uunpkhi => lanes | _ => 0
      let unsigned : Bool := match unpkOp with | .uunpklo | .uunpkhi => true | _ => false
      let znVal := s.readZReg zn
      let res := foldNat lanes 0#2048 fun e acc =>
        let raw := getZLane64 znVal (e + offset) nw
        let v : BitVec 64 :=
          if unsigned then raw &&& laneMask64 nw
          else ofIntLane w (laneSInt nw raw)
        setZLane64 acc e w v
      some ((s.writeZReg zd res).advancePC)

  | .compact is64 pg zn zd =>
    let es : SveElemSize := if is64 then .D64 else .S32
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let (res, _) :=
      foldNat lanes (0#2048, 0) fun e st =>
        let (acc, x) := st
        if activePredElem pgVal e es.bytes then
          (setZLane64 acc x w (getZLane64 znVal e w), x + 1)
        else
          (acc, x)
    some ((s.writeZReg zd res).advancePC)

  | .insrGpr es rm zdn =>
    let w := es.bits
    let elem := s.readReg64 (Reg.fromZRBits rm) &&& laneMask64 w
    let shifted := (s.readZReg zdn <<< w) ||| elem.zeroExtend 2048
    some ((s.writeZReg zdn shifted).advancePC)

  | .insrSimd es vm zdn =>
    let w := es.bits
    let elem := s.readVReg64 vm &&& laneMask64 w
    let shifted := (s.readZReg zdn <<< w) ||| elem.zeroExtend 2048
    some ((s.writeZReg zdn shifted).advancePC)

  | .lastGpr es isAfter pg zn rd =>
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let idx := selectLastIdx lanes isAfter (lastActiveLane pgVal lanes es.bytes)
    let val := getZLane64 (s.readZReg zn) idx es.bits
    some ((s.writeReg64 (Reg.fromZRBits rd) val).advancePC)

  | .lastSimd es isAfter pg zn vd =>
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let idx := selectLastIdx lanes isAfter (lastActiveLane pgVal lanes es.bytes)
    let val := getZLane64 (s.readZReg zn) idx es.bits
    some ((s.writeVReg64 vd val).advancePC)

  | .clastVec es isAfter pg zm zdn =>
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    match lastActiveLane pgVal lanes es.bytes with
    | none => some (s.advancePC)
    | some l =>
      let idx := selectLastIdx lanes isAfter (some l)
      let val := getZLane64 (s.readZReg zm) idx es.bits
      let res := replicateLane es.bits lanes val
      some ((s.writeZReg zdn res).advancePC)

  | .clastGpr es isAfter pg zm rdn =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let val :=
      match lastActiveLane pgVal lanes es.bytes with
      | none => s.readReg64 (Reg.fromZRBits rdn) &&& laneMask64 w
      | some l =>
        let idx := selectLastIdx lanes isAfter (some l)
        getZLane64 (s.readZReg zm) idx w
    some ((s.writeReg64 (Reg.fromZRBits rdn) val).advancePC)

  | .clastSimd es isAfter pg zm vdn =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let val :=
      match lastActiveLane pgVal lanes es.bytes with
      | none => s.readVReg64 vdn &&& laneMask64 w
      | some l =>
        let idx := selectLastIdx lanes isAfter (some l)
        getZLane64 (s.readZReg zm) idx w
    some ((s.writeVReg64 vdn val).advancePC)

  | .intReduce es redOp pg zn vd =>
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let res64 := evalIntReduce es redOp lanes pgVal (s.readZReg zn)
    some ((s.writeVReg64 vd res64).advancePC)

  | .adr is64 isSigned isUnpacked sh zn zm zd =>
    let esize := if is64 then 64 else 32
    let osize := if isUnpacked then 32 else esize
    let lanes := s.sve.vlBits / esize
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let res := foldNat lanes 0#2048 fun e acc =>
      let base := getZLane64 znVal e esize
      let offRaw := getZLane64 zmVal e esize
      let off : Int :=
        if isSigned then laneSInt osize offRaw
        else Int.ofNat (laneUInt osize offRaw)
      setZLane64 acc e esize (ofIntLane esize (Int.ofNat base.toNat + intShl off sh))
    some ((s.writeZReg zd res).advancePC)

  -- Group E: SVE2 Widening, Narrowing, DSP, Ternary

  | .sve2WideBin es wideOp zn zm zd =>
    let res := evalSve2WideBin es wideOp s.sve.vlBits (s.readZReg zn) (s.readZReg zm) (s.readZReg zd)
    some ((s.writeZReg zd res).advancePC)

  | .sve2WideMla es mlaOp zn zm zda =>
    let res := evalSve2WideMla es mlaOp s.sve.vlBits (s.readZReg zn) (s.readZReg zm) (s.readZReg zda)
    some ((s.writeZReg zda res).advancePC)

  | .sve2Adalp es unsigned pg zn zda =>
    let w := es.bits
    let nw := w / 2
    if nw == 0 then
      some (s.advancePC)
    else
      let m := laneMask64 w
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      let znVal := s.readZReg zn
      let zdaVal := s.readZReg zda
      let res := foldNat lanes zdaVal fun e acc =>
        if activePredElem pgVal e es.bytes then
          let aRaw := getZLane64 znVal (2 * e) nw
          let bRaw := getZLane64 znVal (2 * e + 1) nw
          let a : Int := if unsigned then Int.ofNat (laneUInt nw aRaw) else laneSInt nw aRaw
          let b : Int := if unsigned then Int.ofNat (laneUInt nw bRaw) else laneSInt nw bRaw
          let sum := ofIntLane w (a + b)
          let cur := getZLane64 zdaVal e w
          setZLane64 acc e w ((cur + sum) &&& m)
        else
          acc
      some ((s.writeZReg zda res).advancePC)

  | .sve2MulUnpred es mulOp zn zm zd =>
    let w := es.bits
    let lanes := es.lanes s.sve.vlBytes
    let znVal := s.readZReg zn
    let zmVal := s.readZReg zm
    let res := foldNat lanes 0#2048 fun e acc =>
      setZLane64 acc e w (evalSve2MulLane w mulOp (getZLane64 znVal e w) (getZLane64 zmVal e w))
    some ((s.writeZReg zd res).advancePC)

  | .sve2Indexed es idxOp zn zm zd idx =>
    let res := evalSve2Indexed es idxOp s.sve.vlBits idx (s.readZReg zn) (s.readZReg zm) (s.readZReg zd)
    some ((s.writeZReg zd res).advancePC)

  | .sve2ShiftNarrow es shOp zn zd sh =>
    let nw := es.bits
    let w := 2 * nw
    if w > 64 then
      some (s.advancePC)
    else
      let lanes := s.sve.vlBits / w
      let isTop := isTopShiftNarrow shOp
      let znVal := s.readZReg zn
      let initVal := if isTop then s.readZReg zd else 0#2048
      let res := foldNat lanes initVal fun e acc =>
        let elem := getZLane64 znVal e w
        let r := evalShiftNarrowLane nw w shOp elem sh
        let dstLane := if isTop then 2 * e + 1 else 2 * e
        setZLane64 acc dstLane nw r
      some ((s.writeZReg zd res).advancePC)

  | .sve2AddSubNarrow es narrowOp zn zm zd =>
    let w := es.bits
    let nw := w / 2
    if nw == 0 then
      some (s.advancePC)
    else
      let lanes := s.sve.vlBits / w
      let isTop := isTopAddSubNarrow narrowOp
      let znVal := s.readZReg zn
      let zmVal := s.readZReg zm
      let initVal := if isTop then s.readZReg zd else 0#2048
      let res := foldNat lanes initVal fun e acc =>
        let a := getZLane64 znVal e w
        let b := getZLane64 zmVal e w
        let r := evalAddSubNarrowLane w nw narrowOp a b
        let dstLane := if isTop then 2 * e + 1 else 2 * e
        setZLane64 acc dstLane nw r
      some ((s.writeZReg zd res).advancePC)

  | .sve2ExtractNarrow es extOp zn zd =>
    let w := es.bits
    let nw := w / 2
    if nw == 0 then
      some (s.advancePC)
    else
      let lanes := s.sve.vlBits / w
      let isTop := isTopExtractNarrow extOp
      let znVal := s.readZReg zn
      let initVal := if isTop then s.readZReg zd else 0#2048
      let res := foldNat lanes initVal fun e acc =>
        let elem := getZLane64 znVal e w
        let r : BitVec 64 :=
          match extOp with
          | .sqxtnb | .sqxtnt   => satSignedLane nw (laneSInt w elem)
          | .uqxtnb | .uqxtnt   => satUnsignedLane nw (Int.ofNat (laneUInt w elem))
          | .sqxtunb | .sqxtunt => satUnsignedLane nw (laneSInt w elem)
        let dstLane := if isTop then 2 * e + 1 else 2 * e
        setZLane64 acc dstLane nw r
      some ((s.writeZReg zd res).advancePC)

  | .sve2BitTernary ternOp zn zm zda =>
    -- Matches `SveDecode`: `zn` is `Zk[9:5]` (selector mask), `zm` is `Zm[20:16]`, `zda` is `Zdn[4:0]`.
    let d := s.readZReg zda
    let k := s.readZReg zn
    let m := s.readZReg zm
    let res : BitVec 2048 :=
      match ternOp with
      | .bsl   => (d &&& k) ||| (m &&& ~~~k)
      | .bsl1n => (~~~d &&& k) ||| (m &&& ~~~k)
      | .bsl2n => (d &&& k) ||| (~~~m &&& ~~~k)
      | .nbsl  => ~~~((d &&& k) ||| (m &&& ~~~k))
      | .eor3  => d ^^^ m ^^^ k
      | .bcax  => d ^^^ (m &&& ~~~k)
    some ((s.writeZReg zda res).advancePC)

  | .sve2Xar es zm zdn rot =>
    let w := es.bits
    let m := laneMask64 w
    let lanes := es.lanes s.sve.vlBytes
    let zdnVal := s.readZReg zdn
    let zmVal := s.readZReg zm
    let r := rot % w
    let res := foldNat lanes 0#2048 fun e acc =>
      let x := (getZLane64 zdnVal e w ^^^ getZLane64 zmVal e w) &&& m
      let rotated := if r == 0 then x else ((x >>> r) ||| (x <<< (w - r))) &&& m
      setZLane64 acc e w rotated
    some ((s.writeZReg zdn res).advancePC)

  | _ => none

end Sve

end Arm64
