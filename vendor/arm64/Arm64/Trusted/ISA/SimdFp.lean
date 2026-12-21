/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Float

/-!
# AdvSIMD Floating-Point Operations (`Arm64.Trusted.ISA.SimdFp`)

Computable IEEE-754 floating-point primitives used by AdvSIMD scalar and indexed-element
instructions under default `FPCR = 0` (`RNE`, `FZ = 0`, `DN = 0`, `AH = 0`, untrapped `FPSR`
accumulation):

- `fpCompareEQ`, `fpCompareGE`, `fpCompareGT`: ASL `FPCompareEQ`/`GE`/`GT` predicates with flags.
- `fpProcessNaN`: ASL `FPProcessNaN` (`DN = 0`).
- `fpMulX`: ASL `FPMulX` (`±Inf × ±0 = ±2.0`).
- `fpStepFused`: ASL `FPRecipStepFused` (`FRECPS`) and `FPRSqrtStepFused` (`FRSQRTS`).
- `fpRecipEstimate`, `fpRSqrtEstimate`, `fpRecpX`: ASL `FPRecipEstimate` (`FRECPE`),
  `FPRSqrtEstimate` (`FRSQRTE`), and `FPRecpX` (`FRECPX`).
- `fpCvtRoundOdd`: `binary64 → binary32` round-to-odd conversion (`FCVTXN`).
-/

@[expose] public section

namespace Arm64

/-- Positive normal FP constant from `(biasedExp, frac)`. -/
def fpConst (fmt : FpFormat) (biasedExp frac : Nat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packNat false biasedExp frac)

/-- ASL `FPCompareEQ`: `false` on any NaN operand; sets `IOC` only for a signaling NaN. -/
def fpCompareEQ (fmt : FpFormat) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  if fpIsNaN fmt a || fpIsNaN fmt b then
    (false, if fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b then fpsrIOC else 0#32)
  else (fpEq fmt a b, 0#32)

/-- ASL `FPCompareGE`: `false` and `IOC` on any NaN operand. -/
def fpCompareGE (fmt : FpFormat) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
  else (fpEq fmt a b || fpLt fmt b a, 0#32)

/-- ASL `FPCompareGT`: `false` and `IOC` on any NaN operand. -/
def fpCompareGT (fmt : FpFormat) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
  else (fpLt fmt b a, 0#32)

/-- ASL `FPProcessNaN` (`DN = 0`): a signaling NaN is quietened and raises `IOC`. -/
def fpProcessNaN (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  if fpIsSignalingNaN fmt x then
    (x ||| BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1)), fpsrIOC)
  else (x, 0#32)

/-- ASL `FPMulX` (`FPCR = 0`): as `FPMul`, except that `±Inf × ±0` returns `±2.0`
    (`FPTwo(sign1 EOR sign2)`) with no exception. -/
def fpMulX (fmt : FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some r => r
  | none =>
    if (fpIsInf fmt a && fpIsZero fmt b) || (fpIsZero fmt a && fpIsInf fmt b) then
      (BitVec.ofNat fmt.width (fmt.packNat (a.msb != b.msb) (fmt.bias.toNat + 1) 0), 0#32)
    else fpMul fmt .RNE a b

/-- ASL `FPRecipStepFused` (`FRECPS`, `isRsqrt = false`: `2.0 - a * b`) and `FPRSqrtStepFused`
    (`FRSQRTS`, `isRsqrt = true`: `(3.0 - a * b) / 2.0`), each with a single rounding. Per ASL
    `aarch64/functions/fusedrstep/FP{Recip,RSqrt}StepFused`, `op1 = FPNeg(op1, fpcr)` runs before
    `FPUnpack`/`FPProcessNaNs` (flipping the sign bit of a propagated NaN `a` under `FPCR.AH = 0`). -/
def fpStepFused (fmt : FpFormat) (isRsqrt : Bool) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  let na := fpNeg fmt a
  match processNaNs2 fmt na b with
  | some r => r
  | none =>
    let constant : BitVec fmt.width :=
      if isRsqrt then fpConst fmt fmt.bias.toNat (1 <<< (fmt.fracBits - 1))
      else fpConst fmt (fmt.bias + 1).toNat 0
    let signP := na.msb != b.msb
    if (fpIsInf fmt na && fpIsZero fmt b) || (fpIsZero fmt na && fpIsInf fmt b) then
      (constant, 0#32)
    else if fpIsInf fmt na || fpIsInf fmt b then
      (BitVec.ofNat fmt.width (fmt.packInf signP), 0#32)
    else if fpIsZero fmt na || fpIsZero fmt b then
      (constant, 0#32)
    else
      let (_, sig1, e1) := fmt.unpackFinite na.toNat
      let (_, sig2, e2) := fmt.unpackFinite b.toNat
      let (raw, flags) :=
        if isRsqrt then addFiniteDyadic fmt .RNE false 3 (-1) signP (sig1 * sig2) (e1 + e2 - 1)
        else addFiniteDyadic fmt .RNE false 1 1 signP (sig1 * sig2) (e1 + e2)
      (BitVec.ofNat fmt.width raw, flags)

/-- ASL `RecipEstimate(a, FALSE)` for `256 ≤ a < 512`. -/
def recipEstimate (a : Nat) : Nat :=
  let a := a * 2 + 1
  let b := (1 <<< 19) / a
  (b + 1) / 2

/-- ASL `RecipSqrtEstimate(a, FALSE)` for `128 ≤ a < 512`: smallest `b ≥ 512` with
    `a * (b + 1)^2 ≥ 2^28`. -/
def recipSqrtEstimate (a : Nat) : Nat :=
  let a := if a < 256 then a * 2 + 1 else (((a >>> 1) <<< 1) + 1) * 2
  let b := (List.range 512).foldr (fun k acc =>
    let cand := 512 + k
    if a * (cand + 1) * (cand + 1) < (1 <<< 28) then acc else min acc cand) 1024
  (b + 1) / 2

/-- ASL `FPRecipEstimate` (`FRECPE`) for single/double precision under `FPCR = 0`. -/
def fpRecipEstimate (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let (sign, exp, frac) := fmt.unpackRaw x.toNat
  match fmt.unpackFp x with
  | .nan _ => fpProcessNaN fmt x
  | .inf _ => (BitVec.ofNat fmt.width (fmt.packZero sign), 0#32)
  | .zero _ => (BitVec.ofNat fmt.width (fmt.packInf sign), fpsrDZC)
  | .finite .. =>
    if exp == 0 && frac < (1 <<< (fmt.fracBits - 2)) then
      (BitVec.ofNat fmt.width (fmt.packInf sign), fpsrOFC ||| fpsrIXC)
    else
      let fraction : Nat := frac <<< (52 - fmt.fracBits)
      let (e, f) : Int × Nat :=
        if exp == 0 then
          if (fraction >>> 51) % 2 == 0 then (-1, (fraction <<< 2) % (1 <<< 52))
          else (0, (fraction <<< 1) % (1 <<< 52))
        else (Int.ofNat exp, fraction)
      let scaled := 256 + (f >>> 44)
      let estimate := recipEstimate scaled
      let resultExp : Int := 2 * fmt.bias - 1 - e
      let fr : Nat := (estimate % 256) <<< 44
      let (re, fr) : Nat × Nat :=
        if resultExp == 0 then (0, (1 <<< 51) ||| (fr >>> 1))
        else if resultExp == -1 then (0, (1 <<< 50) ||| (fr >>> 2))
        else (resultExp.toNat, fr)
      (BitVec.ofNat fmt.width (fmt.packNat sign re (fr >>> (52 - fmt.fracBits))), 0#32)

/-- ASL `FPRSqrtEstimate` (`FRSQRTE`) for single/double precision under `FPCR = 0`. -/
def fpRSqrtEstimate (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let (sign, exp, frac) := fmt.unpackRaw x.toNat
  match fmt.unpackFp x with
  | .nan _ => fpProcessNaN fmt x
  | .zero _ => (BitVec.ofNat fmt.width (fmt.packInf sign), fpsrDZC)
  | _ =>
    if sign then (BitVec.ofNat fmt.width (defaultNaN fmt), fpsrIOC)
    else if exp == fmt.maxExp then (BitVec.ofNat fmt.width (fmt.packZero false), 0#32)
    else
      let fraction : Nat := frac <<< (52 - fmt.fracBits)
      let (e, f) : Int × Nat :=
        if exp == 0 then
          let lz := 51 - Nat.log2 fraction
          (-Int.ofNat lz, (fraction <<< (lz + 1)) % (1 <<< 52))
        else (Int.ofNat exp, fraction)
      let scaled := if e % 2 == 0 then 256 + (f >>> 44) else 128 + (f >>> 45)
      let resultExp : Int := (3 * fmt.bias - 1 - e) / 2
      let estimate := recipSqrtEstimate scaled
      (BitVec.ofNat fmt.width
        (fmt.packNat false resultExp.toNat (((estimate % 256) <<< 44) >>> (52 - fmt.fracBits))),
       0#32)

/-- ASL `FPRecpX` (`FRECPX`): NaNs processed; otherwise `sign : NOT(exp) : Zeros` with `exp = 0`
    mapping to `maxExp - 1`. -/
def fpRecpX (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let (sign, exp, _) := fmt.unpackRaw x.toNat
  if fpIsNaN fmt x then fpProcessNaN fmt x
  else if exp == 0 then (BitVec.ofNat fmt.width (fmt.packNat sign (fmt.maxExp - 1) 0), 0#32)
  else (BitVec.ofNat fmt.width (fmt.packNat sign (fmt.maxExp - exp) 0), 0#32)

/-- `FCVTXN`: ASL `FPConvert(element, fpcr, FPRounding_ODD, 32)` from `binary64`. -/
def fpCvtRoundOdd (x : BitVec 64) : BitVec 32 × BitVec 32 :=
  let (r, flags) := fpConvert fpFormat64 fpFormat32 .RTZ x
  let r32 : BitVec 32 := BitVec.ofNat 32 r.toNat
  (if (flags &&& fpsrIXC) != 0#32 then r32 ||| 1#32 else r32, flags)

end Arm64
