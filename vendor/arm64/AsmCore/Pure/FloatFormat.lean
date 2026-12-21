/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# IEEE-754 Binary Floating-Point Format Parameters & Unpacking (`AsmCore.Pure.FloatFormat`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: ISA-agnostic IEEE-754 binary floating-point format parameters
  (`FpFormat`, `fpFormat32`, `fpFormat64`), unpacked classification (`UnpackedFp`), and bit-exact
  packing/unpacking/predicate helpers (`FpFormat.{width, maxExp, bias, minExp2, maxExp2, packNat,
  packZero, packInf, packMaxFinite, canonicalQNaN, quietNaN, unpackRaw, isNaNRaw,
  isSignalingNaNRaw, isQuietNaNRaw, isInfRaw, isZeroRaw, unpackFinite, unpackFp}`) shared by
  floating-point ISA semantics and ISA-agnostic specifications.
-/

@[expose] public section

namespace AsmCore

/-- Format parameters for an IEEE-754 binary floating-point format. -/
structure FpFormat where
  expBits  : Nat
  fracBits : Nat
  deriving DecidableEq, Repr, Inhabited, BEq

/-- IEEE-754 single-precision (`binary32`: 8 exponent bits, 23 fraction bits). -/
def fpFormat32 : FpFormat := { expBits := 8, fracBits := 23 }

/-- IEEE-754 double-precision (`binary64`: 11 exponent bits, 52 fraction bits). -/
def fpFormat64 : FpFormat := { expBits := 11, fracBits := 52 }

/-- Architectural category of an unpacked IEEE-754 operand (`FZ = 0`). -/
inductive UnpackedFp where
  | nan (signaling : Bool)
  | inf (sign : Bool)
  | zero (sign : Bool)
  | finite (sign : Bool) (sig : Nat) (exp2 : Int)
  deriving DecidableEq, Repr

namespace FpFormat

/-- Total bit width (`1 + expBits + fracBits`). -/
def width (fmt : FpFormat) : Nat := 1 + fmt.expBits + fmt.fracBits

/-- Maximum biased exponent (`2^expBits - 1`: `255` for binary32, `2047` for binary64). -/
def maxExp (fmt : FpFormat) : Nat := (1 <<< fmt.expBits) - 1

/-- Exponent bias (`2^(expBits - 1) - 1`: `127` for binary32, `1023` for binary64). -/
def bias (fmt : FpFormat) : Int := Int.ofNat ((1 <<< (fmt.expBits - 1)) - 1)

/-- Minimum ULP base-2 exponent (`1 - bias - fracBits`: `-149` for binary32, `-1074` for binary64). -/
def minExp2 (fmt : FpFormat) : Int := 1 - fmt.bias - Int.ofNat fmt.fracBits

/-- Maximum normal ULP base-2 exponent (`(maxExp - 1) - bias - fracBits`: `104` for binary32, `971` for binary64). -/
def maxExp2 (fmt : FpFormat) : Int := Int.ofNat (fmt.maxExp - 1) - fmt.bias - Int.ofNat fmt.fracBits

/-- Pack `(sign, biasedExp, frac)` into a raw `Nat` bit pattern. -/
def packNat (fmt : FpFormat) (sign : Bool) (biasedExp : Nat) (frac : Nat) : Nat :=
  let s := if sign then (1 <<< (fmt.expBits + fmt.fracBits)) else 0
  let e := (biasedExp % (1 <<< fmt.expBits)) <<< fmt.fracBits
  let m := frac % (1 <<< fmt.fracBits)
  s ||| e ||| m

/-- Pack signed zero (`±0.0`). -/
def packZero (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign 0 0

/-- Pack signed infinity (`±Inf`). -/
def packInf (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign fmt.maxExp 0

/-- Pack maximum finite float with given sign (`±maxFinite`). -/
def packMaxFinite (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign (fmt.maxExp - 1) ((1 <<< fmt.fracBits) - 1)

/-- Canonical quiet NaN bit pattern with sign `sign` (`0x7fc00000`/`0x7ff8000000000000` when
    `sign = false`, `0xffc00000`/`0xfff8000000000000` when `sign = true`). -/
def canonicalQNaN (fmt : FpFormat) (sign : Bool) : Nat :=
  fmt.packNat sign fmt.maxExp (1 <<< (fmt.fracBits - 1))

/-- Quiet a NaN bit pattern by setting the MSB of the fraction (`fracBits - 1`). -/
def quietNaN (fmt : FpFormat) (raw : Nat) : Nat :=
  raw ||| (1 <<< (fmt.fracBits - 1))

/-- Extract `(sign, biasedExp, frac)` from a raw `Nat` bit pattern. -/
def unpackRaw (fmt : FpFormat) (raw : Nat) : Bool × Nat × Nat :=
  let sign := ((raw >>> (fmt.expBits + fmt.fracBits)) &&& 1) != 0
  let exp := (raw >>> fmt.fracBits) &&& ((1 <<< fmt.expBits) - 1)
  let frac := raw &&& ((1 <<< fmt.fracBits) - 1)
  (sign, exp, frac)

/-- Check if raw bit pattern is a NaN (`exp == maxExp && frac != 0`). -/
def isNaNRaw (fmt : FpFormat) (raw : Nat) : Bool :=
  let (_, exp, frac) := fmt.unpackRaw raw
  exp == fmt.maxExp && frac != 0

/-- Check if raw bit pattern is a signaling NaN (`exp == maxExp && frac != 0 && quietBit == 0`). -/
def isSignalingNaNRaw (fmt : FpFormat) (raw : Nat) : Bool :=
  let (_, exp, frac) := fmt.unpackRaw raw
  exp == fmt.maxExp && frac != 0 && ((frac >>> (fmt.fracBits - 1)) &&& 1) == 0

/-- Check if raw bit pattern is a quiet NaN (`exp == maxExp && quietBit == 1`). -/
def isQuietNaNRaw (fmt : FpFormat) (raw : Nat) : Bool :=
  let (_, exp, frac) := fmt.unpackRaw raw
  exp == fmt.maxExp && ((frac >>> (fmt.fracBits - 1)) &&& 1) != 0

/-- Check if raw bit pattern is `±Inf` (`exp == maxExp && frac == 0`). -/
def isInfRaw (fmt : FpFormat) (raw : Nat) : Bool :=
  let (_, exp, frac) := fmt.unpackRaw raw
  exp == fmt.maxExp && frac == 0

/-- Check if raw bit pattern is `±0.0` (`exp == 0 && frac == 0`). -/
def isZeroRaw (fmt : FpFormat) (raw : Nat) : Bool :=
  let (_, exp, frac) := fmt.unpackRaw raw
  exp == 0 && frac == 0

/-- Extract `(sign, sig, exp2)` for a finite non-zero float such that value is `(-1)^sign * sig * 2^exp2`. -/
def unpackFinite (fmt : FpFormat) (raw : Nat) : Bool × Nat × Int :=
  let (sign, exp, frac) := fmt.unpackRaw raw
  if exp == 0 then
    (sign, frac, fmt.minExp2)
  else
    (sign, (1 <<< fmt.fracBits) ||| frac, Int.ofNat exp - fmt.bias - Int.ofNat fmt.fracBits)

/-- Unpack a `fmt.width`-bit IEEE-754 float into its exact architectural category. -/
def unpackFp (fmt : FpFormat) (x : BitVec fmt.width) : UnpackedFp :=
  let raw := x.toNat
  let (sign, exp, frac) := fmt.unpackRaw raw
  if exp == fmt.maxExp then
    if frac == 0 then .inf sign
    else .nan (((frac >>> (fmt.fracBits - 1)) &&& 1) == 0)
  else if exp == 0 && frac == 0 then
    .zero sign
  else
    let (s, sig, exp2) := fmt.unpackFinite raw
    .finite s sig exp2

end FpFormat

end AsmCore
