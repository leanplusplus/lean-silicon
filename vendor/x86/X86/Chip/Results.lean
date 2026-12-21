-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Chip
public import X86.Arith.Scalar
public import X86.Arith.Extended

/-! The results that the manuals leave undefined, as each chip computes them. -/

@[expose] public section
namespace X86
open Insn
namespace Results
variable {n : Nat}

def cleared (f : Flags) : Flags := { Flags.ofBits 0#64 with df := f.df }

/-- Bit `i` counted from the top. -/
def top (x : Bits n) (i : Nat) : Bool := x.bit (n - 1 - i)

/-- A 16-bit shift by more than 16 goes on from the fill into `next`. -/
def longShift (direction : Direction) (fill next : Bits n) (k : Nat) : Bits n :=
  direction.shiftIn fill next (k - n)

def scanFlags (start : Half) (x : Bits n) (f : Flags) : Flags :=
  let index := Bits.ofNat 8 (if x.toNat == 0 then 0 else start.firstSet x)
  { cleared f with pf := (resultFlags index f).pf }

def lowDigitStep (step : Nat) (a : Bits n) (f : Flags) : Nat :=
  if 9 <ᵇ a.field 0 4 || f.af then step else 0

def digitsStep (a : Bits n) (f : Flags) : Nat :=
  lowDigitStep 6 a f + (if 0x99 <ᵇ a.toNat || f.cf then 0x60 else 0)

def plus (a : Bits n) (k : Nat) : Flags → Flags := addFlags a (Bits.ofNat n k) (a + Bits.ofNat n k)

def minus (a : Bits n) (k : Nat) : Flags → Flags := subFlags a (Bits.ofNat n k) (a - Bits.ofNat n k)

def lowDigitFlags (x : Bits n) (f : Flags) : Flags := resultFlags (x &&& 15#n) (cleared f)

/-- OF comes from the first step of a shift. After a shift `b` is the result, or the fill if the
count `k` exceeds the width. -/
def intelFlags (f : Flags) (a b : Bits n) (k : Nat) : ChipResult → Flags
  | .mul | .imul => { resultFlags (a * b) f with zf := false, af := false }
  | .div | .idiv | .bitTest | .rolImm | .rorImm | .controlMove | .modeChange => f
  | .shl => { f with cf := k == n && a.bit 0, af := false, of := top a 0 != top a 1 }
  | .shr => { f with cf := k == n && top a 0, af := false, of := top a 0 }
  | .rol => { f with of := top a 0 != top a 1 }
  | .ror => { f with of := top a 0 != a.bit 0 }
  | .rcl => if k % (n + 1) == 0 then f else { f with of := top a 0 != top a 1 }
  | .rcr => if k % (n + 1) == 0 then f else { f with of := top a 0 != f.cf }
  | .shld =>
    { resultFlags (longShift .left b a k) f with
      cf := b.bit (2 * n - k), af := false, of := top a 0 != top a 1 }
  | .shrd =>
    { resultFlags (longShift .right b a k) f with
      cf := b.bit (k - n - 1), af := false, of := top a 0 != b.bit (n - k) }
  | .bsf => scanFlags .low a f
  | .bsr => scanFlags .high a f
  | .aaa => lowDigitFlags (a + Bits.ofNat n (lowDigitStep 6 a f)) f
  | .aas => lowDigitFlags (a - Bits.ofNat n (lowDigitStep 6 a f)) f
  | .aad => plus (a.slice 0 8) (a.field 8 8 * b.toNat) f
  | _ => cleared f

/-- OF comes from the last step of a shift. A double shift takes CF, and SHLD also OF, from the
shift without the fill. -/
def amdFlags (scanKeeps : Bool) (f : Flags) (a b : Bits n) (k : Nat) : ChipResult → Flags
  | .mul | .imul | .bitTest => f
  | .div | .idiv => { f with pf := false, af := true, zf := false, sf := false }
  | .shl | .shld =>
    { resultFlags (longShift .left b b k) f with
      cf := false, af := true, of := k ≤ᵇ n && (k <ᵇ n && top a k) != top a (k - 1) }
  | .shr | .sar | .ror | .rorImm | .rcr => { f with af := true, of := top b 0 != top b 1 }
  | .shrd =>
    let x := longShift .right b b k
    { resultFlags x f with cf := false, af := true, of := top x 0 != top x 1 }
  | .rol | .rolImm => { f with of := top b 0 != b.bit 0 }
  | .rcl => { f with of := top b 0 != (Direction.left.rotateWithCarry f.cf a k).msb }
  | .bsf => if scanKeeps then f else scanFlags .low a f
  | .bsr => if scanKeeps then f else scanFlags .high a f
  | .tzcnt | .lzcnt => { cleared f with of := f.of }
  | .blsi | .blsmsk | .blsr | .andn | .bzhi => resultFlags a (cleared f)
  | .bextr => { resultFlags a f with af := true, sf := false }
  | .aaa => plus a (lowDigitStep 0x106 a f) f
  | .aas => minus a (lowDigitStep 0x106 a f) f
  | .daa => plus a (digitsStep a f) f
  | .das => minus a (digitsStep a f) f
  | .aad => plus (a.slice 0 8) (a.field 8 8 * b.toNat) f
  | _ => cleared f

/-- The inputs are the old flags, the width, two operands and a count. -/
def flags (chip : Chip) (x : Nat → Nat) (u : ChipResult) : Flags :=
  let f := Flags.ofBits (Bits.ofNat 64 (x 0))
  let a := Bits.ofNat (x 1) (x 2)
  let b := Bits.ofNat (x 1) (x 3)
  if chip.isIntel then intelFlags f a b (x 4) u
  else amdFlags ([Chip.zen1, .zen2, .zen3].contains chip) f a b (x 4) u

/-- Intel continues with the destination, AMD with the fill. -/
def longShiftOn (chip : Chip) (direction : Direction) (a fill k : Nat) : Nat :=
  let next := if chip.isIntel then a else fill
  (longShift direction (Bits.ofNat 16 fill) (Bits.ofNat 16 next) k).toNat

/-- The first NaN in the order Intel adds. Of four lanes: the partner, the lane, their sum, then
the same in the other pair. Of two: the lane, the partner, their sum. -/
def dotNan (width lane : Nat) (term : Nat → Nat) : Option Nat :=
  let t := if width == 32 then Ieee.single else Ieee.double
  let order := if width == 64 then [lane, lane ^^^ 1, 2 + lane]
    else [lane ^^^ 1, lane, 4 + lane, lane ^^^ 3, lane ^^^ 2, 4 + (lane ^^^ 2)]
  (order.map term).find? fun x => Ieee.isNan (Ieee.unpack t Mxcsr.initial (Bits.ofNat t.width x))

def fieldWidth (length : Nat) : Nat := if length == 0 then 64 else length

/-- The number as FBLD loads it. A bad digit counts with its binary value. -/
def rounded : X87Value → Option Nat
  | .number v _ => some (Extended.round X87.initial.control [] (Ieee.exactly v)).value.toNat
  | _ => none

end Results
open Results

/-- The result, given input number `i` as `x i`, in the order that the instruction lists them. -/
def Chip.undefinedResult (chip : Chip) (width : Nat) (x : Nat → Nat) (u : ChipResult) :
    Option Nat :=
  match u with
  | .longShld => some (longShiftOn chip .left (x 0) (x 1) (x 2))
  | .longShrd => some (longShiftOn chip .right (x 0) (x 1) (x 2))
  | .bswap16 => some 0
  | .extrq => some ((Bits.ofNat 64 (x 0)).field (x 3) (fieldWidth (x 2)))
  | .insertq =>
    some ((Bits.ofNat 64 (x 0)).splice (x 3) (Bits.ofNat (fieldWidth (x 2)) (x 1))).toNat
  | .badDecimal => rounded (Extended.ofDecimal (Bits.ofNat 80 (x 0)))
  | .remainderStep => some (x 0 % 32)
  | .dotNan => dotNan width (x 0) fun i => x (i + 1)
  | .leafBeyond =>
    if x 0 == 0 then none else some (if chip.isIntel then x 1 else 0)
  | .failedRandom | .realVerw => none
  | .rcp | .rsqrt | .rcp14 | .rsqrt14 | .rcpBf16 | .rsqrtBf16 | .sin | .cos | .tan | .atan | .exp2m1
  | .log2 | .log2p1 | .pairedSin | .pairedCos
  | .tileSumKeepsDenormal | .bf16FlushesEarly | .bf16DenormalScaled | .bf16InfinityInvalid
  | .bf16ScaleKeepsNan | .bf8SparesInfinity | .hf8SparesInfinity | .biasesAdjacent
  | .biasSkipsDenormal => none
  | .looseFunctions => some 0
  | .logic | .mul | .imul | .div | .idiv | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr | .shld
  | .shrd | .bitTest | .bsf | .bsr | .tzcnt | .lzcnt | .blsi | .blsmsk | .blsr | .andn | .bextr
  | .bzhi | .aaa | .aas | .daa | .das | .aam | .aad | .controlMove | .modeChange | .rolImm
  | .rorImm => some (flags chip x u).toBits.toNat

end X86
