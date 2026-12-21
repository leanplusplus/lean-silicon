-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Series
public import X86.Config.ChipResult

/-! What the fitted x87 functions of all chips share: exact fractions, the reduction of angles,
and the answer that makes the model round as the chip does. -/

@[expose] public section
namespace X86
open Insn
open Extended (one)

structure Ratio where
  top : Int
  bottom : Nat

namespace Ratio

def signed (negative : Bool) (a b : Nat) : Ratio :=
  ⟨if negative then Int.negOfNat a else Int.ofNat a, b⟩

def plus (a places : Nat) : Ratio := signed false a (2 ^ places)
def minus (a places : Nat) : Ratio := signed true a (2 ^ places)

def size (x : Ratio) : Nat := Int.natAbs x.top
def negative (x : Ratio) : Bool := Int.toNat x.top != x.size
def flip (s : Bool) (x : Ratio) : Ratio := signed (x.negative != s) x.size x.bottom

def add (x y : Ratio) : Ratio :=
  ⟨x.top * Int.ofNat y.bottom + y.top * Int.ofNat x.bottom, x.bottom * y.bottom⟩

def mul (x y : Ratio) : Ratio := ⟨x.top * y.top, x.bottom * y.bottom⟩

def div (x y : Ratio) : Ratio :=
  signed (x.negative != y.negative) (x.size * y.bottom) (x.bottom * y.size)

def sub (x y : Ratio) : Ratio := x.add (y.flip true)

/-- Round the magnitude to `bits` bits, over a power of two. -/
def round (mode : RoundMode) (bits : Nat) (x : Ratio) : Ratio :=
  let up := Nat.log2 x.bottom + bits
  let down := Nat.log2 (x.size * 2 ^ up / x.bottom) - (bits - 1)
  let kept := Ieee.roundDiv mode false (x.size * 2 ^ up) (x.bottom * 2 ^ down)
  signed x.negative (kept * 2 ^ (down - up)) (2 ^ (up - down))

def exact (x : Ratio) : ExactResult := .ratio x.negative (x.size * one) x.bottom

/-- Exact for significands of up to 68 bits, which covers every x87 operand. -/
def ofUnits (s : Bool) (u : Nat) : Ratio := (signed s u one).round .nearest 68

end Ratio

/-- The values that a chip rounds. Angles are at most half a right angle, and `low ≤ high`. -/
structure X87Functions where
  sinCos : Ratio → Ratio × Ratio
  /-- The same for FSINCOS. -/
  pairedSinCos : Ratio → Ratio × Ratio
  /-- The tangent is the quotient of the two. -/
  tanParts : Ratio → Ratio × Ratio
  arctan : (low high : Nat) → Ratio
  /-- The rounding of an arctangent before it is added to right angles. -/
  roundAngle : Ratio → Ratio
  f2xm1 : Ratio → Ratio
  log2 : Ratio → Ratio
  log2p1 : Ratio → Ratio
  /-- Whether FSINCOS takes C1 from the cosine rather than the sine. -/
  cosineSetsC1 : Bool

namespace X87Functions
open Ratio (signed plus ofUnits)

/-- The sine of `± u` plus `turns` right angles, from the sine and cosine of what is left after
the nearest whole number of right angles. -/
def sine (parts : Ratio → Ratio × Ratio) (turns : Nat) (s : Bool) (u : Nat) : Ratio :=
  let q := Ieee.roundDiv .nearest false u Series.rightAngle
  let whole := q * Series.rightAngle
  let rest := parts (ofUnits (s != (u <ᵇ whole)) (Extended.distance u whole))
  let k := (if s then 3 * q else q) + turns
  (if k % 2 == 0 then rest.1 else rest.2).flip (2 ≤ᵇ k % 4)

def eighthTurns (k : Nat) : Ratio := signed false (k * Series.rightAngle) (2 * one)

/-- The angle of the point `(± x, y)`. -/
def angle (m : X87Functions) (left : Bool) (x y : Nat) : Ratio :=
  if x <ᵇ y then (eighthTurns 2).add ((m.roundAngle (m.arctan x y)).flip (!left))
  else if left then (eighthTurns 4).sub (m.roundAngle (m.arctan y (max x 1)))
  else m.arctan y (max x 1)

def fpatan (m : X87Functions) : (x y : FloatValue) → Ratio
  | .finite s x, .finite t y => (m.angle s x y).flip t
  | .infinity s, .finite t _ => (m.angle s 1 0).flip t
  | .finite s _, .infinity t => (m.angle s 0 1).flip t
  | .infinity s, .infinity t => (eighthTurns (if s then 3 else 1)).flip t
  | _, _ => plus 0 0

/-- The true value, and the value that the chip rounds. -/
def values (m : X87Functions) : ChipResult → (x y : FloatValue) → Option (ExactResult × Ratio)
  | .sin, .finite s u, _ => some (Series.sin (.finite s u), sine m.sinCos 0 s u)
  | .cos, .finite s u, _ => some (Series.cos (.finite s u), sine m.sinCos 1 s u)
  | .pairedSin, .finite s u, _ => some (Series.sin (.finite s u), sine m.pairedSinCos 0 s u)
  | .pairedCos, .finite s u, _ => some (Series.cos (.finite s u), sine m.pairedSinCos 1 s u)
  | .tan, .finite s u, _ =>
    some (Series.tan (.finite s u), (sine m.tanParts 0 s u).div (sine m.tanParts 1 s u))
  | .exp2m1, .finite s u, _ => some (Series.f2xm1 (.finite s u), m.f2xm1 (ofUnits s u))
  | .atan, x, y => some (Series.fpatan x y, m.fpatan x y)
  | .log2, .finite s u, .finite t v =>
    some (Series.fyl2x (.finite s u) (.finite t v), (m.log2 (ofUnits s u)).mul (ofUnits t v))
  | .log2p1, .finite s u, .finite t v =>
    some (Series.fyl2xp1 (.finite s u) (.finite t v), (m.log2p1 (ofUnits s u)).mul (ofUnits t v))
  | _, _, _ => none

def operand : X87Value → FloatValue
  | .number v _ => v
  | _ => .nan false

def underflows (r : Rounded 80) : Bool := r.raised.contains .underflow || r.value.field 64 15 == 0

/-- The smallest error, in the sense of `Series.near`, that rounds as `wanted`, or 0 if none
does. -/
def step (c : X87Control) (exact : ExactResult) (wanted : Rounded 80) : Bits 5 :=
  let fits := fun (r : Rounded 80) =>
    r.value == wanted.value && (r.up || !wanted.up) && underflows r == underflows wanted
      && r.raised.contains .overflow == wanted.raised.contains .overflow
  let gives := fun (k : Bits 5) =>
    (Series.near c.mode 80 none k.toInt exact).any fun e => fits (Extended.round c [] e)
  ([0#5, 31#5, 1#5, 30#5, 2#5, 29#5, 3#5, 28#5, 4#5].find? gives).getD 0#5

def setsC1 (m : X87Functions) : ChipResult → Bool
  | .pairedSin => !m.cosineSetsC1
  | .pairedCos => m.cosineSetsC1
  | _ => true

/-- The step, plus 32 if C1 is set. The inputs are the control word and the operands. -/
def answer (m : X87Functions) (f : ChipResult) (inputs : List Nat) : Nat :=
  let c := X87Control.ofBits (Bits.ofNat 16 (inputs.getD 0 0))
  let reg := fun i => operand (Extended.unpack (Bits.ofNat 80 (inputs.getD i 0)))
  match m.values f (reg 1) (reg 2) with
  | none => 0
  | some x =>
    let wanted := Extended.round c [] x.2.exact
    (step c x.1 wanted).toNat + (if wanted.up && m.setsC1 f then 32 else 0)

end X87Functions
end X86
