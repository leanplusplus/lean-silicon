/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
/-!
  Floating-point (`Float`, `Float32`, `FloatArray`, int↔float clamping, NaN/Inf, mixed int/FP ABI)
  test fixtures compiled directly by `lean-silicon` on both x86-64 (Rattle SSE2) and ARM64 (DeepMind FP).
-/

namespace LeanSilicon.Test.FloatFixtures

@[noinline] def f64Arith (a b c : Float) : Float :=
  ((a + b) * c - a / b).sqrt + (-c).abs

@[noinline] def f64CmpMask (a b : Float) : UInt64 :=
  let m0 : UInt64 := if a == b then 1 else 0
  let m1 : UInt64 := if a < b then 2 else 0
  let m2 : UInt64 := if a <= b then 4 else 0
  let m3 : UInt64 := if a.isNaN then 8 else 0
  let m4 : UInt64 := if a.isInf then 16 else 0
  let m5 : UInt64 := if a.isFinite then 32 else 0
  m0 ||| m1 ||| m2 ||| m3 ||| m4 ||| m5

@[noinline] def f32RoundTrip (a b : Float32) : Float32 :=
  let s := a + b
  let d : Float := s.toFloat * b.toFloat
  (d.toFloat32 - a) / b

@[noinline] def f32WithLiteral (a b : Float32) : Float32 :=
  ((a + b).toFloat * 1.5).toFloat32 - a

@[noinline] def u64HighBitToF64Bits (x : UInt64) : UInt64 :=
  x.toFloat.toBits

@[noinline] def f64ClampUInt64 (x : Float) : UInt64 :=
  x.toUInt64

@[noinline] def f64ClampInt64 (x : Float) : UInt64 :=
  x.toInt64.toUInt64

@[noinline] def f64ClampUInt8 (x : Float) : UInt64 :=
  x.toUInt8.toUInt64

@[noinline] def mixIntFpHelper (a : UInt64) (x : Float) (b : UInt64) (y : Float) : Float :=
  x * a.toFloat + y * b.toFloat

@[noinline] def testMixAndCallCrossing (a : UInt64) (x : Float) (b : UInt64) (y : Float) : Float :=
  -- `x` and `y` live across a call (tests ARM64 d8..d15 callee-saves & x86-64 XMM spill slots)
  let r1 := mixIntFpHelper a x b y
  let r2 := mixIntFpHelper b y a x
  r1 + r2 + x - y

structure Vec2 where
  x : Float
  y : Float

@[noinline] def vec2NormSq (x y : Float) : Float :=
  let v : Vec2 := { x, y }
  v.x * v.x + v.y * v.y

private def fillFloatArrays (i n : Nat) (a b : FloatArray) : FloatArray × FloatArray :=
  if i >= n then (a, b)
  else
    let fi := (UInt64.ofNat (i + 1)).toFloat
    fillFloatArrays (i + 1) n (a.push fi) (b.push (fi * 2.0))
termination_by n - i

private def dotLoop (j n : Nat) (a b : FloatArray) (acc : Float) : Float :=
  if j >= n then acc
  else dotLoop (j + 1) n a b (acc + a.get! j * b.get! j)
termination_by n - j

@[noinline] def testFloatArrayDot (n : UInt64) : UInt64 :=
  let (a, b) := fillFloatArrays 0 n.toNat (FloatArray.emptyWithCapacity n.toNat) (FloatArray.emptyWithCapacity n.toNat)
  (dotLoop 0 a.size a b 0.0).toUInt64

end LeanSilicon.Test.FloatFixtures
