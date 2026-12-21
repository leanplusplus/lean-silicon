/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Init.Data.CT

/-!
  Real Lean 4 `@[secret]` and scalar functions compiled directly from `LCNF.Decl .impure`
  by `LeanSilicon.Frontend.ImpureBridge` (AGPL-3.0-or-later, zero Clang).
-/

namespace LeanSilicon.Test.Fixtures

/-- Constant-time equality on four 64-bit limbs (8 SysV AMD64 parameters: 6 reg + 2 stack). -/
@[secret, noinline]
def ctEq4 (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : UInt64 :=
  CT.isZero64 ((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3))

/-- Constant-time conditional select from a boolean bit (`bit != 0 ? x : y`). -/
@[secret, noinline]
def selectBit (bit x y : UInt64) : UInt64 :=
  CT.select64 (CT.mask64 bit) x y

/-- Constant-time conditional select from an all-ones/all-zeros mask. -/
@[secret, noinline]
def selectMask (mask x y : UInt64) : UInt64 :=
  CT.select64 mask x y

/-- Constant-time 64-bit add-with-carry bit (returns 0 or 1). -/
@[secret, noinline]
def carryOf (a b s : UInt64) : UInt64 :=
  ((a &&& b) ||| ((a ||| b) &&& ~~~s)) >>> 63

/-- Non-secret arithmetic + bitwise kernel exercising shifts, multiplies, and 3-arg calls. -/
@[noinline]
def mix64 (a b c : UInt64) : UInt64 :=
  let x := (a + b) * 0x9E3779B97F4A7C15
  let y := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  y ^^^ c

/-- Deliberately leaky branch on a secret value (must be rejected by `LowIR.Check` and `lean-bincheck`). -/
@[noinline]
def leakyBranch (a b : UInt64) : UInt64 :=
  if a == b then 1 else 0

/-- Tail-recursive scalar loop compiled directly from Lean `LCNF.Decl .impure`. -/
@[noinline]
def iterMix (acc count : UInt64) : UInt64 :=
  if h : count == 0 then acc
  else iterMix ((acc ^^^ count) * 0x100000001b3) (count - 1)
termination_by count.toNat
decreasing_by
  have hne : count.toNat ≠ 0 := by
    intro h0
    have heq : count = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
    simp [heq] at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hle : (1 : UInt64) ≤ count := by
    rw [UInt64.le_iff_toNat_le]
    omega
  rw [UInt64.toNat_sub_of_le count 1 hle]
  omega

/-- `@[secret]` + `@*` stack-allocated 256-bit vault key (mirrors `silo-el2/SiloEl2.lean`). -/
@[secret]
structure VaultKey where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

@[secret, noinline]
def VaultKey.ctEq (a b : @& VaultKey) : UInt64 :=
  let d := (a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3)
  declassify% "vault pin verification verdict" (CT.isZero64 d)

@[secret, noinline]
def checkVaultPin (w0 w1 w2 w3 : UInt64) : UInt64 :=
  let expected : @* VaultKey := ⟨0x53494C4F5F4B4559, 0x323032365F454C32, 0x41524D36345F5049, 0x58454C5F50524F21⟩
  let entered  : @* VaultKey := ⟨w0, w1, w2, w3⟩
  VaultKey.ctEq entered expected

end LeanSilicon.Test.Fixtures
