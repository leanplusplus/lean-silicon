/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Arm64.Trusted.ISA.Syntax
import LeanSilicon.RegAlloc.LinearScan

/-!
  AAPCS64 + Apple Darwin ARM64 ABI configuration for `lean-silicon`.
  Compatible with macOS Apple Silicon, iOS, iPadOS, iOS Simulator, Linux ARM64,
  Android ARM64, and bare-metal AArch64 (`silo-el2`).
  - Reserves `x18` (Apple Darwin platform register & Android ShadowCallStack).
  - Reserves `x16`/`x17` (IP0/IP1 linker veneer scratch registers), `x29` (FP), `x30` (LR), `sp`.
  - Maintains 16-byte `sp` alignment and standard `(x29, x30)` frame chain.
-/

namespace LeanSilicon.Target.ARM64

open _root_.Arm64
open LeanSilicon.RegAlloc

/-- AAPCS64 / Darwin ARM64 integer argument registers (`x0`..`x7`). -/
def argRegs : Array Reg :=
  #[.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]

/-- Dedicated scratch registers kept outside general regalloc (`x9`..`x12`). -/
def scratch0 : Reg := .x9
def scratch1 : Reg := .x10
def scratch2 : Reg := .x11
def scratch3 : Reg := .x12

/-- Intra-procedure-call scratch register used for indirect calls (`blr x16`). -/
def callTargetScratch : Reg := .x16

/-- Caller-saved registers available to linear-scan allocation (`x0`..`x7`, `x8`, `x13`..`x15`). -/
def callerSavedAlloc : Array Reg :=
  #[.x13, .x14, .x15, .x8, .x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]

/-- Callee-saved registers available to linear-scan allocation (`x19`..`x28`). -/
def calleeSavedAlloc : Array Reg :=
  #[.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

/-- All allocatable GPRs (`callerSavedAlloc ++ calleeSavedAlloc`). -/
def allAllocRegs : Array Reg := callerSavedAlloc ++ calleeSavedAlloc

def regIdx? (r : Reg) : Option Nat :=
  allAllocRegs.findIdx? (· == r)

def regOfIdx (idx : Nat) : Reg :=
  allAllocRegs.getD idx .x13

def isCalleeSaved (r : Reg) : Bool :=
  calleeSavedAlloc.contains r

/-- Caller-saved registers zeroed in `@[secret]` function epilogues (all caller-saved except `x0`
    return register; NEVER touches reserved platform register `x18`). -/
def secretClobberRegs : Array Reg :=
  #[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- Linear-scan register pool for AAPCS64 / Darwin ARM64. -/
def arm64PoolConfig : PoolConfig where
  numCaller := callerSavedAlloc.size
  numCallee := calleeSavedAlloc.size
  paramPref := fun i =>
    match argRegs[i]? with
    | some r => regIdx? r
    | none => none

/-- AAPCS64 / Darwin ARM64 floating-point argument registers (`d0`..`d7` / `s0`..`s7`). -/
def fpArgRegs : Array _root_.Arm64.VReg :=
  #[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5]

/-- Maximum AAPCS64 Homogeneous Floating-point Aggregate element count (`4 × f64` in `d0..d3`). -/
def maxHfaCount : Nat := 4

/-- AAPCS64 HFA return registers (`d0..d3`). -/
def hfaReturnRegs : Array _root_.Arm64.VReg :=
  #[0#5, 1#5, 2#5, 3#5]

/-- Byte size of an `f64` HFA (`16` for `CGPoint`/`CGSize`, `32` for `CGRect`/`UIEdgeInsets`). -/
def hfaF64Bytes (count : Nat) : Nat := count * 8

/-- Dedicated FP scratch registers kept outside general regalloc (`d29`, `d30`, `d31`). -/
def fpScratch0 : _root_.Arm64.VReg := 30#5
def fpScratch1 : _root_.Arm64.VReg := 31#5
def fpScratch2 : _root_.Arm64.VReg := 29#5

/-- Caller-saved FP registers available to linear-scan allocation (`d16`..`d28`, `d0`..`d7`). -/
def fpCallerSavedAlloc : Array _root_.Arm64.VReg :=
  #[16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5,
    0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5]

/-- Callee-saved FP registers available to linear-scan allocation (`d8`..`d15`, low 64 bits per AAPCS64). -/
def fpCalleeSavedAlloc : Array _root_.Arm64.VReg :=
  #[8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5]

/-- All allocatable FP registers (`fpCallerSavedAlloc ++ fpCalleeSavedAlloc`). -/
def allFpAllocRegs : Array _root_.Arm64.VReg := fpCallerSavedAlloc ++ fpCalleeSavedAlloc

def fpRegIdx? (r : _root_.Arm64.VReg) : Option Nat :=
  allFpAllocRegs.findIdx? (· == r)

def fpRegOfIdx (idx : Nat) : _root_.Arm64.VReg :=
  allFpAllocRegs.getD idx 16#5

/-- Linear-scan register pool for AAPCS64 / Darwin ARM64 FP registers. -/
def arm64FpPoolConfig : PoolConfig where
  numCaller := fpCallerSavedAlloc.size
  numCallee := fpCalleeSavedAlloc.size
  paramPref := fun i =>
    match fpArgRegs[i]? with
    | some r => fpRegIdx? r
    | none => none

end LeanSilicon.Target.ARM64
