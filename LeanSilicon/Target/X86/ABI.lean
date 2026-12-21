/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import X86
import LeanSilicon.RegAlloc.LinearScan

namespace LeanSilicon.Target.X86_64

open _root_.X86
open LeanSilicon.RegAlloc

instance : Inhabited _root_.X86.Gpr := ⟨.rax⟩

/-- SysV AMD64 integer argument registers (up to 6 register arguments). -/
def sysvArgRegs : Array Gpr := #[.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Dedicated scratch/fixed registers kept out of general register allocation so lowering
    always has free temps for spills, parallel-move cycles, `div` (`rdx:rax`), and shifts (`cl`). -/
def scratch0 : Gpr := .rax
def scratch1 : Gpr := .rcx
def scratch2 : Gpr := .rdx

/-- Caller-saved registers available to linear-scan allocation (does not include `rax`/`rcx`/`rdx`). -/
def callerSavedAlloc : Array Gpr := #[.r10, .r11, .rdi, .rsi, .r8, .r9]

/-- Callee-saved registers available to linear-scan allocation (frame pointer `rbp` reserved). -/
def calleeSavedAlloc : Array Gpr := #[.rbx, .r12, .r13, .r14, .r15]

/-- All allocatable registers (`callerSavedAlloc ++ calleeSavedAlloc`). -/
def allAllocRegs : Array Gpr := callerSavedAlloc ++ calleeSavedAlloc

def gprIdx? (r : Gpr) : Option Nat :=
  allAllocRegs.findIdx? (· == r)

def regOfIdx (idx : Nat) : Gpr :=
  allAllocRegs.getD idx .r10

def isCalleeSaved (r : Gpr) : Bool :=
  calleeSavedAlloc.contains r

/-- Caller-saved registers to zero in `@[secret]` function epilogues (all caller-saved except `rax` return). -/
def secretClobberRegs : Array Gpr := #[.rcx, .rdx, .rdi, .rsi, .r8, .r9, .r10, .r11]

/-- Linear-scan register pool for SysV AMD64. -/
def sysvPoolConfig : PoolConfig where
  numCaller := callerSavedAlloc.size
  numCallee := calleeSavedAlloc.size
  paramPref := fun i =>
    match sysvArgRegs[i]? with
    | some r => gprIdx? r
    | none => none

/-- SysV AMD64 floating-point argument registers (`xmm0`..`xmm7`). -/
def sysvFpArgRegs : Array _root_.X86.VReg :=
  #[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5]

/-- Dedicated FP scratch registers kept out of linear-scan allocation (`xmm14`, `xmm15`). -/
def fpScratch0 : _root_.X86.VReg := 14#5
def fpScratch1 : _root_.X86.VReg := 15#5

/-- Caller-saved XMM registers available to linear-scan allocation (`xmm0`..`xmm13`).
    SysV AMD64 defines zero callee-saved XMM registers. -/
def fpCallerSavedAlloc : Array _root_.X86.VReg :=
  #[8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5]

def xmmIdx? (r : _root_.X86.VReg) : Option Nat :=
  fpCallerSavedAlloc.findIdx? (· == r)

def xmmOfIdx (idx : Nat) : _root_.X86.VReg :=
  fpCallerSavedAlloc.getD idx 8#5

/-- Linear-scan register pool for SysV AMD64 XMM registers. -/
def sysvFpPoolConfig : PoolConfig where
  numCaller := fpCallerSavedAlloc.size
  numCallee := 0
  paramPref := fun i =>
    match sysvFpArgRegs[i]? with
    | some r => xmmIdx? r
    | none => none

/-- Standard portable x86-64 dialect for `X86.encode`: Intel 64-bit with `cmov` + baseline SSE/SSE2. -/
def targetCpu : X86.CpuModel where
  vendor := .intel
  cpuid _ _ := ⟨0#32, 0#32, 0#32, 0#32⟩
  result _ n _ := 0#n
  lacksMsr _ := true
  features f := f == .cmov || f == .sse || f == .sse2 || f == .rdrand
  vmx := .absent

def targetDialect : X86.Decode.Dialect where
  cpu := targetCpu
  mode := .long64
  apxEnabled := false
  allSegments := false

end LeanSilicon.Target.X86_64
