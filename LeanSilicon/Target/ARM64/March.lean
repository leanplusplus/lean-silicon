/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Arm64.Trusted.ISA.Syntax
import LeanSilicon.Target.ARM64.ABI

/-!
  ARM64 architecture levels (`--march`), the atomic read-modify-write sequence emitted at each
  level, and the ARMv8.0-A instruction gate.

  ## Why the ARMv8.0-A loops end in `DMB ISH`

  `LDADDAL` / `SWPAL` are single instructions with acquire *and* release semantics, and the Arm
  memory model gives such an instruction the ordering of a full barrier: everything before it in
  program order is observed before everything after it. An `LDAXR`/`STLXR` pair is weaker. Later
  accesses are ordered after the `LDAXR` load only, not after the `STLXR` store, so in

      str w1, [x]; <ldaxr/stlxr loop on y>; ldr w2, [z]

  the final load may be satisfied before the first store is visible (store buffering).

  `LowIR.atomicSub32` / `atomicFetchAdd32` / `atomicXchg32` carry no ordering annotation, and
  `__ls_atomic_fetch_add32` / `__ls_atomic_xchg32` are exposed to arbitrary Lean code, so the
  backend cannot show that no user relies on the stronger ordering. The uses inside this repository
  (reference-count updates, the `lean_*_once_cold` lock) need only acquire/release, but every loop
  gets the trailing barrier so that `--march` never changes the ordering a program sees. This is
  the same shape as Linux's fully ordered LL/SC atomics. `ISH` covers every PE that shares the
  Lean heap.
-/

namespace LeanSilicon.Target.ARM64

open _root_.Arm64

/-- ARM64 architecture level selected with `--march`. -/
inductive ArmArch where
  /-- Default: the backend may use `FEAT_LSE` atomics (mandatory from ARMv8.1-A). -/
  | lse
  /-- ARMv8.0-A only (e.g. Cortex-A53/A57/A72/A73): exclusive-pair atomics, and every emitted
      instruction must pass `armv80Reject?`. -/
  | armv80
  deriving DecidableEq, Repr, Inhabited

/-- Parse a `--march` value. `armv8-a` is the GCC/Clang spelling of ARMv8.0-A. -/
def parseArmArch (s : String) : Except String ArmArch :=
  match s.trimAscii.toString.toLower with
  | "armv8.0-a" | "armv8-a" => .ok .armv80
  | _ => .error s!"unsupported --march '{s}' (supported: armv8.0-a, armv8-a)"

/-- 32-bit atomic read-modify-write operations the backend emits. -/
inductive Rmw32 where
  | add
  | swp
  deriving DecidableEq, Repr, Inhabited

/-- Holds the new value between `LDAXR` and `STLXR`. `x12` is only ever live inside a single
    spill/address helper, never across the atomic. -/
def rmwNewReg : Reg := scratch3

/-- `STLXR` status register. `x17` (IP1) is never allocated and is used by nothing else. -/
def rmwStatusReg : Reg := .x17

/-- `LDADDAL w10, w11, [x9]` / `SWPAL w10, w11, [x9]`. -/
def lseRmw32 : Rmw32 → Instr
  | .add => .atomicRmw .ADD .W32 true true scratch1 scratch0 scratch2
  | .swp => .atomicRmw .SWP .W32 true true scratch1 scratch0 scratch2

/-- ARMv8.0-A equivalent of `lseRmw32`: address in `x9`, operand in `x10`, old value to `x11`.
    Clobbers `x17` (and `x12` for `add`), both of which `@[secret]` epilogues zero.
    The branch offset is fixed, so relaxation never touches it and nothing can be placed between
    the exclusive pair. -/
def exclRmw32 : Rmw32 → List Instr
  | .add => [
      .ldxr .W32 true scratch0 scratch2,                                -- ldaxr w11, [x9]
      .addSubShift .W32 .ADD rmwNewReg scratch2 scratch1 .LSL 0,        -- add   w12, w11, w10
      .stxr .W32 true rmwStatusReg scratch0 rmwNewReg,                  -- stlxr w17, w12, [x9]
      .cbz .W32 true rmwStatusReg (BitVec.ofInt 64 (-12)),              -- cbnz  w17, .-12
      .barrier 0xB#4 5#3                                                -- dmb   ish
    ]
  | .swp => [
      .ldxr .W32 true scratch0 scratch2,                                -- ldaxr w11, [x9]
      .stxr .W32 true rmwStatusReg scratch0 scratch1,                   -- stlxr w17, w10, [x9]
      .cbz .W32 true rmwStatusReg (BitVec.ofInt 64 (-8)),               -- cbnz  w17, .-8
      .barrier 0xB#4 5#3                                                -- dmb   ish
    ]

/-- Atomic 32-bit RMW on `[x9]` with operand `w10`, old value to `w11`, at level `arch`. -/
def rmw32Instrs (arch : ArmArch) (op : Rmw32) : List Instr :=
  match arch with
  | .lse => [lseRmw32 op]
  | .armv80 => exclRmw32 op

/-- `STLXR` is CONSTRAINED UNPREDICTABLE when the status register overlaps the data or address
    register. -/
theorem exclRmw32_registers_distinct :
    rmwStatusReg ≠ scratch0 ∧ rmwStatusReg ≠ scratch1 ∧ rmwStatusReg ≠ scratch2 ∧
    rmwStatusReg ≠ rmwNewReg ∧ rmwNewReg ≠ scratch0 ∧ rmwNewReg ≠ scratch1 ∧
    rmwNewReg ≠ scratch2 := by decide

/-- The extra scratch registers are outside register allocation and inside the `@[secret]` wipe. -/
theorem exclRmw32_scratch_free_and_wiped :
    allAllocRegs.contains rmwNewReg = false ∧ allAllocRegs.contains rmwStatusReg = false ∧
    secretClobberRegs.contains rmwNewReg = true ∧
    secretClobberRegs.contains rmwStatusReg = true := by decide +kernel

/-! ## ARMv8.0-A gate -/

/-- System registers (`o0:op1:CRn:CRm:op2`) known to exist in ARMv8.0-A, including the GICv3 CPU
    interface registers, which are an optional extension of v8.0. Reads of the `ID_AA64*` space
    (`op0=3, op1=0, CRn=0, CRm=1..7`) are handled in `armv80SysReg`. -/
def armv80SysRegs : List Nat := [
  -- MIDR_EL1, MPIDR_EL1, REVIDR_EL1, CCSIDR_EL1, CLIDR_EL1, AIDR_EL1, CSSELR_EL1, CTR_EL0, DCZID_EL0
  0x4000, 0x4005, 0x4006, 0x4800, 0x4801, 0x4807, 0x5000, 0x5801, 0x5807,
  -- VPIDR_EL2, VMPIDR_EL2
  0x6000, 0x6005,
  -- SCTLR_EL1, ACTLR_EL1, CPACR_EL1, TTBR0_EL1, TTBR1_EL1, TCR_EL1
  0x4080, 0x4081, 0x4082, 0x4100, 0x4101, 0x4102,
  -- SPSR_EL1, ELR_EL1, SP_EL0, SPSel, CurrentEL
  0x4200, 0x4201, 0x4208, 0x4210, 0x4212,
  -- AFSR0_EL1, AFSR1_EL1, ESR_EL1, FAR_EL1, PAR_EL1, MAIR_EL1, AMAIR_EL1, VBAR_EL1, RVBAR_EL1,
  -- RMR_EL1, ISR_EL1, CONTEXTIDR_EL1, TPIDR_EL1, CNTKCTL_EL1
  0x4288, 0x4289, 0x4290, 0x4300, 0x43A0, 0x4510, 0x4518, 0x4600, 0x4601,
  0x4602, 0x4608, 0x4681, 0x4684, 0x4708,
  -- NZCV, DAIF, FPCR, FPSR, DSPSR_EL0, DLR_EL0, TPIDR_EL0, TPIDRRO_EL0
  0x5A10, 0x5A11, 0x5A20, 0x5A21, 0x5A28, 0x5A29, 0x5E82, 0x5E83,
  -- CNTFRQ_EL0, CNTPCT_EL0, CNTVCT_EL0, CNTP_{TVAL,CTL,CVAL}_EL0, CNTV_{TVAL,CTL,CVAL}_EL0
  0x5F00, 0x5F01, 0x5F02, 0x5F10, 0x5F11, 0x5F12, 0x5F18, 0x5F19, 0x5F1A,
  -- SCTLR_EL2, ACTLR_EL2, HCR_EL2, MDCR_EL2, CPTR_EL2, HSTR_EL2, HACR_EL2
  0x6080, 0x6081, 0x6088, 0x6089, 0x608A, 0x608B, 0x608F,
  -- TTBR0_EL2, TCR_EL2, VTTBR_EL2, VTCR_EL2, SPSR_EL2, ELR_EL2, SP_EL1
  0x6100, 0x6102, 0x6108, 0x610A, 0x6200, 0x6201, 0x6208,
  -- AFSR0_EL2, AFSR1_EL2, ESR_EL2, FAR_EL2, HPFAR_EL2, MAIR_EL2, AMAIR_EL2, VBAR_EL2, RVBAR_EL2,
  -- RMR_EL2, TPIDR_EL2
  0x6288, 0x6289, 0x6290, 0x6300, 0x6304, 0x6510, 0x6518, 0x6600, 0x6601, 0x6602, 0x6682,
  -- CNTVOFF_EL2, CNTHCTL_EL2, CNTHP_{TVAL,CTL,CVAL}_EL2
  0x6703, 0x6708, 0x6710, 0x6711, 0x6712,
  -- GICv3: ICC_PMR_EL1, ICC_{IAR0,EOIR0,HPPIR0,BPR0}_EL1, ICC_AP0R0..3_EL1, ICC_AP1R0..3_EL1
  0x4230, 0x4640, 0x4641, 0x4642, 0x4643, 0x4644, 0x4645, 0x4646, 0x4647,
  0x4648, 0x4649, 0x464A, 0x464B,
  -- ICC_{DIR,RPR,SGI1R,ASGI1R,SGI0R}_EL1, ICC_{IAR1,EOIR1,HPPIR1,BPR1,CTLR,SRE,IGRPEN0,IGRPEN1}_EL1
  0x4659, 0x465B, 0x465D, 0x465E, 0x465F,
  0x4660, 0x4661, 0x4662, 0x4663, 0x4664, 0x4665, 0x4666, 0x4667,
  -- ICH_AP0R0..3_EL2, ICH_AP1R0..3_EL2, ICC_SRE_EL2, ICH_{HCR,VTR,MISR,EISR,ELRSR,VMCR}_EL2
  0x6640, 0x6641, 0x6642, 0x6643, 0x6648, 0x6649, 0x664A, 0x664B, 0x664D,
  0x6658, 0x6659, 0x665A, 0x665B, 0x665D, 0x665F,
  -- ICH_LR0..15_EL2
  0x6660, 0x6661, 0x6662, 0x6663, 0x6664, 0x6665, 0x6666, 0x6667,
  0x6668, 0x6669, 0x666A, 0x666B, 0x666C, 0x666D, 0x666E, 0x666F
]

/-- Whether an `MRS`/`MSR` of `sysreg` is architected in ARMv8.0-A. The `ID_AA64*` identification
    space may always be read: v8.0 defines its unallocated encodings as RAZ. -/
def armv80SysReg (isRead : Bool) (sysreg : BitVec 15) : Bool :=
  let n := sysreg.toNat
  (isRead && 0x4008 ≤ n && n ≤ 0x403F) || armv80SysRegs.contains n

/-- `some reason` when `i` is not known to be an ARMv8.0-A instruction, `none` when it is.

    This is an allowlist, so it fails closed: an instruction the backend learns to emit later is
    rejected until it is added here. Optional v8.0 extensions (CRC32, Crypto) and Advanced SIMD
    vector forms, none of which the backend emits, are rejected too. `Arm64.decode` cannot serve
    as this check because the vendored model also decodes later extensions. -/
def armv80Reject? (i : Instr) : Option String :=
  let ok (b : Bool) (why : String) : Option String := if b then none else some why
  let fpType (ftype : BitVec 2) : Bool := ftype == 0#2 || ftype == 1#2
  match i with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .system .. | .udf ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 ..
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp ..
  | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp ..
  | .ldrSimd .. | .strSimd .. | .ldrSimdLit .. | .ldpSimd .. | .stpSimd .. => none
  | .hint imm =>
    ok (imm.toNat ≤ 5) s!"HINT #{imm.toNat} is not NOP/YIELD/WFE/WFI/SEV/SEVL"
  | .barrier crm op2 =>
    -- `CLREX`, `ISB SY`, and `DSB`/`DMB` with a v8.0 option. Excludes `SB`, `SSBB`, `PSSBB`.
    ok (op2 == 2#3 || (op2 == 6#3 && crm == 0xF#4) ||
        ((op2 == 4#3 || op2 == 5#3) && crm.toNat % 4 != 0))
      s!"barrier CRm={crm.toNat} op2={op2.toNat} is not a v8.0 CLREX/DSB/DMB/ISB"
  | .sysReg isRead sysreg _ =>
    ok (armv80SysReg isRead sysreg)
      s!"{if isRead then "MRS" else "MSR"} of system register 0x{String.ofList (Nat.toDigits 16 sysreg.toNat)} (o0:op1:CRn:CRm:op2) is not in the v8.0 list"
  | .fmovGprVec _ ftype rmode opcode _ _ =>
    -- `rmode=3, opcode=6/7` is `FJCVTZS`/`FMOV` half (v8.3/v8.2); `ftype=3` is `FEAT_FP16`.
    ok (fpType ftype && !(rmode == 3#2 && opcode.toNat ≥ 6)) "FEAT_FP16/FEAT_JSCVT conversion"
  | .fpDataProc1 ftype opcode _ _ =>
    -- `opcode=6` is `BFCVT`, `opcode ≥ 16` is `FRINT32*`/`FRINT64*`.
    ok (fpType ftype && opcode.toNat < 16 && opcode != 6#6 && opcode != 13#6)
      "FEAT_FP16/FEAT_BF16/FEAT_FRINTTS operation"
  | .fpDataProc2 ftype .. | .fpCompare ftype .. | .fpImm ftype .. | .fpCondCompare ftype ..
  | .fpCondSelect ftype .. | .fpDataProc3 ftype .. | .fpFixedConv _ ftype .. =>
    ok (fpType ftype) "FEAT_FP16 operation"
  | .atomicRmw .. | .cas .. | .casp .. => some "FEAT_LSE atomic (v8.1)"
  | .msrDitImm .. => some "MSR DIT (FEAT_DIT, v8.4)"
  | .ldapr .. => some "LDAPR (FEAT_LRCPC, v8.3)"
  | .ldapurStlur .. => some "LDAPUR/STLUR (FEAT_LRCPC2, v8.4)"
  | .sve .. => some "SVE"
  | _ => some "not on the v8.0 allowlist"

/-- Instruction gate for level `arch`. -/
def checkArmArch (arch : ArmArch) (i : Instr) : Except String Unit :=
  match arch with
  | .lse => .ok ()
  | .armv80 =>
    match armv80Reject? i with
    | none => .ok ()
    | some why => .error s!"--march armv8.0-a: {why}: {repr i}"

end LeanSilicon.Target.ARM64
