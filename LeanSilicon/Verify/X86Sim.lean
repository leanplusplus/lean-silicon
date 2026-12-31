/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import X86
import LeanSilicon.Target.X86.ABI
import LeanSilicon.Target.X86.Emit

/-!
  In-process formal x86-64 simulator over Rattle's `X86` model.
  Decodes emitted `.text` bytes via `X86.decode targetDialect` and steps them directly
  using `X86.Instr.dispatch` on a flat 64-bit address space, plus instantiates
  `X86.subsetMonotone` for lifting subset proofs to the full x86-64 machine.
-/

namespace LeanSilicon.Verify.X86Sim

open _root_.X86
open LeanSilicon.Target.X86_64

/-- Flat byte-addressed memory for bare-metal 64-bit simulation and proofs. -/
abbrev FlatMem := BitVec 64 → BitVec 8

def writeByte (mem : FlatMem) (addr : BitVec 64) (b : BitVec 8) : FlatMem :=
  fun a => if a == addr then b else mem a

def writeBytesAt (mem : FlatMem) (base : BitVec 64) (bs : ByteArray) : FlatMem :=
  fun a =>
    let off := (a - base).toNat
    if h : off < bs.size then BitVec.ofNat 8 bs[off].toNat else mem a

def writeU64LE (mem : FlatMem) (addr : BitVec 64) (v : UInt64) : FlatMem := Id.run do
  let mut m := mem
  for i in [0:8] do
    let b := BitVec.ofNat 8 ((v.toNat >>> (8 * i)) &&& 0xFF)
    m := writeByte m (addr + BitVec.ofNat 64 i) b
  return m

def readU64LE (mem : FlatMem) (addr : BitVec 64) : UInt64 := Id.run do
  let mut v : Nat := 0
  for i in [0:8] do
    let b := (mem (addr + BitVec.ofNat 64 i)).toNat
    v := v ||| (b <<< (8 * i))
  return UInt64.ofNat v

/-- Construct a clean 64-bit flat-mode `X86.Regs` state with `rip` and a GPR map. -/
def makeBareRegs (gprFn : Gpr → Bits 64) (rip : Bits 64)
    (flags : Flags := { cf := false, pf := false, af := false, zf := false,
                        sf := false, of := false, df := false }) : Regs :=
  let data := Segment.flatData (.ofBits 0x10#16) ring0
  { gpr := Table.ofFn gprFn
    vec := .const 0#512
    mask := .const 0#64
    rip := rip
    flags := flags
    systemFlags := SystemFlags.ofBits 0#64
    mxcsr := .initial
    pkru := 0#32
    ssp := 0#64
    x87 := .initial
    tiles := .initial
    cs := Segment.flatCode64 (.ofBits 0x08#16) ring0
    ss := data, ds := data, es := data, fs := data, gs := data
    ldtr := .empty (.null ring0)
    tr := ⟨⟨.null ring0, ⟨0#64, 0xFFFF#32⟩, 0x8B#16⟩, .b32⟩
    gdtr := ⟨0#64, 0#16⟩
    idtr := ⟨0#64, 0#16⟩
    cpl := ring0
    cr0 := { Cr0.ofBits 0#64 with pe := true, pg := true, ne := true }
    cr2 := 0#64
    cr3 := Cr3.ofBits 0#64
    cr4 := { Cr4.ofBits 0#64 with pae := true }
    cr8 := 0#4
    xcr0 := (Xcr0.ofBits 1#64).get (by decide)
    efer := Efer.known 0x0500#64
    debug := .initial
    xss := 0#64
    xfd := 0#64
    xfdErr := 0#64
    pkrs := 0#32
    uintr := .initial
    virt := .initial
    pasid := 0#64
    userMsrCtl := 0#64
    star := Star.ofBits 0#64
    lstar := 0#64
    cstar := 0#64
    fmask := 0#64
    kernelGsBase := 0#64
    sysenter := ⟨.null ring0, 0#64, 0#64, 0#16⟩
    tscAux := 0#32
    tscAdjust := 0#64
    cet := .initial
    fred := .initial
    pat := 0x0007040600070406#64
    hidden := .initial }

theorem makeBareRegs_in64BitMode (gprFn : Gpr → Bits 64) (rip : Bits 64) :
    (makeBareRegs gprFn rip).in64BitMode = true := rfl

theorem makeBareRegs_runsPlainly (gprFn : Gpr → Bits 64) (rip : Bits 64) :
    (makeBareRegs gprFn rip).runsPlainly = true := rfl

theorem makeBareRegs_consistent (gprFn : Gpr → Bits 64) (rip : Bits 64) :
    (makeBareRegs gprFn rip).consistent = true := rfl

/-- Instantiation of Rattle's `X86.subsetMonotone` lifting any scalar subset proof to the full
    x86-64 machine (`X86.x86 cfg`). -/
theorem subset_to_full_x86 (small : InstrSet) (cfg : Config 1)
    (interrupts : ApicMessage → Bool)
    (r : ((x86 cfg).closed interrupts).Run)
    (hDefined : ((x86Within small cfg).closed interrupts).Defined (r.state 0)) :
    ∃ q : ((x86Within small cfg).closed interrupts).Run,
      q.state 0 = r.state 0 ∧
      q.label = r.label ∧
      (∀ t, (q.state t).EqUpToRest (r.state t)) ∧
      (Fair r.state r.label → Fair q.state q.label) :=
  subsetMonotone 1 small (fun _ _ _ => true) cfg interrupts r (fun _ _ _ _ => rfl) hDefined

/-- Streaming prefix runner for Rattle's `X86.Decode.Parser`. -/
def runParserPrefix (fuel : Nat) (p : Decode.Parser _root_.X86.Instr)
    (mem : FlatMem) (rip : BitVec 64) (consumed : Nat) : Option (_root_.X86.Instr × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p with
    | .ret i => some (i, consumed)
    | .next k =>
      let b := mem (rip + BitVec.ofNat 64 consumed)
      runParserPrefix fuel' (k b) mem rip (consumed + 1)
    | .mayReject _ _ | .reserved _ _ | .invalid | .tooLong | .unmodelled => none

def decodeAtMem (mem : FlatMem) (rip : BitVec 64) : Option (_root_.X86.Instr × Nat) :=
  runParserPrefix 32 (_root_.X86.decode targetDialect) mem rip 0

def applyBytesFlat (mem : FlatMem) (bytes : Bytes) : FlatMem :=
  bytes.foldl (fun m (a, b) => writeByte m (BitVec.ofNat 64 a) b) mem

/-- Execute one Rattle `X86.Prog` deterministically on flat memory with oracle answers `choiceAns`/`anyAns`. -/
def runProgFlat (choiceAns : Choice → Bool) (anyAns : Nat → Nat) :
    Prog Regs → FlatMem → Option (Regs × FlatMem)
  | .ret r, mem => some (r, mem)
  | .exit _, _ => none
  | .ask q k, mem =>
    match q with
    | .any bound => runProgFlat choiceAns anyAns (k (anyAns bound)) mem
    | .choice d => runProgFlat choiceAns anyAns (k (choiceAns d)) mem
    | .translate la _ => runProgFlat choiceAns anyAns (k (.ok la.toNat)) mem
    | .translatePhysical a _ => runProgFlat choiceAns anyAns (k (.ok a)) mem
    | .fetch loc =>
      let bs := loc.map fun a => mem (BitVec.ofNat 64 a)
      runProgFlat choiceAns anyAns (k (some bs)) mem
    | .load loc =>
      let bs := loc.map fun a => mem (BitVec.ofNat 64 a)
      let val : loc.Value := Bits.ofBytes (8 * loc.length) bs
      runProgFlat choiceAns anyAns (k val) mem
    | .store _ bytes =>
      runProgFlat choiceAns anyAns (k ()) (applyBytesFlat mem bytes)
    | .fence _ | .changeTlb _ =>
      runProgFlat choiceAns anyAns (k ()) mem
    | _ => none

/-- Step one instruction via `X86.Instr.dispatch` starting from `(r, mem)` after setting `rip := nextRip`. -/
def stepInstrFlat (choiceAns : Choice → Bool) (anyAns : Nat → Nat)
    (i : _root_.X86.Instr) (r : Regs) (nextRip : BitVec 64) (mem : FlatMem) :
    Option (Regs × FlatMem) :=
  runProgFlat choiceAns anyAns
    ((_root_.X86.Instr.dispatch i).run targetCpu { r with rip := nextRip }) mem

/-- Step one decoded instruction directly from flat RAM at `r.rip`. -/
def stepMem (choiceAns : Choice → Bool) (anyAns : Nat → Nat) (r : Regs) (mem : FlatMem) :
    Option (Regs × FlatMem) := do
  let (i, len) ← decodeAtMem mem r.rip
  stepInstrFlat choiceAns anyAns i r (r.rip + BitVec.ofNat 64 len) mem

/-- Verify every instruction in `ef.insns` decodes back cleanly via Rattle's `X86.decodeBytes`. -/
def checkEncodeRoundTrip (ef : EmittedFunc) : Except String Nat := do
  for ins in ef.insns do
    match _root_.X86.decodeBytes targetDialect ins.bytes with
    | some _ => pure ()
    | none => throw s!"decodeBytes failed at offset {ins.offset} in {ef.name}"
  return ef.insns.size

/-- Execute a self-contained emitted function (no unresolved external relocations) from raw
    bytes on Rattle's `X86` model under the SysV AMD64 ABI (`args` in `rdi..r9` + stack). -/
def runFuncOnX86 (ef : EmittedFunc) (args : Array UInt64)
    (initMem : FlatMem := fun _ => 0#8) (maxSteps : Nat := 10000)
    (choiceAns : Choice → Bool := fun _ => false) (anyAns : Nat → Nat := fun _ => 0) :
    Except String (UInt64 × Regs × FlatMem × Nat) := do
  let codeBase : BitVec 64 := 0x400000#64
  let retAddr  : BitVec 64 := 0x900000#64 -- canonical 48-bit return sentinel
  let initRsp  : BitVec 64 := 0x7FFF0000#64 -- 16-byte aligned before caller pushes return address
  -- Load code bytes into flat memory
  let mut mem := writeBytesAt initMem codeBase ef.code
  -- Push stack arguments (args[6..]) above return address:
  -- `[rsp]` = retAddr, `[rsp + 8]` = arg[6], `[rsp + 16]` = arg[7], ...
  let stackArgCount := if args.size > 6 then args.size - 6 else 0
  let pad := if stackArgCount % 2 == 1 then 8 else 0
  let rspAtCall := initRsp - BitVec.ofNat 64 (8 + 8 * stackArgCount + pad)
  mem := writeU64LE mem rspAtCall retAddr.toNat.toUInt64
  for i in [0 : stackArgCount] do
    mem := writeU64LE mem (rspAtCall + BitVec.ofNat 64 (8 * (i + 1))) args[6 + i]!

  let gprInit : Gpr → Bits 64 := fun g =>
    match g with
    | .rsp => rspAtCall
    | .rbp => 0x7FFF8888#64
    | .rbx => 0x1111222233334444#64
    | .r12 => 0x5555666677778888#64
    | .r13 => 0x9999AAAABBBBCCCC#64
    | .r14 => 0xDDDDEEEEFFFF0001#64
    | .r15 => 0x123456789ABCDEF0#64
    | .rdi => BitVec.ofNat 64 (args.getD 0 0).toNat
    | .rsi => BitVec.ofNat 64 (args.getD 1 0).toNat
    | .rdx => BitVec.ofNat 64 (args.getD 2 0).toNat
    | .rcx => BitVec.ofNat 64 (args.getD 3 0).toNat
    | .r8  => BitVec.ofNat 64 (args.getD 4 0).toNat
    | .r9  => BitVec.ofNat 64 (args.getD 5 0).toNat
    | _ => 0#64

  let mut regs := makeBareRegs gprInit codeBase
  let mut steps : Nat := 0
  for _ in [0 : maxSteps] do
    if regs.rip == retAddr then
      -- Check callee-saved register preservation & stack balance!
      let expectedRsp := rspAtCall + 8#64
      if regs.gpr.get .rsp != expectedRsp then
        throw s!"{ef.name}: rsp mismatch after ret (got {regs.gpr.get .rsp}, expected {expectedRsp})"
      for csr in #[Gpr.rbp, .rbx, .r12, .r13, .r14, .r15] do
        if regs.gpr.get csr != gprInit csr then
          throw s!"{ef.name}: callee-saved register clobbered!"
      return (UInt64.ofNat (regs.gpr.get .rax).toNat, regs, mem, steps)
    match stepMem choiceAns anyAns regs mem with
    | some (r', m') =>
      regs := r'
      mem := m'
      steps := steps + 1
    | none =>
      throw s!"{ef.name}: X86 step stuck at rip={regs.rip} after {steps} steps"
  throw s!"{ef.name}: exceeded maxSteps ({maxSteps})"

/-- Execute an emitted x86-64 function with SSE/SSE2 enabled (`cr4.osfxsr = true`) and separate
    integer (`intArgs` in `rdi..r9`) + floating-point (`fpArgs` in `xmm0..xmm7`) SysV AMD64 args.
    Returns `(rax, xmm0_low64, regs, mem, steps)`. -/
def runFuncOnX86Fp (ef : EmittedFunc) (intArgs fpArgs : Array UInt64)
    (initMem : FlatMem := fun _ => 0#8) (maxSteps : Nat := 10000)
    (choiceAns : Choice → Bool := fun _ => false) (anyAns : Nat → Nat := fun _ => 0) :
    Except String (UInt64 × UInt64 × Regs × FlatMem × Nat) := do
  let codeBase : BitVec 64 := 0x400000#64
  let retAddr  : BitVec 64 := 0x900000#64
  let initRsp  : BitVec 64 := 0x7FFF0000#64
  let mut mem := writeBytesAt initMem codeBase ef.code
  let rspAtCall := initRsp - 8#64
  mem := writeU64LE mem rspAtCall retAddr.toNat.toUInt64

  let gprInit : Gpr → Bits 64 := fun g =>
    match g with
    | .rsp => rspAtCall
    | .rbp => 0x7FFF8888#64
    | .rbx => 0x1111222233334444#64
    | .r12 => 0x5555666677778888#64
    | .r13 => 0x9999AAAABBBBCCCC#64
    | .r14 => 0xDDDDEEEEFFFF0001#64
    | .r15 => 0x123456789ABCDEF0#64
    | .rdi => BitVec.ofNat 64 (intArgs.getD 0 0).toNat
    | .rsi => BitVec.ofNat 64 (intArgs.getD 1 0).toNat
    | .rdx => BitVec.ofNat 64 (intArgs.getD 2 0).toNat
    | .rcx => BitVec.ofNat 64 (intArgs.getD 3 0).toNat
    | .r8  => BitVec.ofNat 64 (intArgs.getD 4 0).toNat
    | .r9  => BitVec.ofNat 64 (intArgs.getD 5 0).toNat
    | _ => 0#64

  let vecInit : _root_.X86.VReg → Bits 512 := fun vr =>
    let idx := vr.toNat
    if idx < 8 then BitVec.ofNat 512 (fpArgs.getD idx 0).toNat
    else 0#512

  let base := makeBareRegs gprInit codeBase
  let mut regs : Regs := {
    base with
    vec := Table.ofFn vecInit
    cr4 := { base.cr4 with osfxsr := true, osxmmexcpt := true }
  }
  let mut steps : Nat := 0
  for _ in [0 : maxSteps] do
    if regs.rip == retAddr then
      let expectedRsp := rspAtCall + 8#64
      if regs.gpr.get .rsp != expectedRsp then
        throw s!"{ef.name}: rsp mismatch after ret (got {regs.gpr.get .rsp}, expected {expectedRsp})"
      for csr in #[Gpr.rbp, .rbx, .r12, .r13, .r14, .r15] do
        if regs.gpr.get csr != gprInit csr then
          throw s!"{ef.name}: callee-saved register clobbered!"
      let raxVal := UInt64.ofNat (regs.gpr.get .rax).toNat
      let xmm0Val := UInt64.ofNat ((regs.vec.get 0#5).truncate 64).toNat
      return (raxVal, xmm0Val, regs, mem, steps)
    match stepMem choiceAns anyAns regs mem with
    | some (r', m') =>
      regs := r'
      mem := m'
      steps := steps + 1
    | none =>
      throw s!"{ef.name}: X86 FP step stuck at rip={regs.rip} after {steps} steps"
  throw s!"{ef.name}: exceeded maxSteps ({maxSteps})"

end LeanSilicon.Verify.X86Sim
