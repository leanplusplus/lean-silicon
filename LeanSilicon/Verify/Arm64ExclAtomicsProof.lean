/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Arm64.Trusted.ISA
import LeanSilicon.Target.ARM64.Emit
import LeanSilicon.Verify.Arm64CtEq4Proof

/-!
  Equivalence of the ARMv8.0-A `LDAXR`/`STLXR` loops (`exclRmw32`) with `LDADDAL`/`SWPAL`
  (`lseRmw32`) on DeepMind's trusted `Arm64` operational semantics.

  For any start state, any 4-byte-aligned readable and writable address in `x9`, and every finite
  `exclFails` schedule of store-exclusive failures, every execution of the loop's machine words
  reaches the state `LDADDAL`/`SWPAL` produces, except for the PC (the loop is longer), the consumed
  part of `exclFails`, and the two scratch registers `x12` (`add` only) and `x17`.

  NOT proved here: atomicity and memory ordering. The model has a single thread, no exclusive
  monitor and no weak memory, so it cannot express either. The ordering argument is in `Target/ARM64/March.lean`.
-/

namespace LeanSilicon.Verify.Arm64ExclAtomicsProof

open _root_.Arm64
open _root_.AsmCore
open LeanSilicon.Target.ARM64
open LeanSilicon.Verify.Arm64CtEq4Proof
open LeanSilicon.Verify.CtEq4Proof (ctEq4LowIR)

/-! ## 1. `write32` keeps W^X code intact -/

theorem write32_perm (m : Mem Unit) (a : BitVec 64) (v : BitVec 32) (x : BitVec 64) :
    (m.write32 a v).perm x = m.perm x := by
  unfold Mem.write32
  simp [write8_perm]

theorem write32_canExec (m : Mem Unit) (a : BitVec 64) (v : BitVec 32) (c : BitVec 64) (n : Nat) :
    (m.write32 a v).canExec c n = m.canExec c n :=
  allPerm_congr (write32_perm m a v) _ c n

theorem write32_preserves_read32_of_wx (m : Mem Unit) {a c : BitVec 64} (v : BitVec 32)
    (hc : m.canExec c 4 = true) (ha : m.canWrite a 4 = true) :
    (m.write32 a v).read32 c = m.read32 c := by
  have hbyte : ∀ j < 4, (m.write32 a v).read8 (c + BitVec.ofNat 64 j) =
      m.read8 (c + BitVec.ofNat 64 j) := by
    intro j hj
    have hne : ∀ i < 4, c + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 i := fun i hi =>
      exec_ne_write_byte (perm_of_allPerm hc hj) (perm_of_allPerm ha hi)
    unfold Mem.write32
    dsimp only
    rw [write8_read8_ne _ _ _ _ (hne 3 (by omega)), write8_read8_ne _ _ _ _ (hne 2 (by omega)),
        write8_read8_ne _ _ _ _ (hne 1 (by omega)), write8_read8_ne _ _ _ _ (hne 0 (by omega))]
  unfold Mem.read32
  dsimp only
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]

theorem write32_preserves_CodeWordsInMem (m : Mem Unit) {a base : BitVec 64}
    {words : List (BitVec 32)} (v : BitVec 32) (ha : m.canWrite a 4 = true)
    (hcode : CodeWordsInMem m base words) : CodeWordsInMem (m.write32 a v) base words := by
  intro k hk
  obtain ⟨hexec, hread⟩ := hcode k hk
  exact ⟨by rw [write32_canExec]; exact hexec,
         by rw [write32_preserves_read32_of_wx m v hexec ha]; exact hread⟩

/-! ## 2. Stepping -/

/-- `StepReaches` covers every execution, so it also gives an actual `Steps` run. -/
theorem steps_of_reaches {prog : CpuProgram Unit Unit} {done : CpuState Unit Unit → Prop}
    {s : CpuState Unit Unit} (h : StepReaches prog done s) : ∃ sF, Steps prog s sF ∧ done sF := by
  induction h with
  | here hd => exact ⟨_, .refl _, hd⟩
  | step _ hp _ ih =>
    obtain ⟨s', hs⟩ := hp
    obtain ⟨sF, hsF, hd⟩ := ih s' hs
    exact ⟨sF, .step hs hsF, hd⟩

/-- Execute the one instruction fetched at `s.pc`. -/
theorem reaches_step {prog : CpuProgram Unit Unit} {done : CpuState Unit Unit → Prop}
    {s : CpuState Unit Unit} {i : Instr}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hns : i ≠ .system false 0#16) (h : StepReaches prog done (execInstPure i s)) :
    StepReaches prog done s := by
  refine .step hrun ⟨_, .exec hrun hf hns⟩ ?_
  intro s' hs
  cases hs with
  | exec _ hf' _ => rw [hf] at hf'; cases hf'; exact h
  | exec_svc _ hf' _ => rw [hf] at hf'; cases hf'; exact absurd rfl hns
  | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'

theorem fetch_code {prog : CpuProgram Unit Unit} {m : Mem Unit} {base pc : BitVec 64}
    {words : List (BitVec 32)} (hAlign : base.toNat % 4 = 0) (hCode : CodeWordsInMem m base words)
    (k : Nat) (hk : k < words.length) (hpc : pc = base + BitVec.ofNat 64 (4 * k))
    {i : Instr} (hd : decode words[k] = some i) : prog.fetchMem m pc = some i := by
  obtain ⟨hx, hr⟩ := hCode k hk
  have hmod : (base + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
    have : (base + BitVec.ofNat 64 (4 * k)).toNat = (base.toNat + 4 * k) % (2 ^ 64) := by
      simp [BitVec.toNat_add]
    omega
  subst hpc
  unfold CpuProgram.fetchMem
  rw [hmod, hx, hr]
  simpa using hd

/-! ## 3. The instructions of the loops -/

theorem exec_ldaxr (s : CpuState Unit Unit)
    (hA : MemWidth.isAligned .W32 (s.regs.read 9#5) = true)
    (hR : s.mem.canRead (s.regs.read 9#5) 4 = true) :
    execInstPure (.ldxr .W32 true (.gpr 9#5) (.gpr 11#5)) s =
      { s with
        regs := s.regs.write 11#5 ((s.mem.read32 (s.regs.read 9#5)).zeroExtend 64)
        pc := s.pc + 4#64 } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, hA, hR, Mem.readSized,
        CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, MemWidth.bytes]

theorem addWithCarry32_add (x y : BitVec 32) : (AddWithCarry32 x y false).fst = x + y := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, BitVec.truncate_eq_setWidth,
             BitVec.toNat_setWidth, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt
  omega

theorem exec_add_w12 (s : CpuState Unit Unit) :
    execInstPure (.addSubShift .W32 .ADD (.gpr 12#5) (.gpr 11#5) (.gpr 10#5) .LSL 0) s =
      { s with
        regs := s.regs.write 12#5
          (((s.regs.read 11#5).truncate 32 + (s.regs.read 10#5).truncate 32).zeroExtend 64)
        pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, addWithCarry32_add, shiftVal, shift32,
        CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem exec_stlxr (s : CpuState Unit Unit) (rt : BitVec 5) (hrt : (rt == 31#5) = false)
    (hA : MemWidth.isAligned .W32 (s.regs.read 9#5) = true)
    (hW : s.mem.canWrite (s.regs.read 9#5) 4 = true) :
    execInstPure (.stxr .W32 true (.gpr 17#5) (.gpr 9#5) (.gpr rt)) s =
      { s with
        regs := s.regs.write 17#5 (if s.exclFails.headD false then 1#64 else 0#64)
        mem := if s.exclFails.headD false then s.mem
               else s.mem.write32 (s.regs.read 9#5) ((s.regs.read rt).truncate 32)
        exclFails := s.exclFails.tail
        pc := s.pc + 4#64 } := by
  cases h : s.exclFails.headD false <;>
  simp [-List.headD_eq_head?_getD, execInstPure, checkRegSPAligned, CpuState.readReg64, hA, hW,
        hrt, Mem.writeSized, CpuState.exclWillFail, CpuState.stepExclOracle, CpuState.setMem, h,
        CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, MemWidth.bytes]

theorem exec_cbnz_w17 (s : CpuState Unit Unit) (off : BitVec 64) (fail : Bool)
    (h : s.regs.read 17#5 = if fail then 1#64 else 0#64) :
    execInstPure (.cbz .W32 true (.gpr 17#5) off) s =
      { s with pc := if fail then s.pc + off else s.pc + 4#64 } := by
  cases fail <;>
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h,
        CpuState.setPC, CpuState.advancePC]

theorem exec_dmb (s : CpuState Unit Unit) (crm : BitVec 4) (op2 : BitVec 3) :
    execInstPure (.barrier crm op2) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC]

/-! ## 4. The LSE instructions -/

/-- The value `LDADDAL`/`SWPAL` stores for old value `old` and operand `v`. -/
def rmwNew : Rmw32 → BitVec 32 → BitVec 32 → BitVec 32
  | .add, old, v => old + v
  | .swp, _, v => v

theorem evalAtomicOp_w32 (op : Rmw32) (old : BitVec 32) (v : BitVec 64) :
    (evalAtomicOp (match op with | .add => .ADD | .swp => .SWP) .W32 (old.zeroExtend 64) v).truncate 32
      = rmwNew op old (v.truncate 32) := by
  have hmask : ∀ x : BitVec 64, (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have ho := old.isLt
  cases op <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [evalAtomicOp, MemWidth.bytes, rmwNew,
               show (4 * 8 ≥ 64) = False by simp, ↓reduceIte,
               show ((1#64 <<< (4 * 8)) - 1#64) = 0xFFFFFFFF#64 by rfl,
               BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hmask, BitVec.toNat_add]
    omega

theorem exec_lse (op : Rmw32) (s : CpuState Unit Unit)
    (hA : MemWidth.isAligned .W32 (s.regs.read 9#5) = true)
    (hR : s.mem.canRead (s.regs.read 9#5) 4 = true)
    (hW : s.mem.canWrite (s.regs.read 9#5) 4 = true) :
    execInstPure (lseRmw32 op) s =
      { s with
        regs := s.regs.write 11#5 ((s.mem.read32 (s.regs.read 9#5)).zeroExtend 64)
        mem := s.mem.write32 (s.regs.read 9#5)
          (rmwNew op (s.mem.read32 (s.regs.read 9#5)) ((s.regs.read 10#5).truncate 32))
        pc := s.pc + 4#64 } := by
  have hv := evalAtomicOp_w32 op (s.mem.read32 (s.regs.read 9#5)) (s.regs.read 10#5)
  cases op <;>
  simp only [BitVec.truncate_eq_setWidth] at hv <;>
  simp [lseRmw32, scratch0, scratch1, scratch2, execInstPure, checkRegSPAligned,
        CpuState.readReg64, hA, hR, hW, Mem.readSized, Mem.writeSized, hv,
        CpuState.setMem, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        MemWidth.bytes]

/-! ## 5. The loops -/

/-- What is left of an `exclFails` schedule once a retry loop has succeeded. -/
def exclRest : List Bool → List Bool
  | [] => []
  | true :: t => exclRest t
  | false :: t => t

/-- Machine words of a loop, encoded by the same `Arm64.encode` the emitter uses. -/
def exclWords : Rmw32 → List (BitVec 32)
  | .add => [0x885FFD2B#32, 0x0B0A016C#32, 0x8811FD2C#32, 0x35FFFFB1#32, 0xD5033BBF#32]
  | .swp => [0x885FFD2B#32, 0x8811FD2A#32, 0x35FFFFD1#32, 0xD5033BBF#32]

theorem exclWords_eq_encode (op : Rmw32) :
    (exclRmw32 op).mapM encode = some (exclWords op) := by cases op <;> decide +kernel

theorem exclWords_decode (op : Rmw32) :
    (exclWords op).mapM decode = some (exclRmw32 op) := by cases op <;> decide +kernel

/-- Registers after a loop: as after `LDADDAL`/`SWPAL`, then the clobbered scratch registers. -/
def exclRegs (op : Rmw32) (lse : RegFile) (new : BitVec 32) : RegFile :=
  match op with
  | .add => (lse.write 12#5 (new.zeroExtend 64)).write 17#5 0#64
  | .swp => lse.write 17#5 0#64

/-- The state a loop ends in, given as an edit of the state after `LDADDAL`/`SWPAL`. -/
def exclFinal (op : Rmw32) (s0 : CpuState Unit Unit) : CpuState Unit Unit :=
  let lse := execInstPure (lseRmw32 op) s0
  { lse with
    regs := exclRegs op lse.regs
      (rmwNew op (s0.mem.read32 (s0.regs.read 9#5)) ((s0.regs.read 10#5).truncate 32))
    exclFails := exclRest s0.exclFails
    pc := s0.pc + BitVec.ofNat 64 (4 * (exclWords op).length) }

/-- State after `LDAXR .. CBNZ`: back at the start if the store-exclusive failed, otherwise at the
    trailing `DMB`. -/
def exclIter (op : Rmw32) (s : CpuState Unit Unit) : CpuState Unit Unit :=
  let old := s.mem.read32 (s.regs.read 9#5)
  let new := rmwNew op old ((s.regs.read 10#5).truncate 32)
  let r11 := s.regs.write 11#5 (old.zeroExtend 64)
  let r12 := match op with | .add => r11.write 12#5 (new.zeroExtend 64) | .swp => r11
  { s with
    regs := r12.write 17#5 (if s.exclFails.headD false then 1#64 else 0#64)
    mem := if s.exclFails.headD false then s.mem else s.mem.write32 (s.regs.read 9#5) new
    exclFails := s.exclFails.tail
    pc := if s.exclFails.headD false then s.pc
          else s.pc + BitVec.ofNat 64 (4 * ((exclWords op).length - 1)) }

theorem rf_write_eq (rf : RegFile) (r : BitVec 5) (v : BitVec 64) : (rf.write r v).read r = v := by
  simp [RegFile.read, RegFile.write]

theorem rf_write_ne (rf : RegFile) {r x : BitVec 5} (v : BitVec 64) (h : x ≠ r) :
    (rf.write r v).read x = rf.read x := by
  simp [RegFile.read, RegFile.write, h]

theorem bv_trunc_zext (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

theorem exclIter_reaches (prog : CpuProgram Unit Unit) {done : CpuState Unit Unit → Prop}
    (op : Rmw32) (base : BitVec 64) (hBase : base.toNat % 4 = 0) (s : CpuState Unit Unit)
    (hRun : s.status = .Running) (hPc : s.pc = base)
    (hCode : CodeWordsInMem s.mem base (exclWords op))
    (hA : MemWidth.isAligned .W32 (s.regs.read 9#5) = true)
    (hR : s.mem.canRead (s.regs.read 9#5) 4 = true)
    (hW : s.mem.canWrite (s.regs.read 9#5) 4 = true)
    (h : StepReaches prog done (exclIter op s)) : StepReaches prog done s := by
  have h9 : ∀ (rf : RegFile) (r : BitVec 5) (v : BitVec 64), r ≠ 9#5 →
      (rf.write r v).read 9#5 = rf.read 9#5 := fun rf r v hr => rf_write_ne rf v (Ne.symm hr)
  have hCode' : ∀ v, CodeWordsInMem (s.mem.write32 (s.regs.read 9#5) v) base (exclWords op) :=
    fun v => write32_preserves_CodeWordsInMem s.mem v hW hCode
  cases op with
  | add =>
    refine reaches_step hRun (fetch_code hBase hCode 0 (by decide) (by simpa using hPc)
      (i := .ldxr .W32 true (.gpr 9#5) (.gpr 11#5)) (by decide +kernel)) (by decide) ?_
    rw [exec_ldaxr s hA hR]
    refine reaches_step hRun (fetch_code hBase hCode 1 (by decide) (by simp only [hPc])
      (i := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 11#5) (.gpr 10#5) .LSL 0)
      (by decide +kernel)) (by decide) ?_
    rw [exec_add_w12]
    refine reaches_step hRun (fetch_code hBase hCode 2 (by decide)
      (by simp only [hPc]; bv_omega)
      (i := .stxr .W32 true (.gpr 17#5) (.gpr 9#5) (.gpr 12#5)) (by decide +kernel)) (by decide) ?_
    rw [exec_stlxr _ 12#5 (by decide)
      (by simpa only [h9 _ _ _ (show 12#5 ≠ 9#5 by decide), h9 _ _ _ (show 11#5 ≠ 9#5 by decide)] using hA)
      (by simpa only [h9 _ _ _ (show 12#5 ≠ 9#5 by decide), h9 _ _ _ (show 11#5 ≠ 9#5 by decide)] using hW)]
    simp only [h9 _ _ _ (show 12#5 ≠ 9#5 by decide), h9 _ _ _ (show 11#5 ≠ 9#5 by decide),
      rf_write_eq, rf_write_ne _ _ (show 10#5 ≠ 11#5 by decide), bv_trunc_zext]
    refine reaches_step hRun (fetch_code (words := exclWords .add) hBase
      (by split; exact hCode; exact hCode' _) 3 (by decide)
      (by simp only [hPc]; bv_omega)
      (i := .cbz .W32 true (.gpr 17#5) (BitVec.ofInt 64 (-12))) (by decide +kernel)) (by decide) ?_
    rw [exec_cbnz_w17 _ _ (s.exclFails.headD false) (rf_write_eq _ _ _)]
    have e1 : s.pc + 4#64 + 4#64 + 4#64 + BitVec.ofInt 64 (-12) = s.pc := by
      rw [show BitVec.ofInt 64 (-12) = 18446744073709551604#64 by rfl]; bv_omega
    have e2 : s.pc + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + BitVec.ofNat 64 (4 * ((exclWords .add).length - 1)) := by
      simp only [exclWords, List.length_cons, List.length_nil]; bv_omega
    simp only [e1, e2]
    exact h
  | swp =>
    refine reaches_step hRun (fetch_code hBase hCode 0 (by decide) (by simpa using hPc)
      (i := .ldxr .W32 true (.gpr 9#5) (.gpr 11#5)) (by decide +kernel)) (by decide) ?_
    rw [exec_ldaxr s hA hR]
    refine reaches_step hRun (fetch_code hBase hCode 1 (by decide)
      (by simp only [hPc])
      (i := .stxr .W32 true (.gpr 17#5) (.gpr 9#5) (.gpr 10#5)) (by decide +kernel)) (by decide) ?_
    rw [exec_stlxr _ 10#5 (by decide)
      (by simpa only [h9 _ _ _ (show 11#5 ≠ 9#5 by decide)] using hA)
      (by simpa only [h9 _ _ _ (show 11#5 ≠ 9#5 by decide)] using hW)]
    simp only [h9 _ _ _ (show 11#5 ≠ 9#5 by decide), rf_write_ne _ _ (show 10#5 ≠ 11#5 by decide)]
    refine reaches_step hRun (fetch_code (words := exclWords .swp) hBase
      (by split; exact hCode; exact hCode' _) 2 (by decide)
      (by simp only [hPc]; bv_omega)
      (i := .cbz .W32 true (.gpr 17#5) (BitVec.ofInt 64 (-8))) (by decide +kernel)) (by decide) ?_
    rw [exec_cbnz_w17 _ _ (s.exclFails.headD false) (rf_write_eq _ _ _)]
    have e1 : s.pc + 4#64 + 4#64 + BitVec.ofInt 64 (-8) = s.pc := by
      rw [show BitVec.ofInt 64 (-8) = 18446744073709551608#64 by rfl]; bv_omega
    have e2 : s.pc + 4#64 + 4#64 + 4#64 = s.pc + BitVec.ofNat 64 (4 * ((exclWords .swp).length - 1)) := by
      simp only [exclWords, List.length_cons, List.length_nil]; bv_omega
    simp only [e1, e2]
    exact h

theorem dmb_decodes : decode 0xD5033BBF#32 = some (.barrier 0xB#4 5#3) := by decide +kernel

/-- A successful iteration followed by the `DMB` ends in `exclFinal`. -/
theorem exclIter_success (prog : CpuProgram Unit Unit) (op : Rmw32) (base : BitVec 64)
    (hBase : base.toNat % 4 = 0) (s : CpuState Unit Unit)
    (hRun : s.status = .Running) (hPc : s.pc = base)
    (hCode : CodeWordsInMem s.mem base (exclWords op))
    (hA : MemWidth.isAligned .W32 (s.regs.read 9#5) = true)
    (hR : s.mem.canRead (s.regs.read 9#5) 4 = true)
    (hW : s.mem.canWrite (s.regs.read 9#5) 4 = true)
    (hs : s.exclFails.headD false = false) (hrest : exclRest s.exclFails = s.exclFails.tail) :
    StepReaches prog (· = exclFinal op s) (exclIter op s) := by
  have hC := fun v => write32_preserves_CodeWordsInMem s.mem v hW hCode
  refine reaches_step (i := .barrier 0xB#4 5#3) hRun ?_ (by decide) ?_
  · simp only [exclIter, hs, Bool.false_eq_true, ↓reduceIte]
    exact fetch_code hBase (hC _) ((exclWords op).length - 1) (by cases op <;> decide)
      (by rw [hPc]) (by cases op <;> exact dmb_decodes)
  · rw [exec_dmb]
    apply StepReaches.here
    simp only [exclFinal, exec_lse op s hA hR hW, exclIter, hs, hrest, Bool.false_eq_true, ↓reduceIte]
    cases op <;> simp [exclRegs, exclWords, BitVec.add_assoc]

/-- A failed iteration changes nothing the final state depends on. -/
theorem exclFinal_after_failure (op : Rmw32) (s : CpuState Unit Unit)
    (hA : MemWidth.isAligned .W32 (s.regs.read 9#5) = true)
    (hR : s.mem.canRead (s.regs.read 9#5) 4 = true)
    (hW : s.mem.canWrite (s.regs.read 9#5) 4 = true)
    {t : List Bool} (ht : s.exclFails = true :: t) :
    (exclIter op s).regs.read 9#5 = s.regs.read 9#5 ∧
    exclFinal op (exclIter op s) = exclFinal op s := by
  have h9 : (exclIter op s).regs.read 9#5 = s.regs.read 9#5 := by
    cases op <;> simp [exclIter, RegFile.read, RegFile.write]
  have h10 : (exclIter op s).regs.read 10#5 = s.regs.read 10#5 := by
    cases op <;> simp [exclIter, RegFile.read, RegFile.write]
  have hm : (exclIter op s).mem = s.mem := by simp [exclIter, ht]
  refine ⟨h9, ?_⟩
  simp only [exclFinal, exec_lse op s hA hR hW,
    exec_lse op (exclIter op s) (by rw [h9]; exact hA) (by rw [h9, hm]; exact hR)
      (by rw [h9, hm]; exact hW), h9, h10, hm]
  have hregs : ∀ (v w : BitVec 64) (n : BitVec 32),
      exclRegs op ((exclIter op s).regs.write 11#5 v) n = exclRegs op (s.regs.write 11#5 v) n := by
    intro v _ n
    cases op <;>
    · simp only [exclRegs, exclIter, RegFile.write, RegFile.mk.injEq]
      funext r
      repeat' split
      all_goals simp_all
  rw [hregs _ 0#64]
  simp [exclIter, ht, exclRest]

/-- **Main theorem.** Every execution of the loop reaches `exclFinal`, for every finite `exclFails`
    schedule (`s0` is arbitrary, so its schedule is too). -/
theorem exclRmw32_reaches (prog : CpuProgram Unit Unit) (op : Rmw32) (base : BitVec 64)
    (hBase : base.toNat % 4 = 0) (s0 : CpuState Unit Unit)
    (hRun : s0.status = .Running) (hPc : s0.pc = base)
    (hCode : CodeWordsInMem s0.mem base (exclWords op))
    (hA : MemWidth.isAligned .W32 (s0.regs.read 9#5) = true)
    (hR : s0.mem.canRead (s0.regs.read 9#5) 4 = true)
    (hW : s0.mem.canWrite (s0.regs.read 9#5) 4 = true) :
    StepReaches prog (· = exclFinal op s0) s0 := by
  generalize hf : s0.exclFails = fails
  induction fails generalizing s0 with
  | nil =>
    exact exclIter_reaches prog op base hBase s0 hRun hPc hCode hA hR hW
      (exclIter_success prog op base hBase s0 hRun hPc hCode hA hR hW (by simp [hf]) (by simp [hf, exclRest]))
  | cons b t ih =>
    refine exclIter_reaches prog op base hBase s0 hRun hPc hCode hA hR hW ?_
    cases b with
    | false =>
      exact exclIter_success prog op base hBase s0 hRun hPc hCode hA hR hW (by simp [hf])
        (by simp [hf, exclRest])
    | true =>
      obtain ⟨h9, hfin⟩ := exclFinal_after_failure op s0 hA hR hW hf
      have hm : (exclIter op s0).mem = s0.mem := by simp [exclIter, hf]
      rw [← hfin]
      exact ih (exclIter op s0) hRun (by simp [exclIter, hf, hPc]) (by rw [hm]; exact hCode)
        (by rw [h9]; exact hA) (by rw [h9, hm]; exact hR) (by rw [h9, hm]; exact hW)
        (by simp [exclIter, hf])

/-- Readable form: the loop's words run to completion, and memory, the returned old value (`x11`),
    every register except `x12`/`x17`, `sp`, flags, FP registers and status are exactly those of
    the single `LDADDAL`/`SWPAL`. -/
theorem exclRmw32_equiv_lse (prog : CpuProgram Unit Unit) (op : Rmw32) (base : BitVec 64)
    (hBase : base.toNat % 4 = 0) (s0 : CpuState Unit Unit)
    (hRun : s0.status = .Running) (hPc : s0.pc = base)
    (hCode : CodeWordsInMem s0.mem base (exclWords op))
    (hA : MemWidth.isAligned .W32 (s0.regs.read 9#5) = true)
    (hR : s0.mem.canRead (s0.regs.read 9#5) 4 = true)
    (hW : s0.mem.canWrite (s0.regs.read 9#5) 4 = true) :
    let lse := execInstPure (lseRmw32 op) s0
    ∃ sF, Steps prog s0 sF ∧ sF.status = .Running ∧
      sF.pc = base + BitVec.ofNat 64 (4 * (exclWords op).length) ∧
      sF.mem = lse.mem ∧
      sF.regs.read 11#5 = lse.regs.read 11#5 ∧
      (∀ r, r ≠ 12#5 → r ≠ 17#5 → sF.regs.read r = lse.regs.read r) ∧
      sF.sp = lse.sp ∧ sF.pstate = lse.pstate ∧ sF.vregs = lse.vregs := by
  intro lse
  obtain ⟨sF, hS, hE⟩ := steps_of_reaches (exclRmw32_reaches prog op base hBase s0 hRun hPc hCode hA hR hW)
  have hreg : ∀ r, r ≠ 12#5 → r ≠ 17#5 → (exclFinal op s0).regs.read r = lse.regs.read r := by
    intro r h12 h17
    cases op <;> simp [exclFinal, exclRegs, lse, RegFile.read, RegFile.write, h12, h17]
  subst hE
  refine ⟨_, hS, ?_, by simp [exclFinal, hPc], rfl, hreg _ (by decide) (by decide), hreg, rfl, rfl, rfl⟩
  simp only [exclFinal, exec_lse op s0 hA hR hW]
  exact hRun

/-! ## 6. The compiler emits exactly these words -/

/-- One LowIR atomic, returning the old value where there is one. Marked `secret` because the kernel
    can evaluate that path of `lowerArmFunc` (the non-secret path uses `Std.HashMap`); both paths
    share the same atomic cases. `LowIR.Check` rejects atomics in real `@[secret]` functions. -/
def atomicLowIR (name : String) (i : LowIR.Instr) (ret : Option Nat) : LowIR.Func := {
  name, symbol := name, exported := true, secret := true, params := #[0, 1]
  blocks := #[{ id := 0, params := #[], instrs := #[i], term := .ret ret }] }

def armv80WordsOf (fn : LowIR.Func) : List (BitVec 32) :=
  match compileArmFunc fn .armv80 with
  | .ok ef => ef.insns.toList.map (·.word)
  | .error _ => []

/-- `compileArmFunc _ .armv80` emits `exclWords` for all three LowIR atomics. -/
theorem compiled_atomicFetchAdd32_has_loop :
    ((armv80WordsOf (atomicLowIR "a" (.atomicFetchAdd32 2 0 1) (some 2))).drop 5).take 5
      = exclWords .add := by decide +kernel

theorem compiled_atomicSub32_has_loop :
    ((armv80WordsOf (atomicLowIR "a" (.atomicSub32 0 1) none)).drop 6).take 5
      = exclWords .add := by decide +kernel

theorem compiled_atomicXchg32_has_loop :
    ((armv80WordsOf (atomicLowIR "a" (.atomicXchg32 2 0 1) (some 2))).drop 5).take 4
      = exclWords .swp := by decide +kernel

/-- The three fully proved `@[secret]` kernels compile to the same words at both levels, so their
    end-to-end theorems in `Arm64CtEq4Proof` also hold for `--march armv8.0-a`. -/
theorem secret_kernels_same_at_armv80 :
    armv80WordsOf ctEq4LowIR = (armWordsOf ctEq4LowIR).getD [] ∧
    armv80WordsOf selectBitLowIR = selectBitArmWords ∧
    armv80WordsOf selectMaskLowIR = selectMaskArmWords := by
  decide +kernel

end LeanSilicon.Verify.Arm64ExclAtomicsProof
