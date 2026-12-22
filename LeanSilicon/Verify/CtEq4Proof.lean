/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import X86
import LeanSilicon.LowIR.AST
import LeanSilicon.LowIR.Check
import LeanSilicon.Target.X86.ABI
import LeanSilicon.Target.X86.Lower
import LeanSilicon.Target.X86.Emit
import LeanSilicon.Verify.X86Sim
import LeanSilicon.Test.SecretFixtures

/-!
  Mechanized End-to-End Correctness Proof for Compiled `ctEq4` on Rattle's `X86` Model.

  Proves (with zero `sorry`, zero `native_decide`, zero custom axioms, and zero Clang/LLVM
  in the build or TCB) that the exact 222-byte, 75-instruction x86-64 `.text` output emitted
  by `LeanSilicon.Target.X86_64.compileFunc` for `LeanSilicon.Test.Fixtures.ctEq4`:
    1. Passes `LowIR.Check.checkFunc` (DOIT / constant-time gate);
    2. Decodes byte-for-byte back to its emitted Rattle `X86.Instr` stream via Rattle's own
       `X86.encodeDecodes` theorem;
    3. Executes on Rattle's formal `X86.Instr.dispatch` semantics (from raw `.text` bytes in
       flat memory) for ALL 2^512 possible 256-bit input pairs, arbitrary callee-saved
       registers, arbitrary initial flags, arbitrary architectural nondeterminism oracles
       (`Choice`, undefined flags), and arbitrary background memory;
    4. Terminates cleanly at the caller's return address in exactly 75 straight-line steps
       with:
       - `rax` equal to the exact Lean `LeanSilicon.Test.Fixtures.ctEq4` specification,
       - `rsp` balanced and all 6 SysV AMD64 callee-saved registers preserved,
       - all 8 caller-saved clobber registers (`rcx..r11`) zeroed, and
       - the local stack frame slot `[rbp - 32 .. rbp - 24)` explicitly zero-wiped;
    5. Connects to `X86.subsetMonotone` (via `X86Sim.subset_to_full_x86`).
-/

namespace LeanSilicon.Verify.CtEq4Proof

open _root_.X86
open _root_.X86.Insn
open LeanSilicon.LowIR
open LeanSilicon.Target.X86_64
open LeanSilicon.Verify.X86Sim

/-! ## 1. Pure Bitvector Specification & Agreement with Lean's `ctEq4` -/

/-- Exact 64-bit constant-time equality specification over four 64-bit limbs. -/
def ctEq4Spec (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  if a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 then 1#64 else 0#64

private theorem bv64_isZero_formula (d : BitVec 64) :
    ((d ||| (0#64 - d)) >>> 63) ^^^ 1#64 = if d == 0#64 then 1#64 else 0#64 := by
  by_cases h0 : d = 0#64
  · subst h0; decide
  · have hne : (d == 0#64) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < d.toNat := by
      rcases Nat.eq_zero_or_pos d.toNat with hz | hp
      · exfalso; apply h0; apply BitVec.eq_of_toNat_eq; exact hz
      · exact hp
    have hd_lt : d.toNat < 2 ^ 64 := d.isLt
    have hneg_toNat : (0#64 - d).toNat = 2 ^ 64 - d.toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : (2 ^ 64 - d.toNat + 0) % 2 ^ 64 = 2 ^ 64 - d.toNat := by
        apply Nat.mod_eq_of_lt; omega
      simpa using this
    have hmsb : (d ||| (0#64 - d)).getLsbD 63 = true := by
      rw [BitVec.getLsbD_or]
      by_cases hbig : 2 ^ 63 ≤ d.toNat
      · have h1 : d.getLsbD 63 = true := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit]
          have : d.toNat >>> 63 = 1 := by
            rw [Nat.shiftRight_eq_div_pow]; omega
          simp [this]
        rw [h1]; rfl
      · have h2 : (0#64 - d).getLsbD 63 = true := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit, hneg_toNat]
          have : (2 ^ 64 - d.toNat) >>> 63 = 1 := by
            rw [Nat.shiftRight_eq_div_pow]; omega
          simp [this]
        rw [h2]; simp
    have hor_ge : 2 ^ 63 ≤ (d ||| (0#64 - d)).toNat := by
      cases Nat.lt_or_ge (d ||| (0#64 - d)).toNat (2 ^ 63) with
      | inr hge => exact hge
      | inl hlt2 =>
        have hdiv0 : (d ||| (0#64 - d)).toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt2
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit,
            Nat.shiftRight_eq_div_pow, hdiv0] at hmsb
        contradiction
    have hshr : (d ||| (0#64 - d)) >>> 63 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.shiftRight_eq_div_pow]
      have hlt : (d ||| (0#64 - d)).toNat < 2 ^ 64 := (d ||| (0#64 - d)).isLt
      omega
    rw [hshr]; decide

private theorem bv64_or_eq_zero (x y : BitVec 64) :
    (x ||| y == 0#64) = (x == 0#64 && y == 0#64) := by
  by_cases hx : x = 0#64 <;> by_cases hy : y = 0#64
  · subst hx; subst hy; decide
  · subst hx
    have hne : (y == 0#64) = false := beq_false_of_ne hy
    simp [hne]
  · subst hy
    have hne : (x == 0#64) = false := beq_false_of_ne hx
    simp [hne]
  · have hxn : (x == 0#64) = false := beq_false_of_ne hx
    have hyn : (y == 0#64) = false := beq_false_of_ne hy
    have horn : (x ||| y == 0#64) = false := by
      apply beq_false_of_ne
      intro h
      apply hx
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi' := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi'
      simpa [BitVec.getLsbD_zero] using hi'.1
    simp [hxn, hyn, horn]

private theorem bv64_xor_eq_zero (x y : BitVec 64) :
    (x ^^^ y == 0#64) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : (x == y) = false := beq_false_of_ne h
    have hxne : (x ^^^ y == 0#64) = false := by
      apply beq_false_of_ne
      intro hz
      apply h
      have h1 : x = (x ^^^ y) ^^^ y := by simp [BitVec.xor_assoc]
      rw [hz, BitVec.zero_xor] at h1
      exact h1
    simp [hne, hxne]

theorem ctEq4_algebra (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    let d := (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3)
    ((d ||| (0#64 - d)) >>> 63) ^^^ 1#64 = ctEq4Spec a0 a1 a2 a3 b0 b1 b2 b3 := by
  dsimp only [ctEq4Spec]
  rw [bv64_isZero_formula, bv64_or_eq_zero, bv64_or_eq_zero, bv64_or_eq_zero,
      bv64_xor_eq_zero, bv64_xor_eq_zero, bv64_xor_eq_zero, bv64_xor_eq_zero]

/-- Agreement between the bitvector spec and the real Lean `@[secret]` function `ctEq4`. -/
theorem ctEq4_lean_eq_spec (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) :
    (LeanSilicon.Test.Fixtures.ctEq4 a0 a1 a2 a3 b0 b1 b2 b3).toBitVec =
    ctEq4Spec a0.toBitVec a1.toBitVec a2.toBitVec a3.toBitVec
              b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec := by
  have h := ctEq4_algebra a0.toBitVec a1.toBitVec a2.toBitVec a3.toBitVec
                          b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec
  have hshr : ∀ x : UInt64, (x >>> 63).toBitVec = x.toBitVec >>> 63 := fun x => by
    rw [UInt64.toBitVec_shiftRight]
    rfl
  simpa only [LeanSilicon.Test.Fixtures.ctEq4, CT.isZero64, CT.barrier64,
    UInt64.toBitVec_xor, hshr, UInt64.toBitVec_or, UInt64.toBitVec_sub,
    UInt64.toBitVec_ofNat] using h

/-! ## 2. Byte-Level Decode Bridge via Rattle's `X86.encodeDecodes` -/

theorem runParserPrefix_of_parser_run {p : Decode.Parser _root_.X86.Instr} {bs : List Byte}
    {i : _root_.X86.Instr} {fuel consumed : Nat} {mem : FlatMem} {rip : BitVec 64}
    (hrun : p.run bs = some i)
    (hfuel : bs.length < fuel)
    (hmem : ∀ k (hk : k < bs.length), mem (rip + BitVec.ofNat 64 (consumed + k)) = bs[k]) :
    runParserPrefix fuel p mem rip consumed = some (i, consumed + bs.length) := by
  induction bs generalizing p fuel consumed with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases p <;> simp [Decode.Parser.run] at hrun
      subst hrun
      simp [runParserPrefix]
  | cons b rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases p with
      | next k =>
        simp only [Decode.Parser.run] at hrun
        simp only [runParserPrefix]
        have hb : mem (rip + BitVec.ofNat 64 consumed) = b := by
          have := hmem 0 (by simp)
          simpa using this
        rw [hb]
        have hrest := ih hrun (by simp at hfuel; omega) (consumed := consumed + 1)
          (fun j hj => by
            have := hmem (j + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrest
      | _ => simp [Decode.Parser.run] at hrun

/-- Universal byte-level decode theorem grounded directly in Rattle's `X86.encodeDecodes`. -/
theorem decodeAtMem_of_encode {i : _root_.X86.Instr} {bs : List Byte}
    {mem : FlatMem} {rip : BitVec 64}
    (henc : _root_.X86.encode targetDialect i = some bs)
    (hlen : bs.length < 32)
    (hmem : ∀ k (hk : k < bs.length), mem (rip + BitVec.ofNat 64 k) = bs[k]) :
    decodeAtMem mem rip = some (i, bs.length) := by
  have hdec : _root_.X86.decodeBytes targetDialect bs = some i :=
    _root_.X86.encodeDecodes targetDialect i bs henc
  simpa only [decodeAtMem, Nat.zero_add] using
    runParserPrefix_of_parser_run hdec hlen (consumed := 0) (by simpa using hmem)

theorem stepMem_of_encode (cA : Choice → Bool) (aA : Nat → Nat)
    {i : _root_.X86.Instr} {bs : List Byte} {r : Regs} {mem : FlatMem}
    (henc : _root_.X86.encode targetDialect i = some bs)
    (hlen : bs.length < 32)
    (hmem : ∀ k (hk : k < bs.length), mem (r.rip + BitVec.ofNat 64 k) = bs[k]) :
    stepMem cA aA r mem = stepInstrFlat cA aA i r (r.rip + BitVec.ofNat 64 bs.length) mem := by
  simp only [stepMem, decodeAtMem_of_encode henc hlen hmem]
  rfl

/-- Multi-step execution directly over raw bytes in flat RAM via `stepMem`. -/
def stepN : Nat → (Choice → Bool) → (Nat → Nat) → Regs → FlatMem → Option (Regs × FlatMem)
  | 0, _, _, r, mem => some (r, mem)
  | n + 1, cA, aA, r, mem =>
    match stepMem cA aA r mem with
    | some (r', mem') => stepN n cA aA r' mem'
    | none => none

/-! ## 3. Formal Rattle `X86` Instruction Step Lemmas (Zero `sorry`) -/

def updGpr (g : Gpr → Bits 64) (r : Gpr) (v : Bits 64) : Gpr → Bits 64 :=
  fun x => if x == r then v else g x

private theorem table_set_ofFn (g : Gpr → Bits 64) (r : Gpr) (v : Bits 64) :
    (Table.ofFn g).set r v = Table.ofFn (updGpr g r v) := by
  cases r <;> rfl

private theorem bare_with_rip (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) :
    { makeBareRegs g rip fl with rip := nextRip } = makeBareRegs g nextRip fl := rfl

private theorem bare_gpr (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).gpr = Table.ofFn g := rfl

private theorem bare_rip (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).rip = rip := rfl

def loc8 (addr : Nat) : Loc := List.range' addr 8

def readMem64 (mem : FlatMem) (addr : Nat) : Bits 64 :=
  Bits.ofBytes 64 ((loc8 addr).map fun a => mem (BitVec.ofNat 64 a))

def writeMem64 (mem : FlatMem) (addr : Nat) (v : Bits 64) : FlatMem :=
  applyBytesFlat mem ((loc8 addr).place v)

private theorem runProgFlat_forM_anyBool (cA : Choice → Bool) (aA : Nat → Nat)
    (c : Sem.Env) (flags : List Flag) (r : Regs) (mem : FlatMem) :
    ∃ fl', runProgFlat cA aA
      (((Sem.forM (fun flag => do Sem.setFlag flag (← Sem.anyBool)) flags) c r).bind fun x => .ret x.2) mem =
      some ({ r with flags := fl' }, mem) := by
  induction flags generalizing r with
  | nil => exact ⟨r.flags, rfl⟩
  | cons flag rest ih =>
    have h10 : (1 == 0) = false := rfl
    have hstep :
        runProgFlat cA aA
          (((Sem.forM (fun fl => do Sem.setFlag fl (← Sem.anyBool)) (flag :: rest)) c r).bind fun x => .ret x.2) mem =
        runProgFlat cA aA
          (((Sem.forM (fun fl => do Sem.setFlag fl (← Sem.anyBool)) rest) c
            { r with flags := r.flags.set (aA 1 != 0) flag }).bind fun x => .ret x.2) mem := by
      simp only [Sem.forM, Sem.anyBool, Sem.lift, Sem.setFlag, Sem.setFlags, Sem.modifyRegs,
        Prog.anyBool, Prog.anyUpTo, Prog.request, Bind.bind, Pure.pure, h10, Bool.false_eq_true,
        ↓reduceIte, Prog.bind, runProgFlat]
    rw [hstep]
    exact ih _

private theorem runProgFlat_forM_const (cA : Choice → Bool) (aA : Nat → Nat)
    (c : Sem.Env) (flags : List Flag) (fv : Flag → Bool) (r : Regs) (mem : FlatMem) :
    ∃ fl', runProgFlat cA aA
      (((Sem.forM (fun flag => Sem.setFlag flag (fv flag)) flags) c r).bind fun x => .ret x.2) mem =
      some ({ r with flags := fl' }, mem) := by
  induction flags generalizing r with
  | nil => exact ⟨r.flags, rfl⟩
  | cons flag rest ih =>
    exact ih { r with flags := r.flags.set (fv flag) flag }

private theorem runProgFlat_flagChange (cA : Choice → Bool) (aA : Nat → Nat)
    (c : Sem.Env) (fc : FlagChange) (r : Regs) (mem : FlatMem) :
    ∃ fl', runProgFlat cA aA ((fc.write c r).bind fun x => .ret x.2) mem =
      some ({ r with flags := fl' }, mem) := by
  cases fc with
  | exact set => exact ⟨set r.flags, rfl⟩
  | @leaving set undef u n ops =>
    change ∃ fl', runProgFlat cA aA
      (((Sem.undefine u ops undef) c { r with flags := set r.flags }).bind fun x => .ret x.2) mem = _
    simp only [Sem.undefine, Sem.shows, Sem.lift, Prog.shows, Prog.request,
      Bind.bind, Prog.bind, runProgFlat]
    cases cA (.free u)
    · have h := runProgFlat_forM_const cA aA c undef
        (fun fl => (Flags.ofBits (c.cpu.result u 64 (c.start.flags.toBits.toNat :: n :: ops.map Bits.toNat))).get fl)
        { r with flags := set r.flags } mem
      simpa only [Bool.false_eq_true, ↓reduceIte, Sem.startRegs, Sem.cpu, Bind.bind, Prog.bind] using h
    · simpa only [↓reduceIte, Bind.bind] using
        runProgFlat_forM_anyBool cA aA c undef { r with flags := set r.flags } mem

theorem step_movRR64 (cA : Choice → Bool) (aA : Nat → Nat) (dst src : Gpr)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem) :
    stepInstrFlat cA aA (.move (.mov .b64 (.reg (.low dst) (.reg (.low src)))))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g dst (g src)) nextRip fl, mem) := by
  have hlt : (64 <ᵇ 32) = false := rfl
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Move.run, TwoOperands.readRight, TwoOperands.left,
    RegMemImm.read, RegMem.write, readReg, writeReg, readGpr, writeGpr,
    Sem.run, Sem.gpr, Sem.setGpr, Sem.regs, Sem.modifyRegs,
    Bind.bind, Pure.pure, Prog.bind, runProgFlat,
    makeBareRegs, Size.bits, Bits.zext, BitVec.setWidth_eq, hlt, Bool.false_eq_true, ↓reduceIte,
    Table.get_ofFn, table_set_ofFn]

theorem step_movImm32 (cA : Choice → Bool) (aA : Nat → Nat) (dst : Gpr) (imm : Bits 32)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem) :
    stepInstrFlat cA aA (.move (.mov .b32 (.reg (.low dst) (.imm imm))))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g dst (Bits.zext 64 imm)) nextRip fl, mem) := by
  have hlt : (32 <ᵇ 32) = false := rfl
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Move.run, TwoOperands.readRight, TwoOperands.left,
    RegMemImm.read, RegMem.write, writeReg, writeGpr,
    Sem.run, Sem.gpr, Sem.setGpr, Sem.regs, Sem.modifyRegs,
    Bind.bind, Pure.pure, Prog.bind, runProgFlat,
    makeBareRegs, Size.bits, Bits.zext, hlt, Bool.false_eq_true, ↓reduceIte,
    table_set_ofFn]

theorem step_aluRR64 (cA : Choice → Bool) (aA : Nat → Nat) (op : AluOp) (dst src : Gpr)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem) :
    ∃ fl', stepInstrFlat cA aA
      (.arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g dst (op.apply (g dst) (g src))) nextRip fl', mem) := by
  have hlt : (64 <ᵇ 32) = false := rfl
  obtain ⟨fl', hfl⟩ := runProgFlat_flagChange cA aA ⟨targetCpu, makeBareRegs g nextRip fl⟩
    (op.flags (g dst) (g src) (op.apply (g dst) (g src)))
    (makeBareRegs (updGpr g dst (op.apply (g dst) (g src))) nextRip fl) mem
  refine ⟨fl', ?_⟩
  unfold stepInstrFlat; rw [bare_with_rip]
  simpa only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Arithmetic.run, Ndd.readSource, Ndd.dest, Ndd.modifyWithFlags, Ndd.flagsFirst,
    RmwDest.flagsFirst, Ndd.modify, RmwDest.modify, RegMemImm.read, readReg, writeReg,
    readGpr, writeGpr, FlagEffect.write, Sem.run, Sem.gpr, Sem.setGpr, Sem.regs,
    Sem.modifyRegs, Bind.bind, Pure.pure, Prog.bind, makeBareRegs, Size.bits, Bits.zext,
    BitVec.setWidth_eq, hlt, Bool.false_eq_true, ↓reduceIte, Table.get_ofFn, table_set_ofFn] using hfl

theorem step_aluRI64 (cA : Choice → Bool) (aA : Nat → Nat) (op : AluOp) (dst : Gpr) (imm : Bits 64)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem) :
    ∃ fl', stepInstrFlat cA aA
      (.arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.imm imm))) .set))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g dst (op.apply (g dst) imm)) nextRip fl', mem) := by
  have hlt : (64 <ᵇ 32) = false := rfl
  obtain ⟨fl', hfl⟩ := runProgFlat_flagChange cA aA ⟨targetCpu, makeBareRegs g nextRip fl⟩
    (op.flags (g dst) imm (op.apply (g dst) imm))
    (makeBareRegs (updGpr g dst (op.apply (g dst) imm)) nextRip fl) mem
  refine ⟨fl', ?_⟩
  unfold stepInstrFlat; rw [bare_with_rip]
  simpa only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Arithmetic.run, Ndd.readSource, Ndd.dest, Ndd.modifyWithFlags, Ndd.flagsFirst,
    RmwDest.flagsFirst, Ndd.modify, RmwDest.modify, RegMemImm.read, readReg, writeReg,
    readGpr, writeGpr, FlagEffect.write, Sem.run, Sem.gpr, Sem.setGpr, Sem.regs,
    Sem.modifyRegs, Bind.bind, Pure.pure, Prog.bind, makeBareRegs, Size.bits, Bits.zext,
    BitVec.setWidth_eq, hlt, Bool.false_eq_true, ↓reduceIte, Table.get_ofFn, table_set_ofFn] using hfl

theorem step_shrCl63 (cA : Choice → Bool) (aA : Nat → Nat) (dst : Gpr)
    (g : Gpr → Bits 64) (hcl : g .rcx = 63#64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem) :
    ∃ fl', stepInstrFlat cA aA
      (.shift (.shift .shr .b64 (.inPlace (.reg (.low dst))) .cl .set))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g dst (g dst >>> 63)) nextRip fl', mem) := by
  have hk : (Bits.slice (BitVec.setWidth 8 63#64) 0 6).toNat = 63 := by decide
  have hlt : (64 <ᵇ 32) = false := rfl
  have hle : (64 ≤ᵇ 63) = false := rfl
  have hne : (63 != 0) = true := rfl
  obtain ⟨fl', hfl⟩ := runProgFlat_flagChange cA aA ⟨targetCpu, makeBareRegs g nextRip fl⟩
    (ShiftOp.shr.flags (g dst) (g dst >>> 63) 63 (ShiftOp.shr.carry (g dst) (g dst >>> 63) 63) false false)
    (makeBareRegs (updGpr g dst (g dst >>> 63)) nextRip fl) mem
  refine ⟨fl', ?_⟩
  unfold stepInstrFlat; rw [bare_with_rip]
  simpa only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Shift.run, ShiftCount.masked, ShiftCount.read, ShiftCount.isConstant, ShiftCount.isDirect,
    shiftWithFlags, shiftBy, Ndd.unlocked, RegMem.rmwDest, Ndd.modify, RmwDest.modify,
    ShiftOp.loose, ShiftOp.apply, countBits, readReg, writeReg, readGpr, writeGpr,
    FlagEffect.write, Sem.run, Sem.gpr, Sem.setGpr, Sem.regs, Sem.modifyRegs, Sem.when,
    Sem.quirk, Sem.cpu, Bind.bind, Pure.pure, Prog.bind, makeBareRegs, Size.bits, Bits.zext,
    Bits.field, BitVec.setWidth_eq, Table.get_ofFn, table_set_ofFn, hcl, hk, hlt, hle, hne,
    Bool.false_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true] using hfl

/-! ### Bare-mode Segmentation, Paging, Stack & Memory Step Lemmas -/

private theorem bare_mode (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).mode = .long64 := rfl
private theorem bare_in64 (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).in64BitMode = true := rfl
private theorem bare_ignoresTags (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).ignoresTags = false := rfl
private theorem bare_addrWidth (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).addressWidth = .b64 := rfl
private theorem bare_checksAlign (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    Sem.checksAlignment (makeBareRegs g rip fl) = false := rfl
private theorem bare_cr4_linearBits (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).cr4.linearBits = 48 := rfl
private theorem bare_shadowActive (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    (makeBareRegs g rip fl).shadowActive = false := rfl
private theorem bare_stackBits (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) :
    Sem.stackBits (makeBareRegs g rip fl) = 64 := rfl

private theorem ble_true_of_le {a b : Nat} (h : a ≤ b) : (a ≤ᵇ b) = true :=
  Nat.ble_eq.mpr h

private theorem loc8_headD (addr : Nat) : (loc8 addr).headD 0 = addr := rfl
private theorem loc8_length (addr : Nat) : (loc8 addr).length = 8 := rfl

private theorem bare_linearAddress_ss (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags)
    (addr : Bits 64) (size : Nat) (kind : AccessKind)
    (hcan : canonicalAt 48 addr = true ∧ canonicalAt 48 (addr + Bits.ofNat 64 (size - 1)) = true)
    (c : Sem.Env) :
    Sem.linearAddress .ss addr size kind c (makeBareRegs g rip fl) =
    .ret (addr, makeBareRegs g rip fl) := by
  have hcr : Segmentation.canonicalRange (makeBareRegs g rip fl) addr size = true := by
    simp only [Segmentation.canonicalRange, Segmentation.canonical, Segmentation.lastByte,
      bare_cr4_linearBits, hcan.1, hcan.2, Bool.and_self]
  have hst : Segmentation.start (makeBareRegs g rip fl) .ss addr = addr := by
    simp only [Segmentation.start, bare_in64, bare_addrWidth, Segmentation.longModeBase,
      Size32Up.wrap, ↓reduceIte, BitVec.zero_add, Bits.zext, BitVec.setWidth_eq]
  have hss : (Seg.ss == .fs || Seg.ss == .gs) = false := rfl
  simp only [Sem.linearAddress, Segmentation.linear, bare_mode, Segmentation.flat,
    bare_ignoresTags, Bool.not_false, Bool.or_true, ↓reduceIte, Segmentation.checked,
    hst, hcr, hss, Bool.false_and, Bool.false_eq_true, Sem.regs, Sem.lift, Sem.whenShownIf,
    Sem.when, Sem.checkLass, Sem.raiseIf, Sem.programAccess,
    Bind.bind, Pure.pure, Prog.bind]
  cases kind <;> rfl

private theorem bare_linearAddress_cs_exec (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags)
    (addr : Bits 64) (hcan : canonicalAt 48 addr = true) (c : Sem.Env) :
    Sem.linearAddress .cs addr 1 .execute c (makeBareRegs g rip fl) =
    .ret (addr, makeBareRegs g rip fl) := by
  have hcr : Segmentation.canonicalRange (makeBareRegs g rip fl) addr 1 = true := by
    simp only [Segmentation.canonicalRange, Segmentation.canonical, Segmentation.lastByte,
      bare_cr4_linearBits, Bits.ofNat, Nat.sub_self, BitVec.add_zero, hcan, Bool.and_self]
  have hst : Segmentation.start (makeBareRegs g rip fl) .cs addr = addr := by
    simp only [Segmentation.start, bare_in64, bare_addrWidth, Segmentation.longModeBase,
      Size32Up.wrap, ↓reduceIte, BitVec.zero_add, Bits.zext, BitVec.setWidth_eq]
  have hcs : (Seg.cs == .fs || Seg.cs == .gs) = false := rfl
  simp only [Sem.linearAddress, Segmentation.linear, bare_mode, Segmentation.flat,
    bare_ignoresTags, Bool.not_false, Bool.or_true, ↓reduceIte, Segmentation.checked,
    hst, hcr, hcs, Bool.false_and, Bool.false_eq_true, Sem.regs, Sem.lift, Sem.whenShownIf,
    Sem.when, Bind.bind, Pure.pure, Prog.bind, bne_self_eq_false]

private theorem bare_locate_ss_8 (cA : Choice → Bool) (aA : Nat → Nat)
    (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags) (addr : Bits 64) (kind : AccessKind)
    (hcan : canonicalAt 48 addr = true ∧ canonicalAt 48 (addr + 7#64) = true)
    (halign : addr.toNat % 8 = 0)
    (c : Sem.Env) (k : Loc × Regs → Prog Regs) (mem : FlatMem) :
    let r := makeBareRegs g rip fl
    runProgFlat cA aA ((Sem.locate .ss addr 8 kind c r).bind k) mem =
    runProgFlat cA aA (k (loc8 addr.toNat, r)) mem := by
  have hpage : (min 8 (pageBytes - addr.toNat % pageBytes) == 8) = true := by
    simp only [pageBytes, beq_iff_eq]; omega
  have hline : (8 ≤ᵇ lineBytes - addr.toNat % lineBytes) = true := by
    apply ble_true_of_le; simp only [lineBytes]; omega
  have hlin := bare_linearAddress_ss g rip fl addr 8 kind hcan c
  have hwrap : Size32Up.wrap (makeBareRegs g rip fl).addressWidth addr = addr := by
    simp only [bare_addrWidth, Size32Up.wrap, Bits.zext, BitVec.setWidth_eq]
  simp only [Sem.locate, Sem.locatePages, Sem.linearAligned, Sem.attempt, Sem.detach,
    Sem.checkAlignment, bare_checksAlign, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Sem.programAccess, Sem.regs, Sem.lift, Sem.when,
    hlin, Physical.locate, Physical.locateLines, Physical.locateInPage, Physical.translate,
    hpage, hline, hwrap, Bind.bind, Pure.pure, Prog.bind, Prog.attempt, Prog.request,
    runProgFlat, loc8]

private theorem bare_load64 (cA : Choice → Bool) (aA : Nat → Nat)
    (addr : Nat) (halign : addr % 8 = 0)
    (c : Sem.Env) (r : Regs) (k : Bits 64 × Regs → Prog Regs) (mem : FlatMem) :
    runProgFlat cA aA ((Sem.load 64 (loc8 addr) c r).bind k) mem =
    runProgFlat cA aA (k (readMem64 mem addr, r)) mem := by
  have hw : Physical.within 8 addr 8 = true := by
    simp only [Physical.within]; apply ble_true_of_le; omega
  simp only [Sem.load, Sem.loadAs, Sem.lift, Sem.cpu,
    Physical.load, Physical.split, Physical.tears, Physical.tearing, Physical.loadPieces,
    Physical.loadPiece, loc8_headD, loc8_length, hw, Bool.false_eq_true, ↓reduceIte,
    Prog.mapM, Prog.request, Bind.bind, Pure.pure, Prog.bind, runProgFlat,
    readMem64, Bits.zext, Nat.mul_zero, BitVec.shiftLeft_zero, List.foldl, BitVec.zero_or]
  have hcast :
      BitVec.setWidth 64 (Bits.ofBytes (8 * 8) ((loc8 addr).map fun a => mem (BitVec.ofNat 64 a))) =
      Bits.ofBytes 64 ((loc8 addr).map fun a => mem (BitVec.ofNat 64 a)) :=
    BitVec.setWidth_eq _
  rw [hcast]

private theorem bare_store64 (cA : Choice → Bool) (aA : Nat → Nat)
    (addr : Nat) (halign : addr % 8 = 0) (v : Bits 64)
    (c : Sem.Env) (r : Regs) (k : Unit × Regs → Prog Regs) (mem : FlatMem) :
    runProgFlat cA aA ((Sem.store (loc8 addr) v c r).bind k) mem =
    runProgFlat cA aA (k ((), r)) (writeMem64 mem addr v) := by
  have hw : Physical.within 8 addr 8 = true := by
    simp only [Physical.within]; apply ble_true_of_le; omega
  have h64 : (64 <ᵇ 64) = false := rfl
  simp only [Sem.store, Sem.storeAs, Sem.lift, Sem.cpu,
    Physical.store, Physical.split, Physical.tears, Physical.tearing, Physical.storePieces,
    Physical.mayRepeat, Physical.storePiece, loc8_headD, loc8_length,
    hw, h64, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Prog.showsIf, Prog.forM, Prog.request, Bind.bind, Pure.pure, Prog.bind, runProgFlat,
    writeMem64, Nat.mul_zero, BitVec.ushiftRight_zero]

private theorem bare_moveStack (g : Gpr → Bits 64) (rip : Bits 64) (fl : Flags)
    (delta : Bits 64) (c : Sem.Env) :
    Sem.moveStack delta c (makeBareRegs g rip fl) =
    .ret ((), makeBareRegs (updGpr g .rsp (g .rsp + delta)) rip fl) := by
  have h64_32 : (64 == 32) = false := rfl
  have hslice : ∀ v : Bits 64, Bits.slice v 0 64 = v := fun v => by
    simp only [Bits.slice, BitVec.ushiftRight_zero, Bits.zext, BitVec.setWidth_eq]
  have hsplice : ∀ old v : Bits 64, Bits.splice old 0 v = v := fun old v => by
    simp only [Bits.splice, hslice, Bits.zext, BitVec.setWidth_eq, BitVec.shiftLeft_zero]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  simp only [Sem.moveStack, Sem.setStack, Sem.gpr, Sem.setGpr, Sem.regs, Sem.modifyRegs,
    Sem.usuallyIf, bare_stackBits, bare_gpr, h64_32, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Pure.pure, Prog.bind, Table.get_ofFn, table_set_ofFn, hslice, hsplice]
  rfl

private theorem slice64_eq (v : Bits 64) : Bits.slice v 0 64 = v := by
  simp only [Bits.slice, BitVec.ushiftRight_zero, Bits.zext, BitVec.setWidth_eq]

theorem step_push64 (cA : Choice → Bool) (aA : Nat → Nat) (src : Gpr)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem)
    (hcan : canonicalAt 48 (g .rsp - 8#64) = true ∧ canonicalAt 48 ((g .rsp - 8#64) + 7#64) = true)
    (halign : (g .rsp - 8#64).toNat % 8 = 0) :
    stepInstrFlat cA aA (.stack (.push .b64 (.reg (.low src))))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g .rsp (g .rsp - 8#64)) nextRip fl,
          writeMem64 mem (g .rsp - 8#64).toNat (g src)) := by
  have hsub : g .rsp + -Bits.ofNat 64 (1 * (64 / 8)) = g .rsp - 8#64 := by
    change g .rsp + -8#64 = g .rsp - 8#64
    exact (BitVec.sub_eq_add_neg _ _).symm
  have h648 : 64 / 8 = 8 := rfl
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    StackInstr.run, RegMemImm.read, readReg, readGpr, Sem.pushValue, Sem.stackSlot,
    Sem.stackOffset, bare_stackBits, bare_gpr, Sem.run, Sem.gpr, Sem.regs,
    Bind.bind, Pure.pure, Prog.bind, Prog.bind_assoc, Size.bits, Bits.zext, BitVec.setWidth_eq,
    Table.get_ofFn, hsub, slice64_eq, h648]
  rw [bare_locate_ss_8 cA aA g nextRip fl (g .rsp - 8#64) .write hcan halign]
  rw [bare_store64 cA aA (g .rsp - 8#64).toNat halign (g src)]
  rw [bare_moveStack]
  have hneg8 : (-Bits.ofNat 64 8 : Bits 64) = -8#64 := rfl
  simp only [Prog.bind, runProgFlat, hneg8, ← BitVec.sub_eq_add_neg]

theorem step_pop64 (cA : Choice → Bool) (aA : Nat → Nat) (dst : Gpr)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem)
    (hcan : canonicalAt 48 (g .rsp) = true ∧ canonicalAt 48 (g .rsp + 7#64) = true)
    (halign : (g .rsp).toNat % 8 = 0) :
    stepInstrFlat cA aA (.stack (.pop .b64 (.reg (.low dst))))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr (updGpr g .rsp (g .rsp + 8#64)) dst (readMem64 mem (g .rsp).toNat))
            nextRip fl, mem) := by
  have hadd0 : g .rsp + 0#64 = g .rsp := BitVec.add_zero _
  have hlt : (64 <ᵇ 32) = false := rfl
  have h648 : 64 / 8 = 8 := rfl
  have h8 : Bits.ofNat 64 8 = 8#64 := rfl
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    StackInstr.run, popInto, Sem.popValue, Sem.stackOffset, bare_stackBits, bare_gpr,
    writeReg, writeGpr, Sem.run, Sem.gpr, Sem.setGpr, Sem.regs, Sem.modifyRegs,
    Bind.bind, Pure.pure, Prog.bind, Prog.bind_assoc, Size.bits, Size16Up.size,
    Bits.zext, BitVec.setWidth_eq, Table.get_ofFn, hadd0, slice64_eq, h648]
  rw [bare_locate_ss_8 cA aA g nextRip fl (g .rsp) .read hcan halign]
  rw [bare_load64 cA aA (g .rsp).toNat halign]
  rw [bare_moveStack]
  simp only [Prog.bind, runProgFlat, bare_gpr, hlt, Bool.false_eq_true, ↓reduceIte,
    table_set_ofFn, h8]
  rfl

theorem step_loadMem64_rbp (cA : Choice → Bool) (aA : Nat → Nat) (dst : Gpr) (disp : Bits 64)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem)
    (hcan : canonicalAt 48 (g .rbp + disp) = true ∧ canonicalAt 48 ((g .rbp + disp) + 7#64) = true)
    (halign : (g .rbp + disp).toNat % 8 = 0) :
    stepInstrFlat cA aA
      (.move (.mov .b64 (.reg (.low dst)
        (.mem { seg := .ss, origin := .regs (some .rbp) none, disp := disp, addressSize := .b64 }))))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g dst (readMem64 mem (g .rbp + disp).toNat)) nextRip fl, mem) := by
  have hlt : (64 <ᵇ 32) = false := rfl
  have hea : Bits.zext 64 (Bits.zext 64 ((g .rbp + 0#64) + disp)) = g .rbp + disp := by
    simp only [BitVec.add_zero, Bits.zext, BitVec.setWidth_eq]
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Move.run, TwoOperands.readRight, TwoOperands.left, RegMemImm.read, RegMem.write,
    readMem, locateMem, effectiveAddress, AddrOrigin.value, Address.width, Size16Up.bits,
    writeReg, writeGpr, Sem.run, Sem.gpr, Sem.setGpr, Sem.regs, Sem.modifyRegs, bare_gpr,
    Bind.bind, Pure.pure, Prog.bind, Prog.bind_assoc, Size.bits, Size.bytes, Option.map, Option.getD,
    Table.get_ofFn, hea]
  rw [bare_locate_ss_8 cA aA g nextRip fl (g .rbp + disp) .read hcan halign]
  rw [bare_load64 cA aA (g .rbp + disp).toNat halign]
  simp only [runProgFlat, bare_gpr, hlt, Bool.false_eq_true, ↓reduceIte,
    Bits.zext, BitVec.setWidth_eq, table_set_ofFn]
  rfl

theorem step_storeMem64_rbp (cA : Choice → Bool) (aA : Nat → Nat) (disp : Bits 64) (src : Gpr)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem)
    (hcan : canonicalAt 48 (g .rbp + disp) = true ∧ canonicalAt 48 ((g .rbp + disp) + 7#64) = true)
    (halign : (g .rbp + disp).toNat % 8 = 0) :
    stepInstrFlat cA aA
      (.move (.mov .b64 (.mem
        { seg := .ss, origin := .regs (some .rbp) none, disp := disp, addressSize := .b64 }
        (.reg (.low src)))))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs g nextRip fl, writeMem64 mem (g .rbp + disp).toNat (g src)) := by
  have h648 : 64 / 8 = 8 := rfl
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Move.run, TwoOperands.readRight, TwoOperands.left, RegImm.read, RegMem.write,
    writeMem, locateMem, effectiveAddress, AddrOrigin.value, Address.width, Size16Up.bits,
    readReg, readGpr, Sem.run, Sem.gpr, Sem.regs, bare_gpr,
    Bind.bind, Pure.pure, Prog.bind, Prog.bind_assoc, Size.bits, Size.bytes, Option.map, Option.getD,
    Bits.zext, BitVec.setWidth_eq, BitVec.add_zero, Table.get_ofFn, h648]
  rw [bare_locate_ss_8 cA aA g nextRip fl (g .rbp + disp) .write hcan halign]
  rw [bare_store64 cA aA (g .rbp + disp).toNat halign (g src)]
  rfl

theorem step_ret64 (cA : Choice → Bool) (aA : Nat → Nat)
    (g : Gpr → Bits 64) (rip nextRip : Bits 64) (fl : Flags) (mem : FlatMem)
    (hcanRsp : canonicalAt 48 (g .rsp) = true ∧ canonicalAt 48 (g .rsp + 7#64) = true)
    (halign : (g .rsp).toNat % 8 = 0)
    (hcanRet : canonicalAt 48 (readMem64 mem (g .rsp).toNat) = true) :
    stepInstrFlat cA aA (.branch (.ret .b64 0#16))
      (makeBareRegs g rip fl) nextRip mem =
    some (makeBareRegs (updGpr g .rsp (g .rsp + 8#64)) (readMem64 mem (g .rsp).toNat) fl, mem) := by
  have hadd0 : g .rsp + 0#64 = g .rsp := BitVec.add_zero _
  have h648 : 64 / 8 = 8 := rfl
  have h8 : Bits.ofNat 64 8 = 8#64 := rfl
  have hpop0 : (BitVec.setWidth 64 0#16 : Bits 64) = 0#64 := rfl
  unfold stepInstrFlat; rw [bare_with_rip]
  simp only [Instr.dispatch, Instr.unit, ExecUnit.enter, Instr.exec,
    Branch.run, popReturn, bare_shadowActive, Bool.false_eq_true, ↓reduceIte,
    Sem.popValue, Sem.stackOffset, bare_stackBits, bare_gpr, jumpTo, Sem.jump, Sem.checkTarget,
    Sem.void, Sem.fence, Sem.ask, Sem.lift, Sem.run, Sem.regs, Sem.modifyRegs,
    Bind.bind, Pure.pure, Prog.bind, Prog.bind_assoc, Size.bits, Size16Up.size,
    Bits.zext, BitVec.setWidth_eq, Table.get_ofFn, hadd0, slice64_eq, h648]
  rw [bare_locate_ss_8 cA aA g nextRip fl (g .rsp) .read hcanRsp halign]
  rw [bare_load64 cA aA (g .rsp).toNat halign]
  rw [bare_moveStack]
  simp only [Prog.bind, h8]
  rw [bare_linearAddress_cs_exec _ _ _ _ hcanRet]
  simp only [Prog.bind, Prog.request, runProgFlat, bare_with_rip, hpop0]
  rw [bare_moveStack]
  simp only [Prog.bind, runProgFlat, BitVec.add_zero]
  have hupd_id :
      updGpr (updGpr g .rsp (g .rsp + 8#64)) .rsp (g .rsp + 8#64) =
      updGpr g .rsp (g .rsp + 8#64) := by
    funext x; by_cases hx : x == Gpr.rsp <;> simp [updGpr, hx]
  have hget : updGpr g .rsp (g .rsp + 8#64) .rsp = g .rsp + 8#64 := by simp [updGpr]
  simp only [hget, hupd_id]

/-! ## 4. Flat Memory / 8-Slot Frame Separation Lemmas -/

private theorem applyBytesFlat_cons (mem : FlatMem) (p : PAddr × Byte) (rest : Bytes) :
    applyBytesFlat mem (p :: rest) =
    applyBytesFlat (writeByte mem (BitVec.ofNat 64 p.1) p.2) rest := rfl

private theorem applyBytesFlat_unchanged (mem : FlatMem) (bs : Bytes) (a : BitVec 64)
    (h : ∀ p ∈ bs, BitVec.ofNat 64 p.1 ≠ a) :
    applyBytesFlat mem bs a = mem a := by
  induction bs generalizing mem with
  | nil => rfl
  | cons p rest ih =>
    rw [applyBytesFlat_cons, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have hne : a ≠ BitVec.ofNat 64 p.1 := (h p (List.mem_cons_self ..)).symm
    simp [writeByte, beq_false_of_ne hne]

private theorem applyBytesFlat_hit (mem : FlatMem) (bs : Bytes) (k : Nat) (hk : k < bs.length)
    (hnodup : ∀ i j, i < bs.length → j < bs.length → i ≠ j →
      BitVec.ofNat 64 bs[i]!.1 ≠ BitVec.ofNat 64 bs[j]!.1) :
    applyBytesFlat mem bs (BitVec.ofNat 64 bs[k]!.1) = bs[k]!.2 := by
  induction bs generalizing mem k with
  | nil => simp at hk
  | cons p rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem!_cons_zero]
      rw [applyBytesFlat_cons, applyBytesFlat_unchanged]
      · simp [writeByte]
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have := hnodup (j + 1) 0 (by simp; omega) (by simp) (by omega)
        simpa [hj] using this
    | succ k' =>
      simp only [List.getElem!_cons_succ]
      rw [applyBytesFlat_cons]
      apply ih (writeByte mem (BitVec.ofNat 64 p.1) p.2) k' (by simp at hk; omega)
      intro i j hi hj hij
      have := hnodup (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      simpa [hi, hj] using this

theorem writeMem64_disjoint_byte (mem : FlatMem) (addr : Nat) (v : Bits 64) (p : BitVec 64)
    (hbound : addr + 8 < 2 ^ 64) (hdisj : p.toNat < addr ∨ addr + 8 ≤ p.toNat) :
    writeMem64 mem addr v p = mem p := by
  apply applyBytesFlat_unchanged
  intro q hq
  simp only [Loc.place, loc8, List.range', List.zipIdx, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega)] at hto
    omega)

theorem readMem64_writeMem64_ne (mem : FlatMem) (a1 a2 : Nat) (v : Bits 64)
    (hb1 : a1 + 8 < 2 ^ 64) (hb2 : a2 + 8 < 2 ^ 64)
    (hdisj : a1 + 8 ≤ a2 ∨ a2 + 8 ≤ a1) :
    readMem64 (writeMem64 mem a1 v) a2 = readMem64 mem a2 := by
  simp only [readMem64]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [loc8, List.mem_range'] at hx
  rcases hx with ⟨hlo, hhi, _⟩
  apply writeMem64_disjoint_byte mem a1 v (BitVec.ofNat 64 x) hb1
  have hto : (BitVec.ofNat 64 x).toNat = x := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hto]; omega

private theorem bits_ofBytes_lanes64 (v : Bits 64) :
    Bits.ofBytes 64 (List.ofFn fun i : Fin 8 => Bits.lane v 8 i.val) = v := by
  have hto : v.toBytes = List.ofFn (fun i : Fin 8 => Bits.lane v 8 i.val) := by
    apply List.ext_getElem
    · simp [Bits.toBytes]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, Bits.toBytes, List.getElem_map, List.getElem_range]
  rw [← hto]
  simpa [Bits.zext, BitVec.setWidth_eq] using Encode.ofBytes_toBytes (n := 64) (by decide) 64 v

theorem readMem64_writeMem64_eq (mem : FlatMem) (addr : Nat) (v : Bits 64)
    (hb : addr + 8 < 2 ^ 64) :
    readMem64 (writeMem64 mem addr v) addr = v := by
  simp only [readMem64]
  have hmap :
      ((loc8 addr).map fun a => writeMem64 mem addr v (BitVec.ofNat 64 a)) =
      List.ofFn (fun i : Fin 8 => Bits.lane v 8 i.val) := by
    apply List.ext_getElem
    · simp [loc8]
    · intro k hk1 hk2
      have hk : k < 8 := by simpa using hk2
      simp only [List.getElem_map, List.getElem_ofFn]
      have hloc_k : (loc8 addr)[k]'(by simp [loc8]; omega) = addr + k := by
        simp [loc8, List.getElem_range']
      change writeMem64 mem addr v (BitVec.ofNat 64 ((loc8 addr)[k]'(by simp [loc8]; omega))) =
        Bits.lane v 8 k
      rw [hloc_k]
      have hbs_k : ((loc8 addr).place v)[k]! = (addr + k, Bits.lane v 8 k) := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Loc.place, loc8]; omega)]
        simp [Loc.place, loc8, List.getElem_range']
      have hhit := applyBytesFlat_hit mem ((loc8 addr).place v) k (by simp [Loc.place, loc8]; omega)
        (by
          intro i j hi hj hij
          simp only [Loc.place, loc8, List.length_map, List.length_zipIdx, List.length_range'] at hi hj
          have hgi : ((loc8 addr).place v)[i]!.1 = addr + i := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Loc.place, loc8]; omega)]
            simp [Loc.place, loc8, List.getElem_range']
          have hgj : ((loc8 addr).place v)[j]!.1 = addr + j := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Loc.place, loc8]; omega)]
            simp [Loc.place, loc8, List.getElem_range']
          rw [hgi, hgj]
          intro heq
          have hto := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at hto
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
          omega)
      rw [hbs_k] at hhit
      simpa [writeMem64] using hhit
  rw [hmap]
  exact bits_ofBytes_lanes64 v

private theorem ofBytes64_eq_zero_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (hz : Bits.ofBytes 64 [b0, b1, b2, b3, b4, b5, b6, b7] = 0#64) :
    b0 = 0#8 ∧ b1 = 0#8 ∧ b2 = 0#8 ∧ b3 = 0#8 ∧ b4 = 0#8 ∧ b5 = 0#8 ∧ b6 = 0#8 ∧ b7 = 0#8 := by
  have hto := congrArg BitVec.toNat hz
  simp only [Bits.ofBytes, Bits.ofList, Bits.ofNat, List.foldr, BitVec.toNat_ofNat] at hto
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  have hmod :
      (b0.toNat + 2 ^ 8 * (b1.toNat + 2 ^ 8 * (b2.toNat + 2 ^ 8 * (b3.toNat +
        2 ^ 8 * (b4.toNat + 2 ^ 8 * (b5.toNat + 2 ^ 8 * (b6.toNat + 2 ^ 8 * (b7.toNat + 2 ^ 8 * 0)))))))) % 2 ^ 64 =
      b0.toNat + 2 ^ 8 * (b1.toNat + 2 ^ 8 * (b2.toNat + 2 ^ 8 * (b3.toNat +
        2 ^ 8 * (b4.toNat + 2 ^ 8 * (b5.toNat + 2 ^ 8 * (b6.toNat + 2 ^ 8 * (b7.toNat + 2 ^ 8 * 0))))))) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hto
  have hz8 : (0#8 : BitVec 8).toNat = 0 := rfl
  refine ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
          BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
          BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
          BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem readMem64_eq_zero_byte (mem : FlatMem) (addr : Nat) (hb : addr + 8 < 2 ^ 64)
    (hz : readMem64 mem addr = 0#64) (k : Nat) (hk : k < 8) :
    mem (BitVec.ofNat 64 addr + BitVec.ofNat 64 k) = 0#8 := by
  have haddr : BitVec.ofNat 64 addr + BitVec.ofNat 64 k = BitVec.ofNat 64 (addr + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [haddr]
  simp only [readMem64, loc8, List.range', List.map] at hz
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ofBytes64_eq_zero_8 _ _ _ _ _ _ _ _ hz
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7

/-! ## 5. Fast 24-Field Symbolic FrameState Engine & Soundness -/

def codeBaseNat : Nat := 0x400000
def frameBaseNat : Nat := 0x7FFEFFC0
def retAddrNat : Nat := 0x900000

/-- Flat 24-field symbolic state (16 architectural GPRs + 8 stack frame slots).
    Zero nested `if`-chains: symbolic execution of 75 instructions reduces in < 50 ms. -/
structure FrameState where
  rax : Bits 64
  rcx : Bits 64
  rdx : Bits 64
  rbx : Bits 64
  rsp : Bits 64
  rbp : Bits 64
  rsi : Bits 64
  rdi : Bits 64
  r8  : Bits 64
  r9  : Bits 64
  r10 : Bits 64
  r11 : Bits 64
  r12 : Bits 64
  r13 : Bits 64
  r14 : Bits 64
  r15 : Bits 64
  s0  : Bits 64
  s1  : Bits 64
  s2  : Bits 64
  s3  : Bits 64
  s4  : Bits 64
  s5  : Bits 64
  s6  : Bits 64
  s7  : Bits 64

def FrameState.getG (fs : FrameState) : Gpr → Bits 64
  | .rax => fs.rax | .rcx => fs.rcx | .rdx => fs.rdx | .rbx => fs.rbx
  | .rsp => fs.rsp | .rbp => fs.rbp | .rsi => fs.rsi | .rdi => fs.rdi
  | .r8  => fs.r8  | .r9  => fs.r9  | .r10 => fs.r10 | .r11 => fs.r11
  | .r12 => fs.r12 | .r13 => fs.r13 | .r14 => fs.r14 | .r15 => fs.r15
  | _    => 0#64

def FrameState.setG (fs : FrameState) (r : Gpr) (v : Bits 64) : Option FrameState :=
  match r with
  | .rax => some { fs with rax := v } | .rcx => some { fs with rcx := v }
  | .rdx => some { fs with rdx := v } | .rbx => some { fs with rbx := v }
  | .rsp => some { fs with rsp := v } | .rbp => some { fs with rbp := v }
  | .rsi => some { fs with rsi := v } | .rdi => some { fs with rdi := v }
  | .r8  => some { fs with r8  := v } | .r9  => some { fs with r9  := v }
  | .r10 => some { fs with r10 := v } | .r11 => some { fs with r11 := v }
  | .r12 => some { fs with r12 := v } | .r13 => some { fs with r13 := v }
  | .r14 => some { fs with r14 := v } | .r15 => some { fs with r15 := v }
  | _    => none

def FrameState.getS (fs : FrameState) : Nat → Bits 64
  | 0 => fs.s0 | 1 => fs.s1 | 2 => fs.s2 | 3 => fs.s3
  | 4 => fs.s4 | 5 => fs.s5 | 6 => fs.s6 | 7 => fs.s7
  | _ => 0#64

def FrameState.setS (fs : FrameState) (idx : Nat) (v : Bits 64) : FrameState :=
  match idx with
  | 0 => { fs with s0 := v } | 1 => { fs with s1 := v }
  | 2 => { fs with s2 := v } | 3 => { fs with s3 := v }
  | 4 => { fs with s4 := v } | 5 => { fs with s5 := v }
  | 6 => { fs with s6 := v } | 7 => { fs with s7 := v }
  | _ => fs

private theorem FrameState.setG_spec {fs fs' : FrameState} {r : Gpr} {v : Bits 64}
    (h : fs.setG r v = some fs') :
    fs'.getG = updGpr fs.getG r v ∧ (∀ idx < 8, fs'.getS idx = fs.getS idx) := by
  cases r <;> simp only [FrameState.setG] at h <;> try contradiction
  all_goals
    injection h with hfs; subst hfs
    refine ⟨funext fun x => ?_, fun idx _ => ?_⟩
    · cases x <;> rfl
    · cases idx <;> rfl

private theorem FrameState.setS_getG (fs : FrameState) (idx : Nat) (v : Bits 64) :
    (fs.setS idx v).getG = fs.getG := by
  funext x
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases x <;> rfl

private theorem FrameState.setS_getS (fs : FrameState) {idx : Nat} (hidx : idx < 8) (v : Bits 64)
    (j : Nat) (hj : j < 8) :
    (fs.setS idx v).getS j = if j == idx then v else fs.getS j := by
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Refinement invariant linking concrete `FlatMem` to `code` and `FrameState`. -/
def MemRefines (mem : FlatMem) (code : ByteArray) (fs : FrameState) : Prop :=
  (∀ j (hj : j < code.size),
    mem (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 j) = BitVec.ofNat 8 code[j].toNat) ∧
  (∀ idx < 8, readMem64 mem (frameBaseNat + 8 * idx) = fs.getS idx)

/-- Check if an address equals `frameBaseNat + 8 * idx` for `idx < 8`. -/
def slotOfAddr? (addr : Bits 64) : Option Nat :=
  let n := addr.toNat
  if frameBaseNat ≤ n && n < frameBaseNat + 64 && (n - frameBaseNat) % 8 == 0 then
    some ((n - frameBaseNat) / 8)
  else none

private theorem canonicalAt48_of_lt {x : Bits 64} (h : x.toNat < 2 ^ 47) :
    canonicalAt 48 x = true := by
  simp only [canonicalAt, Bool.or_eq_true, beq_iff_eq]
  left
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

private theorem slotOfAddr?_spec {addr : Bits 64} {idx : Nat} (h : slotOfAddr? addr = some idx) :
    idx < 8 ∧ addr.toNat = frameBaseNat + 8 * idx ∧
    canonicalAt 48 addr = true ∧ canonicalAt 48 (addr + 7#64) = true ∧
    addr.toNat % 8 = 0 := by
  simp only [slotOfAddr?, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i hcond
    injection h with hidx
    subst hidx
    have hlo : frameBaseNat ≤ addr.toNat := hcond.1.1
    have hhi : addr.toNat < frameBaseNat + 64 := hcond.1.2
    have hmod : (addr.toNat - frameBaseNat) % 8 = 0 := hcond.2
    have hidx_lt : (addr.toNat - frameBaseNat) / 8 < 8 := by omega
    have haddr_eq : addr.toNat = frameBaseNat + 8 * ((addr.toNat - frameBaseNat) / 8) := by omega
    have halign : addr.toNat % 8 = 0 := by
      simp only [frameBaseNat] at haddr_eq ⊢; omega
    have hcan1 : canonicalAt 48 addr = true :=
      canonicalAt48_of_lt (by simp only [frameBaseNat] at hhi; omega)
    have hcan2 : canonicalAt 48 (addr + 7#64) = true := by
      apply canonicalAt48_of_lt
      have hhi' : BitVec.toNat addr < frameBaseNat + 64 := hhi
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by simp only [frameBaseNat] at hhi'; omega)]
      simp only [frameBaseNat] at hhi'; omega
    exact ⟨hidx_lt, haddr_eq, hcan1, hcan2, halign⟩
  · contradiction

private theorem memRefines_setG {mem : FlatMem} {code : ByteArray} {fs fs' : FrameState}
    {r : Gpr} {v : Bits 64} (href : MemRefines mem code fs) (h : fs.setG r v = some fs') :
    MemRefines mem code fs' := by
  obtain ⟨_, hs⟩ := FrameState.setG_spec h
  exact ⟨href.1, fun idx hidx => by rw [hs idx hidx]; exact href.2 idx hidx⟩

private theorem memRefines_writeSlot {mem : FlatMem} {code : ByteArray} {fs : FrameState}
    (href : MemRefines mem code fs) (hcode : code.size ≤ 0x100000)
    {idx : Nat} (hidx : idx < 8) (v : Bits 64) :
    MemRefines (writeMem64 mem (frameBaseNat + 8 * idx) v) code (fs.setS idx v) := by
  constructor
  · intro j hj
    have hdisj : (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 j).toNat < frameBaseNat + 8 * idx ∨
        frameBaseNat + 8 * idx + 8 ≤ (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 j).toNat := by
      left
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, codeBaseNat, frameBaseNat] at *
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [writeMem64_disjoint_byte mem _ v _ (by simp only [frameBaseNat]; omega) hdisj]
    exact href.1 j hj
  · intro j hj
    rw [FrameState.setS_getS fs hidx v j hj]
    by_cases heq : j = idx
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact readMem64_writeMem64_eq mem (frameBaseNat + 8 * j) v (by simp only [frameBaseNat]; omega)
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      rw [readMem64_writeMem64_ne mem (frameBaseNat + 8 * idx) (frameBaseNat + 8 * j) v
            (by simp only [frameBaseNat]; omega) (by simp only [frameBaseNat]; omega)
            (by omega)]
      exact href.2 j hj

/-- One symbolic step for our 10-family straight-line scalar instruction subset. -/
def execOne (i : _root_.X86.Instr) (fs : FrameState) : Option (FrameState × Option (Bits 64)) :=
  match i with
  | .move (.mov .b64 (.reg (.low dst) (.reg (.low src)))) =>
    (fs.setG dst (fs.getG src)).map (·, none)
  | .move (.mov .b32 (.reg (.low dst) (.imm imm))) =>
    (fs.setG dst (Bits.zext 64 imm)).map (·, none)
  | .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set) =>
    (fs.setG dst (op.apply (fs.getG dst) (fs.getG src))).map (·, none)
  | .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.imm imm))) .set) =>
    (fs.setG dst (op.apply (fs.getG dst) imm)).map (·, none)
  | .shift (.shift .shr .b64 (.inPlace (.reg (.low dst))) .cl .set) =>
    if fs.rcx == 63#64 then
      (fs.setG dst (fs.getG dst >>> 63)).map (·, none)
    else none
  | .stack (.push .b64 (.reg (.low src))) =>
    match slotOfAddr? (fs.rsp - 8#64) with
    | some idx =>
      some ({ (fs.setS idx (fs.getG src)) with rsp := fs.rsp - 8#64 }, none)
    | none => none
  | .stack (.pop .b64 (.reg (.low dst))) =>
    match slotOfAddr? fs.rsp with
    | some idx =>
      (({ fs with rsp := fs.rsp + 8#64 }).setG dst (fs.getS idx)).map (·, none)
    | none => none
  | .move (.mov .b64 (.reg (.low dst) (.mem { seg := .ss, origin := .regs (some .rbp) none, disp := disp, addressSize := .b64 }))) =>
    match slotOfAddr? (fs.rbp + disp) with
    | some idx => (fs.setG dst (fs.getS idx)).map (·, none)
    | none => none
  | .move (.mov .b64 (.mem { seg := .ss, origin := .regs (some .rbp) none, disp := disp, addressSize := .b64 } (.reg (.low src)))) =>
    match slotOfAddr? (fs.rbp + disp) with
    | some idx => some (fs.setS idx (fs.getG src), none)
    | none => none
  | .branch (.ret .b64 0#16) =>
    match slotOfAddr? fs.rsp with
    | some idx =>
      let ret := fs.getS idx
      if canonicalAt 48 ret then
        some ({ fs with rsp := fs.rsp + 8#64 }, some ret)
      else none
    | none => none
  | _ => none

private theorem with_rsp_eq_setG (fs : FrameState) (v : Bits 64) :
    fs.setG .rsp v = some { fs with rsp := v } := rfl

/-- Soundness of `execOne` against Rattle's exact `X86.Instr.dispatch` (`stepInstrFlat`). -/
theorem execOne_sound (cA : Choice → Bool) (aA : Nat → Nat)
    {i : _root_.X86.Instr} {code : ByteArray} (hcode : code.size ≤ 0x100000)
    {fs fs' : FrameState} {ret? : Option (Bits 64)} {rip nextRip : Bits 64} {fl : Flags} {mem : FlatMem}
    (href : MemRefines mem code fs)
    (hexec : execOne i fs = some (fs', ret?)) :
    ∃ fl' mem',
      stepInstrFlat cA aA i (makeBareRegs fs.getG rip fl) nextRip mem =
        some (makeBareRegs fs'.getG (ret?.getD nextRip) fl', mem') ∧
      MemRefines mem' code fs' := by
  unfold execOne at hexec
  cases i with
  | move m =>
    cases m with
    | mov sz ops =>
      cases sz with
      | b64 =>
        cases ops with
        | reg r rhs =>
          cases r with
          | low dst =>
            cases rhs with
            | reg sr =>
              cases sr with
              | low src =>
                simp only [Option.map_eq_some_iff] at hexec
                rcases hexec with ⟨fs1, hset, hp⟩
                injection hp with hfs hret; subst hfs; subst hret
                obtain ⟨hg, _⟩ := FrameState.setG_spec hset
                rw [hg]
                exact ⟨fl, mem, step_movRR64 cA aA dst src fs.getG rip nextRip fl mem,
                  memRefines_setG href hset⟩
            | mem addr =>
              cases addr with
              | mk seg orig disp asz =>
                cases seg <;> try contradiction
                cases orig with
                | regs b idx0 =>
                  cases b with
                  | some br =>
                    cases br <;> try contradiction
                    cases idx0 with
                    | none =>
                      cases asz <;> try contradiction
                      dsimp only at hexec
                      cases hslot : slotOfAddr? (fs.rbp + disp) with
                      | none => simp [hslot] at hexec
                      | some idx =>
                        simp only [hslot, Option.map_eq_some_iff] at hexec
                        rcases hexec with ⟨fs1, hset, hp⟩
                        injection hp with hfs hret; subst hfs; subst hret
                        obtain ⟨hg, _⟩ := FrameState.setG_spec hset
                        obtain ⟨hidx, haddr, hcan1, hcan2, halign⟩ := slotOfAddr?_spec hslot
                        have hstep := step_loadMem64_rbp cA aA dst disp fs.getG rip nextRip fl mem ⟨hcan1, hcan2⟩ halign
                        change stepInstrFlat cA aA _ _ _ _ = some (makeBareRegs (updGpr fs.getG dst (readMem64 mem (fs.rbp + disp).toNat)) nextRip fl, mem) at hstep
                        rw [haddr, href.2 idx hidx, ← hg] at hstep
                        exact ⟨fl, mem, hstep, memRefines_setG href hset⟩
                    | some _ => contradiction
                  | none => contradiction
                | rip => contradiction
            | imm _ => contradiction
        | mem addr rhs =>
          cases addr with
          | mk seg orig disp asz =>
            cases seg <;> try contradiction
            cases orig with
            | regs b idx0 =>
              cases b with
              | some br =>
                cases br <;> try contradiction
                cases idx0 with
                | none =>
                  cases asz <;> try contradiction
                  cases rhs with
                  | reg sr =>
                    cases sr with
                    | low src =>
                      dsimp only at hexec
                      cases hslot : slotOfAddr? (fs.rbp + disp) with
                      | none => simp [hslot] at hexec
                      | some idx =>
                        simp only [hslot] at hexec
                        injection hexec with hp; injection hp with hfs hret; subst hfs; subst hret
                        obtain ⟨hidx, haddr, hcan1, hcan2, halign⟩ := slotOfAddr?_spec hslot
                        have hstep := step_storeMem64_rbp cA aA disp src fs.getG rip nextRip fl mem ⟨hcan1, hcan2⟩ halign
                        change stepInstrFlat cA aA _ _ _ _ = some (makeBareRegs fs.getG nextRip fl, writeMem64 mem (fs.rbp + disp).toNat (fs.getG src)) at hstep
                        rw [haddr] at hstep
                        rw [FrameState.setS_getG]
                        exact ⟨fl, writeMem64 mem (frameBaseNat + 8 * idx) (fs.getG src), hstep,
                          memRefines_writeSlot href hcode hidx (fs.getG src)⟩
                  | imm _ => contradiction
                | some _ => contradiction
              | none => contradiction
            | rip => contradiction
      | b32 =>
        cases ops with
        | reg r rhs =>
          cases r with
          | low dst =>
            cases rhs with
            | imm imm =>
              simp only [Option.map_eq_some_iff] at hexec
              rcases hexec with ⟨fs1, hset, hp⟩
              injection hp with hfs hret; subst hfs; subst hret
              obtain ⟨hg, _⟩ := FrameState.setG_spec hset
              rw [hg]
              exact ⟨fl, mem, step_movImm32 cA aA dst imm fs.getG rip nextRip fl mem,
                memRefines_setG href hset⟩
            | _ => contradiction
        | mem _ _ => contradiction
      | _ => contradiction
    | _ => contradiction
  | arithmetic a =>
    cases a with
    | alu op sz ndd eff =>
      cases sz <;> try contradiction
      cases ndd with
      | inPlace ops =>
        cases ops with
        | reg r rhs =>
          cases r with
          | low dst =>
            cases rhs with
            | reg sr =>
              cases sr with
              | low src =>
                cases eff with
                | keep => contradiction
                | set =>
                  simp only [Option.map_eq_some_iff] at hexec
                  rcases hexec with ⟨fs1, hset, hp⟩
                  injection hp with hfs hret; subst hfs; subst hret
                  obtain ⟨hg, _⟩ := FrameState.setG_spec hset
                  obtain ⟨fl', hstep⟩ := step_aluRR64 cA aA op dst src fs.getG rip nextRip fl mem
                  rw [hg]
                  exact ⟨fl', mem, hstep, memRefines_setG href hset⟩
            | imm imm =>
              cases eff with
              | keep => contradiction
              | set =>
                simp only [Option.map_eq_some_iff] at hexec
                rcases hexec with ⟨fs1, hset, hp⟩
                injection hp with hfs hret; subst hfs; subst hret
                obtain ⟨hg, _⟩ := FrameState.setG_spec hset
                obtain ⟨fl', hstep⟩ := step_aluRI64 cA aA op dst imm fs.getG rip nextRip fl mem
                rw [hg]
                exact ⟨fl', mem, hstep, memRefines_setG href hset⟩
            | mem _ => cases eff <;> contradiction
        | mem _ _ _ => cases eff <;> contradiction
      | into _ _ => contradiction
    | _ => contradiction
  | shift s =>
    cases s with
    | shift sop sz ndd cnt eff =>
      cases sop <;> try contradiction
      cases sz <;> try contradiction
      cases ndd with
      | inPlace rm =>
        cases rm with
        | reg r =>
          cases r with
          | low dst =>
            cases cnt <;> try contradiction
            cases eff <;> try contradiction
            dsimp only at hexec
            split at hexec
            · rename_i hcl
              simp only [Option.map_eq_some_iff] at hexec
              rcases hexec with ⟨fs1, hset, hp⟩
              injection hp with hfs hret; subst hfs; subst hret
              obtain ⟨hg, _⟩ := FrameState.setG_spec hset
              obtain ⟨fl', hstep⟩ := step_shrCl63 cA aA dst fs.getG (beq_iff_eq.mp hcl) rip nextRip fl mem
              rw [hg]
              exact ⟨fl', mem, hstep, memRefines_setG href hset⟩
            · contradiction
        | mem _ => contradiction
      | into _ _ => contradiction
    | _ => contradiction
  | stack st =>
    cases st with
    | push sz src =>
      cases sz <;> try contradiction
      cases src with
      | reg r =>
        cases r with
        | low src =>
          dsimp only at hexec
          cases hslot : slotOfAddr? (fs.rsp - 8#64) with
          | none => simp [hslot] at hexec
          | some idx =>
            simp only [hslot] at hexec
            injection hexec with hp; injection hp with hfs hret; subst hfs; subst hret
            obtain ⟨hidx, haddr, hcan1, hcan2, halign⟩ := slotOfAddr?_spec hslot
            have hstep := step_push64 cA aA src fs.getG rip nextRip fl mem ⟨hcan1, hcan2⟩ halign
            change stepInstrFlat cA aA _ _ _ _ = some (makeBareRegs (updGpr fs.getG .rsp (fs.rsp - 8#64)) nextRip fl, writeMem64 mem (fs.rsp - 8#64).toNat (fs.getG src)) at hstep
            rw [haddr] at hstep
            have hwr := memRefines_writeSlot href hcode hidx (fs.getG src)
            have hsetRsp := with_rsp_eq_setG (fs.setS idx (fs.getG src)) (fs.rsp - 8#64)
            obtain ⟨hg, _⟩ := FrameState.setG_spec hsetRsp
            rw [FrameState.setS_getG] at hg
            rw [hg]
            exact ⟨fl, writeMem64 mem (frameBaseNat + 8 * idx) (fs.getG src), hstep,
              memRefines_setG hwr hsetRsp⟩
      | _ => contradiction
    | pop sz dst =>
      cases sz <;> try contradiction
      cases dst with
      | reg r =>
        cases r with
        | low dst =>
          dsimp only at hexec
          cases hslot : slotOfAddr? fs.rsp with
          | none => simp [hslot] at hexec
          | some idx =>
            simp only [hslot, Option.map_eq_some_iff] at hexec
            rcases hexec with ⟨fs1, hset, hp⟩
            injection hp with hfs hret; subst hfs; subst hret
            obtain ⟨hidx, haddr, hcan1, hcan2, halign⟩ := slotOfAddr?_spec hslot
            have hsetRsp := with_rsp_eq_setG fs (fs.rsp + 8#64)
            obtain ⟨hg1, _⟩ := FrameState.setG_spec hsetRsp
            obtain ⟨hg2, _⟩ := FrameState.setG_spec hset
            have hstep := step_pop64 cA aA dst fs.getG rip nextRip fl mem ⟨hcan1, hcan2⟩ halign
            change stepInstrFlat cA aA _ _ _ _ = some (makeBareRegs (updGpr (updGpr fs.getG .rsp (fs.rsp + 8#64)) dst (readMem64 mem fs.rsp.toNat)) nextRip fl, mem) at hstep
            rw [haddr, href.2 idx hidx, ← hg1, ← hg2] at hstep
            exact ⟨fl, mem, hstep, memRefines_setG (memRefines_setG href hsetRsp) hset⟩
      | mem _ => contradiction
    | _ => contradiction
  | branch b =>
    cases b with
    | ret sz imm =>
      cases sz <;> try contradiction
      by_cases himm : imm = 0#16
      · subst himm
        dsimp only at hexec
        cases hslot : slotOfAddr? fs.rsp with
        | none => simp [hslot] at hexec
        | some idx =>
          simp only [hslot] at hexec
          by_cases hcanRet : canonicalAt 48 (fs.getS idx) = true
          · simp only [hcanRet, ↓reduceIte] at hexec
            injection hexec with hp; injection hp with hfs hret; subst hfs; subst hret
            obtain ⟨hidx, haddr, hcan1, hcan2, halign⟩ := slotOfAddr?_spec hslot
            have hsetRsp := with_rsp_eq_setG fs (fs.rsp + 8#64)
            obtain ⟨hg, _⟩ := FrameState.setG_spec hsetRsp
            have hstep := step_ret64 cA aA fs.getG rip nextRip fl mem ⟨hcan1, hcan2⟩ halign
              (by change canonicalAt 48 (readMem64 mem fs.rsp.toNat) = true; rw [haddr, href.2 idx hidx]; exact hcanRet)
            change stepInstrFlat cA aA _ _ _ _ = some (makeBareRegs (updGpr fs.getG .rsp (fs.rsp + 8#64)) (readMem64 mem fs.rsp.toNat) fl, mem) at hstep
            rw [haddr, href.2 idx hidx, ← hg] at hstep
            exact ⟨fl, mem, hstep, memRefines_setG href hsetRsp⟩
          · simp only [hcanRet] at hexec; contradiction
      · simp [himm] at hexec
    | _ => contradiction
  | _ => contradiction

/-! ## 6. Multi-Step Trace Execution & End-to-End Proof for Compiled `ctEq4` -/

/-- Decidable check that a single `(offset, len, instr)` entry sits validly in `code` and
    was encoded by Rattle's `X86.encode targetDialect`. -/
def traceEntryValid (code : ByteArray) (e : Nat × Nat × _root_.X86.Instr) : Bool :=
  let (off, len, ins) := e
  match _root_.X86.encode targetDialect ins with
  | some bs =>
    bs.length == len && len < 32 && off + len <= code.size &&
    (List.range len).all fun k =>
      (if h : off + k < code.size then BitVec.ofNat 8 code[off + k].toNat else 0#8) == bs.getD k 0#8
  | none => false

/-- Check that every consecutive entry in a straight-line trace starts at `curOff`, advances by `len`,
    and is valid in `code`. -/
def traceLayoutValid (code : ByteArray) : Nat → List (Nat × Nat × _root_.X86.Instr) → Bool
  | _, [] => true
  | curOff, e :: rest =>
    e.1 == curOff && traceEntryValid code e && traceLayoutValid code (curOff + e.2.1) rest

/-- Run a straight-line trace through `execOne` (expecting `none` for intermediate steps and
    `some retAddr` on the final `ret` step). -/
def execTrace : List (Nat × Nat × _root_.X86.Instr) → FrameState → Option (FrameState × Bits 64)
  | [], _ => none
  | [(_, _, ins)], fs =>
    match execOne ins fs with
    | some (fs', some retRip) => some (fs', retRip)
    | _ => none
  | (_, _, ins) :: rest, fs =>
    match execOne ins fs with
    | some (fs', none) => execTrace rest fs'
    | _ => none

private theorem traceEntryValid_bytes {code : ByteArray} {off len : Nat} {ins : _root_.X86.Instr}
    (hv : traceEntryValid code (off, len, ins) = true) :
    ∃ bs, _root_.X86.encode targetDialect ins = some bs ∧ bs.length = len ∧ len < 32 ∧
      off + len ≤ code.size ∧
      ∀ k (hk : k < bs.length) (hbk : off + k < code.size), BitVec.ofNat 8 code[off + k].toNat = bs[k] := by
  unfold traceEntryValid at hv
  cases henc : _root_.X86.encode targetDialect ins with
  | none => simp [henc] at hv
  | some bs =>
    simp only [henc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hv
    obtain ⟨⟨⟨hlen, hlt32⟩, hbound⟩, hbytes⟩ := hv
    refine ⟨bs, rfl, hlen, hlt32, hbound, ?_⟩
    intro k hk hbk
    have hk' : k < len := hlen ▸ hk
    have hb := hbytes k hk'
    simp only [hbk, ↓reduceDIte] at hb
    have hbsd : bs.getD k 0#8 = bs[k] := by
      simp [List.getD, List.getElem?_eq_getElem hk]
    rw [hbsd] at hb
    exact hb

theorem execTrace_sound (cA : Choice → Bool) (aA : Nat → Nat)
    {code : ByteArray} (hcode : code.size ≤ 0x100000)
    (trace : List (Nat × Nat × _root_.X86.Instr)) (curOff : Nat)
    (hlay : traceLayoutValid code curOff trace = true)
    {fs fsF : FrameState} {retRip : Bits 64} {fl : Flags} {mem : FlatMem}
    (href : MemRefines mem code fs)
    (hexec : execTrace trace fs = some (fsF, retRip)) :
    ∃ flF memF,
      stepN trace.length cA aA (makeBareRegs fs.getG (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff) fl) mem =
        some (makeBareRegs fsF.getG retRip flF, memF) ∧
      MemRefines memF code fsF := by
  induction trace generalizing curOff fs fl mem with
  | nil => simp [execTrace] at hexec
  | cons e rest ih =>
    rcases e with ⟨off, len, ins⟩
    simp only [traceLayoutValid, Bool.and_eq_true, beq_iff_eq] at hlay
    obtain ⟨⟨hoff, hvalid⟩, hrestLay⟩ := hlay
    subst off
    obtain ⟨bs, henc, hlen, hlt32, hbound, hbytes⟩ := traceEntryValid_bytes hvalid
    have hmemBytes : ∀ k (hk : k < bs.length),
        mem ((BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 k) = bs[k] := by
      intro k hk
      have hbk : curOff + k < code.size := by omega
      have haddr : (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 k =
          BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 (curOff + k) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr, href.1 (curOff + k) hbk, hbytes k hk hbk]
    have hstepMem := stepMem_of_encode cA aA
      (r := makeBareRegs fs.getG (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff) fl)
      henc (hlen ▸ hlt32) hmemBytes
    have hnextRip :
        (BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 (curOff + len) := by
      rw [hlen, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    cases rest with
    | nil =>
      simp only [execTrace] at hexec
      cases h1 : execOne ins fs with
      | none => simp [h1] at hexec
      | some p =>
        rcases p with ⟨fs1, ret?⟩
        cases ret? with
        | none => simp [h1] at hexec
        | some rr =>
          simp only [h1] at hexec
          injection hexec with hp; injection hp with hfs1 hrr; subst hfs1; subst hrr
          obtain ⟨fl1, mem1, hstep1, href1⟩ :=
            execOne_sound cA aA hcode href h1
              (rip := BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff)
              (nextRip := BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 (curOff + len))
              (fl := fl)
          refine ⟨fl1, mem1, ?_, href1⟩
          simp only [List.length_singleton, stepN, hstepMem, bare_rip, hnextRip, hstep1, Option.getD_some]
    | cons e2 rest2 =>
      simp only [execTrace] at hexec
      cases h1 : execOne ins fs with
      | none => simp [h1] at hexec
      | some p =>
        rcases p with ⟨fs1, ret?⟩
        cases ret? with
        | some _ => simp [h1] at hexec
        | none =>
          simp only [h1] at hexec
          obtain ⟨fl1, mem1, hstep1, href1⟩ :=
            execOne_sound cA aA hcode href h1
              (rip := BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 curOff)
              (nextRip := BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 (curOff + len))
              (fl := fl)
          obtain ⟨flF, memF, hrest, hrefF⟩ := ih (curOff + len) hrestLay href1 hexec
          refine ⟨flF, memF, ?_, hrefF⟩
          simp only [List.length_cons, stepN, hstepMem, bare_rip, hnextRip, hstep1, Option.getD_none]
          exact hrest

/-! ## 7. Concrete Compiled `ctEq4` Artifact & End-to-End Theorem -/

/-- Exact `LowIR.Func` emitted by `ImpureBridge.compileEnvDeclToLowIR` for
    `LeanSilicon.Test.Fixtures.ctEq4` (asserted identical in `LeanSilicon.Test.Main`). -/
def ctEq4LowIR : LowIR.Func := {
  name := "LeanSilicon.Test.Fixtures.ctEq4"
  symbol := "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4"
  exported := true
  params := #[0, 1, 2, 3, 4, 5, 6, 7]
  stackSlots := #[]
  blocks := #[{
    id := 0
    params := #[]
    instrs := #[
      .bin 8 .xor 0 4,
      .bin 9 .xor 1 5,
      .bin 10 .or 8 9,
      .bin 11 .xor 2 6,
      .bin 12 .or 10 11,
      .bin 13 .xor 3 7,
      .bin 14 .or 12 13,
      .ctBarrier 15 14,
      .const 16 0,
      .bin 17 .sub 16 15,
      .bin 18 .or 15 17,
      .const 19 63,
      .bin 20 .lshr 18 19,
      .const 21 1,
      .bin 22 .xor 20 21
    ]
    term := .ret (some 22)
  }]
  secret := true
  secretParams := #[0, 1, 2, 3, 4, 5, 6, 7]
  noAlloc := true
}

private abbrev mMovRR (d s : Gpr) : _root_.X86.Instr :=
  .move (.mov .b64 (.reg (.low d) (.reg (.low s))))
private abbrev mMovI32 (d : Gpr) (imm : Bits 32) : _root_.X86.Instr :=
  .move (.mov .b32 (.reg (.low d) (.imm imm)))
private abbrev mAluRR (op : AluOp) (d s : Gpr) : _root_.X86.Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low d) (.reg (.low s)))) .set)
private abbrev mAluRI (op : AluOp) (d : Gpr) (imm : Bits 64) : _root_.X86.Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low d) (.imm imm))) .set)
private abbrev mShrCl (d : Gpr) : _root_.X86.Instr :=
  .shift (.shift .shr .b64 (.inPlace (.reg (.low d))) .cl .set)
private abbrev mPush (s : Gpr) : _root_.X86.Instr :=
  .stack (.push .b64 (.reg (.low s)))
private abbrev mPop (d : Gpr) : _root_.X86.Instr :=
  .stack (.pop .b64 (.reg (.low d)))
private abbrev mLoadRbp (d : Gpr) (disp : Bits 64) : _root_.X86.Instr :=
  .move (.mov .b64 (.reg (.low d) (.mem { seg := .ss, origin := .regs (some .rbp) none, disp := disp, addressSize := .b64 })))
private abbrev mStoreRbp (disp : Bits 64) (s : Gpr) : _root_.X86.Instr :=
  .move (.mov .b64 (.mem { seg := .ss, origin := .regs (some .rbp) none, disp := disp, addressSize := .b64 } (.reg (.low s))))
private abbrev mRet : _root_.X86.Instr :=
  .branch (.ret .b64 0#16)

/-- Segment 1a (10 instructions, offsets 0..23): prologue + argument setup. -/
private def ctPart1a : List (Nat × Nat × _root_.X86.Instr) := [
  (0, 1, mPush .rbp),
  (1, 3, mMovRR .rbp .rsp),
  (4, 1, mPush .rbx),
  (5, 2, mPush .r12),
  (7, 2, mPush .r13),
  (9, 4, mAluRI .sub .rsp 8#64),
  (13, 3, mMovRR .r10 .rdx),
  (16, 3, mMovRR .rbx .rcx),
  (19, 4, mLoadRbp .r11 0x0000000000000010#64),
  (23, 4, mLoadRbp .r12 0x0000000000000018#64)
]

/-- Segment 1b (11 instructions, offsets 27..57): limb 0/1 diff & combine. -/
private def ctPart1b : List (Nat × Nat × _root_.X86.Instr) := [
  (27, 3, mMovRR .rax .rdi),
  (30, 3, mMovRR .rcx .r8),
  (33, 3, mAluRR .xor .rax .rcx),
  (36, 3, mMovRR .r13 .rax),
  (39, 3, mMovRR .rax .rsi),
  (42, 3, mMovRR .rcx .r9),
  (45, 3, mAluRR .xor .rax .rcx),
  (48, 3, mMovRR .rdi .rax),
  (51, 3, mMovRR .rax .r13),
  (54, 3, mMovRR .rcx .rdi),
  (57, 3, mAluRR .or .rax .rcx)
]

/-- Segment 2 (23 instructions, offsets 60..126): limb 2/3 diff, combine into `d`, compute `0 - d`. -/
private def ctPart2 : List (Nat × Nat × _root_.X86.Instr) := [
  (60, 3, mMovRR .rsi .rax),
  (63, 3, mMovRR .rax .r10),
  (66, 3, mMovRR .rcx .r11),
  (69, 3, mAluRR .xor .rax .rcx),
  (72, 3, mMovRR .rdi .rax),
  (75, 3, mMovRR .rax .rsi),
  (78, 3, mMovRR .rcx .rdi),
  (81, 3, mAluRR .or .rax .rcx),
  (84, 3, mMovRR .r10 .rax),
  (87, 3, mMovRR .rax .rbx),
  (90, 3, mMovRR .rcx .r12),
  (93, 3, mAluRR .xor .rax .rcx),
  (96, 3, mMovRR .r11 .rax),
  (99, 3, mMovRR .rax .r10),
  (102, 3, mMovRR .rcx .r11),
  (105, 3, mAluRR .or .rax .rcx),
  (108, 3, mMovRR .rdi .rax),
  (111, 3, mMovRR .r10 .rdi),
  (114, 3, mAluRR .xor .r11 .r11),
  (117, 3, mMovRR .rax .r11),
  (120, 3, mMovRR .rcx .r10),
  (123, 3, mAluRR .sub .rax .rcx),
  (126, 3, mMovRR .rdi .rax)
]

/-- Segment 3 (17 instructions, offsets 129..183): `((d ||| (0 - d)) >>> 63) ^^^ 1` + stack slot wipe. -/
private def ctPart3 : List (Nat × Nat × _root_.X86.Instr) := [
  (129, 3, mMovRR .rax .r10),
  (132, 3, mMovRR .rcx .rdi),
  (135, 3, mAluRR .or .rax .rcx),
  (138, 3, mMovRR .r11 .rax),
  (141, 6, mMovI32 .r10 63#32),
  (147, 3, mMovRR .rax .r11),
  (150, 3, mMovRR .rcx .r10),
  (153, 3, mShrCl .rax),
  (156, 3, mMovRR .rdi .rax),
  (159, 6, mMovI32 .r10 1#32),
  (165, 3, mMovRR .rax .rdi),
  (168, 3, mMovRR .rcx .r10),
  (171, 3, mAluRR .xor .rax .rcx),
  (174, 3, mMovRR .r11 .rax),
  (177, 3, mMovRR .rax .r11),
  (180, 3, mAluRR .xor .rcx .rcx),
  (183, 4, mStoreRbp 0xffffffffffffffe0#64 .rcx)
]

/-- Segment 4 (14 instructions, offsets 187..221): caller-saved register zeroing + epilogue + `ret`. -/
private def ctPart4 : List (Nat × Nat × _root_.X86.Instr) := [
  (187, 3, mAluRR .xor .rcx .rcx),
  (190, 3, mAluRR .xor .rdx .rdx),
  (193, 3, mAluRR .xor .rdi .rdi),
  (196, 3, mAluRR .xor .rsi .rsi),
  (199, 3, mAluRR .xor .r8 .r8),
  (202, 3, mAluRR .xor .r9 .r9),
  (205, 3, mAluRR .xor .r10 .r10),
  (208, 3, mAluRR .xor .r11 .r11),
  (211, 4, mAluRI .add .rsp 8#64),
  (215, 2, mPop .r13),
  (217, 2, mPop .r12),
  (219, 1, mPop .rbx),
  (220, 1, mPop .rbp),
  (221, 1, mRet)
]

/-- Exact 75-instruction x86-64 trace emitted by `compileFunc ctEq4LowIR` (222 bytes). -/
def ctEq4Trace : List (Nat × Nat × _root_.X86.Instr) :=
  ctPart1a ++ (ctPart1b ++ (ctPart2 ++ (ctPart3 ++ ctPart4)))

theorem ctEq4_lowir_clean : LowIR.checkFunc ctEq4LowIR = #[] := by decide +kernel

private def ctEq4CompilerCheck : Bool :=
  match compileFunc ctEq4LowIR with
  | .ok ef =>
    ef.code.size == 222 && traceLayoutValid ef.code 0 ctEq4Trace
  | .error _ => false

/-- Kernel-checked proof that `compileFunc ctEq4LowIR` succeeds, emits 222 bytes, and every
    single one of its 75 instructions matches `ctEq4Trace` and encodes via `X86.encode`. -/
theorem ctEq4_compiler_layout_ok : ctEq4CompilerCheck = true := by decide +kernel

private theorem writeBytesAt_hit (mem : FlatMem) (base : BitVec 64) (bs : ByteArray)
    (hsize : bs.size < 2 ^ 64) (j : Nat) (hj : j < bs.size) :
    writeBytesAt mem base bs (base + BitVec.ofNat 64 j) = BitVec.ofNat 8 bs[j].toNat := by
  have hsub : (base + BitVec.ofNat 64 j - base).toNat = j := by
    have heq : base + BitVec.ofNat 64 j - base = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hb := base.isLt
      have hjm : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [hjm]
      omega
    rw [heq]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [writeBytesAt, hsub, hj, ↓reduceDIte]

private def execStraight (ts : List (Nat × Nat × _root_.X86.Instr)) (fs : FrameState) : Option FrameState :=
  match ts with
  | [] => some fs
  | (_, _, i) :: rest =>
    match execOne i fs with
    | some (fs1, none) => execStraight rest fs1
    | _ => none

private theorem execTrace_append_straight (ts1 ts2 : List (Nat × Nat × _root_.X86.Instr))
    {fs fs1 fsF : FrameState} {retAddr : Bits 64}
    (h1 : execStraight ts1 fs = some fs1)
    (h2 : execTrace ts2 fs1 = some (fsF, retAddr)) :
    execTrace (ts1 ++ ts2) fs = some (fsF, retAddr) := by
  induction ts1 generalizing fs with
  | nil =>
    simp only [execStraight, Option.some.injEq] at h1
    subst h1; exact h2
  | cons hd tl ih =>
    rcases hd with ⟨off, len, i⟩
    simp only [execStraight] at h1
    cases ho : execOne i fs with
    | none => simp [ho] at h1
    | some p =>
      rcases p with ⟨fs', ret?⟩
      cases ret? with
      | some _ => simp [ho] at h1
      | none =>
        simp only [ho] at h1
        have hih := ih h1
        cases hne : tl ++ ts2 with
        | nil => rw [hne] at hih; simp [execTrace] at hih
        | cons x xs =>
          simp only [List.cons_append, hne, execTrace, ho]
          rwa [← hne]

private theorem ct_rsp_sub1 : (0x7FFEFFE8#64 : Bits 64) - 8#64 = 0x7FFEFFE0#64 := rfl
private theorem ct_rsp_sub2 : (0x7FFEFFE0#64 : Bits 64) - 8#64 = 0x7FFEFFD8#64 := rfl
private theorem ct_rsp_sub3 : (0x7FFEFFD8#64 : Bits 64) - 8#64 = 0x7FFEFFD0#64 := rfl
private theorem ct_rsp_sub4 : (0x7FFEFFD0#64 : Bits 64) - 8#64 = 0x7FFEFFC8#64 := rfl
private theorem ct_rsp_sub5 : (0x7FFEFFC8#64 : Bits 64) - 8#64 = 0x7FFEFFC0#64 := rfl
private theorem ct_rsp_add1 : (0x7FFEFFC0#64 : Bits 64) + 8#64 = 0x7FFEFFC8#64 := rfl
private theorem ct_rsp_add2 : (0x7FFEFFC8#64 : Bits 64) + 8#64 = 0x7FFEFFD0#64 := rfl
private theorem ct_rsp_add3 : (0x7FFEFFD0#64 : Bits 64) + 8#64 = 0x7FFEFFD8#64 := rfl
private theorem ct_rsp_add4 : (0x7FFEFFD8#64 : Bits 64) + 8#64 = 0x7FFEFFE0#64 := rfl
private theorem ct_rsp_add5 : (0x7FFEFFE0#64 : Bits 64) + 8#64 = 0x7FFEFFE8#64 := rfl
private theorem ct_add_arg6 : (0x7FFEFFE0#64 : Bits 64) + 0x0000000000000010#64 = 0x7FFEFFF0#64 := rfl
private theorem ct_add_arg7 : (0x7FFEFFE0#64 : Bits 64) + 0x0000000000000018#64 = 0x7FFEFFF8#64 := rfl
private theorem ct_add_wipe : (0x7FFEFFE0#64 : Bits 64) + 0xffffffffffffffe0#64 = 0x7FFEFFC0#64 := rfl
private theorem ct_slot_0 : slotOfAddr? 0x7FFEFFC0#64 = some 0 := rfl
private theorem ct_slot_1 : slotOfAddr? 0x7FFEFFC8#64 = some 1 := rfl
private theorem ct_slot_2 : slotOfAddr? 0x7FFEFFD0#64 = some 2 := rfl
private theorem ct_slot_3 : slotOfAddr? 0x7FFEFFD8#64 = some 3 := rfl
private theorem ct_slot_4 : slotOfAddr? 0x7FFEFFE0#64 = some 4 := rfl
private theorem ct_slot_5 : slotOfAddr? 0x7FFEFFE8#64 = some 5 := rfl
private theorem ct_slot_6 : slotOfAddr? 0x7FFEFFF0#64 = some 6 := rfl
private theorem ct_slot_7 : slotOfAddr? 0x7FFEFFF8#64 = some 7 := rfl
private theorem ct_zext_63 : Bits.zext 64 (63#32 : Bits 32) = 63#64 := rfl
private theorem ct_zext_1  : Bits.zext 64 (1#32 : Bits 32) = 1#64 := rfl
private theorem ct_eq_63   : ((63#64 : Bits 64) == 63#64) = true := rfl
private theorem ct_can_ret : canonicalAt 48 (0x900000#64 : Bits 64) = true := rfl

private theorem execStraight_movRR {off len : Nat} {dst src : Gpr}
    {rest : List (Nat × Nat × _root_.X86.Instr)} {fs fs1 : FrameState}
    (hset : fs.setG dst (fs.getG src) = some fs1) :
    execStraight ((off, len, mMovRR dst src) :: rest) fs = execStraight rest fs1 := by
  simp only [execStraight, execOne, hset, Option.map]

private theorem execStraight_push {off len : Nat} {src : Gpr}
    {rest : List (Nat × Nat × _root_.X86.Instr)} {fs : FrameState}
    {rspVal addr : Bits 64} {idx : Nat}
    (hrsp : fs.rsp = rspVal) (hsub : rspVal - 8#64 = addr) (hslot : slotOfAddr? addr = some idx) :
    execStraight ((off, len, mPush src) :: rest) fs =
      execStraight rest { (fs.setS idx (fs.getG src)) with rsp := addr } := by
  simp only [execStraight, execOne, hrsp, hsub, hslot]

private theorem execStraight_subRsp {off len : Nat}
    {rest : List (Nat × Nat × _root_.X86.Instr)} {fs : FrameState}
    {rspVal addr : Bits 64}
    (hrsp : fs.rsp = rspVal) (hsub : rspVal - 8#64 = addr) :
    execStraight ((off, len, mAluRI .sub .rsp 8#64) :: rest) fs =
      execStraight rest { fs with rsp := addr } := by
  simp only [execStraight, execOne, FrameState.getG, FrameState.setG, AluOp.apply,
    Option.map, hrsp, hsub]

private theorem ctPart1a_exec (a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 : Bits 64)
    (s0 s1 s2 s3 s4 : Bits 64) :
    execStraight ctPart1a {
      rax := 0#64, rcx := a3, rdx := a2, rbx := rbx0,
      rsp := 0x7FFEFFE8#64, rbp := rbp0, rsi := a1, rdi := a0,
      r8  := b0, r9  := b1, r10 := 0#64, r11 := 0#64,
      r12 := r120, r13 := r130, r14 := r140, r15 := r150,
      s0 := s0, s1 := s1, s2 := s2, s3 := s3, s4 := s4,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } = some {
      rax := 0#64, rcx := a3, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := a1, rdi := a0,
      r8 := b0, r9 := b1, r10 := a2, r11 := b2,
      r12 := b3, r13 := r130, r14 := r140, r15 := r150,
      s0 := s0, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } := by
  unfold ctPart1a
  rw [execStraight_push (rspVal := 0x7FFEFFE8#64) rfl ct_rsp_sub1 ct_slot_4]
  dsimp only [FrameState.getG, FrameState.setS]
  rw [execStraight_movRR rfl]
  dsimp only [FrameState.getG]
  rw [execStraight_push (rspVal := 0x7FFEFFE0#64) rfl ct_rsp_sub2 ct_slot_3]
  dsimp only [FrameState.getG, FrameState.setS]
  rw [execStraight_push (rspVal := 0x7FFEFFD8#64) rfl ct_rsp_sub3 ct_slot_2]
  dsimp only [FrameState.getG, FrameState.setS]
  rw [execStraight_push (rspVal := 0x7FFEFFD0#64) rfl ct_rsp_sub4 ct_slot_1]
  dsimp only [FrameState.getG, FrameState.setS]
  rw [execStraight_subRsp (rspVal := 0x7FFEFFC8#64) rfl ct_rsp_sub5]
  simp only [execStraight, execOne, FrameState.getG, FrameState.setG, FrameState.getS,
    Option.map, ct_add_arg6, ct_add_arg7, ct_slot_6, ct_slot_7]

private theorem ctPart1b_exec (a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 : Bits 64)
    (s0 : Bits 64) :
    execStraight ctPart1b {
      rax := 0#64, rcx := a3, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := a1, rdi := a0,
      r8 := b0, r9 := b1, r10 := a2, r11 := b2,
      r12 := b3, r13 := r130, r14 := r140, r15 := r150,
      s0 := s0, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } = some {
      rax := (a0 ^^^ b0) ||| (a1 ^^^ b1), rcx := a1 ^^^ b1, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := a1, rdi := a1 ^^^ b1,
      r8 := b0, r9 := b1, r10 := a2, r11 := b2,
      r12 := b3, r13 := a0 ^^^ b0, r14 := r140, r15 := r150,
      s0 := s0, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } := by
  simp only [ctPart1b, execStraight, execOne,
    FrameState.getG, FrameState.setG,
    AluOp.apply, Option.map]

private theorem ctPart2_exec (a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 : Bits 64)
    (s0 : Bits 64) :
    let d01 : Bits 64 := (a0 ^^^ b0) ||| (a1 ^^^ b1)
    let d : Bits 64 := (d01 ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3)
    execStraight ctPart2 {
      rax := d01, rcx := a1 ^^^ b1, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := a1, rdi := a1 ^^^ b1,
      r8 := b0, r9 := b1, r10 := a2, r11 := b2,
      r12 := b3, r13 := a0 ^^^ b0, r14 := r140, r15 := r150,
      s0 := s0, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } = some {
      rax := 0#64 - d, rcx := d, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := d01, rdi := 0#64 - d,
      r8 := b0, r9 := b1, r10 := d, r11 := 0#64,
      r12 := b3, r13 := a0 ^^^ b0, r14 := r140, r15 := r150,
      s0 := s0, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } := by
  intro d01 d
  simp only [ctPart2, execStraight, execOne,
    FrameState.getG, FrameState.setG,
    AluOp.apply, Option.map, d01, d, BitVec.xor_self]

private theorem ctPart3_exec (d01 d a0 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 : Bits 64)
    (s0 : Bits 64) :
    let res : Bits 64 := ((d ||| (0#64 - d)) >>> 63) ^^^ 1#64
    execStraight ctPart3 {
      rax := 0#64 - d, rcx := d, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := d01, rdi := 0#64 - d,
      r8 := b0, r9 := b1, r10 := d, r11 := 0#64,
      r12 := b3, r13 := a0 ^^^ b0, r14 := r140, r15 := r150,
      s0 := s0, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } = some {
      rax := res, rcx := 0#64, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := d01, rdi := (d ||| (0#64 - d)) >>> 63,
      r8 := b0, r9 := b1, r10 := 1#64, r11 := res,
      r12 := b3, r13 := a0 ^^^ b0, r14 := r140, r15 := r150,
      s0 := 0#64, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } := by
  intro res
  simp only [ctPart3, execStraight, execOne,
    FrameState.getG, FrameState.setG, FrameState.setS,
    AluOp.apply, Option.map, res,
    ct_zext_63, ct_zext_1, ct_eq_63, ct_add_wipe, ct_slot_0, BitVec.xor_self, ↓reduceIte]

private theorem ctPart4_exec (res d01 d a0 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 : Bits 64) :
    execTrace ctPart4 {
      rax := res, rcx := 0#64, rdx := a2, rbx := a3,
      rsp := 0x7FFEFFC0#64, rbp := 0x7FFEFFE0#64, rsi := d01, rdi := (d ||| (0#64 - d)) >>> 63,
      r8 := b0, r9 := b1, r10 := 1#64, r11 := res,
      r12 := b3, r13 := a0 ^^^ b0, r14 := r140, r15 := r150,
      s0 := 0#64, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    } = some ({
      rax := res, rcx := 0#64, rdx := 0#64, rbx := rbx0,
      rsp := 0x7FFEFFE8#64 + 8#64, rbp := rbp0, rsi := 0#64, rdi := 0#64,
      r8 := 0#64, r9 := 0#64, r10 := 0#64, r11 := 0#64,
      r12 := r120, r13 := r130, r14 := r140, r15 := r150,
      s0 := 0#64, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := 0x900000#64, s6 := b2, s7 := b3
    }, 0x900000#64) := by
  simp only [ctPart4, execTrace, execOne,
    FrameState.getG, FrameState.setG, FrameState.getS,
    AluOp.apply, Option.map,
    ct_rsp_add1, ct_rsp_add2, ct_rsp_add3, ct_rsp_add4, ct_rsp_add5,
    ct_slot_1, ct_slot_2, ct_slot_3, ct_slot_4, ct_slot_5,
    ct_can_ret, BitVec.xor_self, ↓reduceIte]

/-- Symbolic evaluation of all 75 instructions of `ctEq4Trace` for arbitrary 64-bit limbs and
    arbitrary callee-saved registers, decomposed into 4 short segments for fast kernel checking. -/
theorem ctEq4Trace_exec (a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 : Bits 64)
    (s0 s1 s2 s3 s4 : Bits 64) :
    let rsp0 : Bits 64 := 0x7FFEFFE8#64
    let retAddr : Bits 64 := 0x900000#64
    let fs0 : FrameState := {
      rax := 0#64, rcx := a3, rdx := a2, rbx := rbx0,
      rsp := rsp0, rbp := rbp0, rsi := a1, rdi := a0,
      r8  := b0,   r9  := b1, r10 := 0#64, r11 := 0#64,
      r12 := r120, r13 := r130, r14 := r140, r15 := r150,
      s0 := s0, s1 := s1, s2 := s2, s3 := s3, s4 := s4,
      s5 := retAddr, s6 := b2, s7 := b3
    }
    ∃ fsF, execTrace ctEq4Trace fs0 = some (fsF, retAddr) ∧
      fsF.rax = ctEq4Spec a0 a1 a2 a3 b0 b1 b2 b3 ∧
      fsF.rsp = rsp0 + 8#64 ∧
      fsF.rbp = rbp0 ∧ fsF.rbx = rbx0 ∧ fsF.r12 = r120 ∧
      fsF.r13 = r130 ∧ fsF.r14 = r140 ∧ fsF.r15 = r150 ∧
      (∀ r ∈ secretClobberRegs, fsF.getG r = 0#64) ∧
      fsF.s0 = 0#64 := by
  intro rsp0 retAddr fs0
  let d01 : Bits 64 := (a0 ^^^ b0) ||| (a1 ^^^ b1)
  let d : Bits 64 := (d01 ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3)
  let res : Bits 64 := ((d ||| (0#64 - d)) >>> 63) ^^^ 1#64
  have h1a := ctPart1a_exec a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 s0 s1 s2 s3 s4
  have h1b := ctPart1b_exec a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 s0
  have h2 := ctPart2_exec a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 s0
  have h3 := ctPart3_exec d01 d a0 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 s0
  have h4 := ctPart4_exec res d01 d a0 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150
  have hall : execTrace ctEq4Trace fs0 = some ({
      rax := res, rcx := 0#64, rdx := 0#64, rbx := rbx0,
      rsp := rsp0 + 8#64, rbp := rbp0, rsi := 0#64, rdi := 0#64,
      r8 := 0#64, r9 := 0#64, r10 := 0#64, r11 := 0#64,
      r12 := r120, r13 := r130, r14 := r140, r15 := r150,
      s0 := 0#64, s1 := r130, s2 := r120, s3 := rbx0, s4 := rbp0,
      s5 := retAddr, s6 := b2, s7 := b3
    }, retAddr) := by
    unfold ctEq4Trace
    exact execTrace_append_straight ctPart1a _ h1a
      (execTrace_append_straight ctPart1b _ h1b
        (execTrace_append_straight ctPart2 _ h2
          (execTrace_append_straight ctPart3 _ h3 h4)))
  refine ⟨_, hall, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · exact ctEq4_algebra a0 a1 a2 a3 b0 b1 b2 b3
  · intro r hr
    simp only [secretClobberRegs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **Main End-to-End Theorem**:
    The exact 222-byte x86-64 machine code emitted by `lean-silicon`'s compiler
    (`compileFunc ctEq4LowIR`) — loaded into flat memory and decoded + executed byte-by-byte
    on Anthropic Rattle's formal `X86` CPU model — computes the exact Lean `@[secret]`
    specification `LeanSilicon.Test.Fixtures.ctEq4` for ALL 2^512 inputs, preserves the SysV
    AMD64 ABI, zeroes all 8 caller-saved registers, and zeroes its local stack frame. -/
theorem ctEq4_compiled_bytes_correct
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (rbp0 rbx0 r120 r130 r140 r150 : BitVec 64)
    (fl0 : Flags) (cA : Choice → Bool) (aA : Nat → Nat) (bgMem : FlatMem) :
    ∃ ef regsF memF,
      compileFunc ctEq4LowIR = .ok ef ∧
      LowIR.checkFunc ctEq4LowIR = #[] ∧
      let codeBase : BitVec 64 := 0x400000#64
      let retAddr  : BitVec 64 := 0x900000#64
      let rsp0     : BitVec 64 := 0x7FFEFFE8#64
      let mem0 :=
        writeMem64
          (writeMem64
            (writeMem64 (writeBytesAt bgMem codeBase ef.code)
              rsp0.toNat retAddr)
            (rsp0.toNat + 8) b2)
          (rsp0.toNat + 16) b3
      let g0 : Gpr → Bits 64 := fun r =>
        match r with
        | .rdi => a0 | .rsi => a1 | .rdx => a2 | .rcx => a3
        | .r8  => b0 | .r9  => b1
        | .rsp => rsp0 | .rbp => rbp0 | .rbx => rbx0
        | .r12 => r120 | .r13 => r130 | .r14 => r140 | .r15 => r150
        | _    => 0#64
      stepN 75 cA aA (makeBareRegs g0 codeBase fl0) mem0 = some (regsF, memF) ∧
      regsF.rip = retAddr ∧
      regsF.gpr.get .rax = ctEq4Spec a0 a1 a2 a3 b0 b1 b2 b3 ∧
      regsF.gpr.get .rax =
        (LeanSilicon.Test.Fixtures.ctEq4
          (UInt64.ofBitVec a0) (UInt64.ofBitVec a1) (UInt64.ofBitVec a2) (UInt64.ofBitVec a3)
          (UInt64.ofBitVec b0) (UInt64.ofBitVec b1) (UInt64.ofBitVec b2) (UInt64.ofBitVec b3)).toBitVec ∧
      regsF.gpr.get .rsp = rsp0 + 8#64 ∧
      regsF.gpr.get .rbp = rbp0 ∧
      regsF.gpr.get .rbx = rbx0 ∧
      regsF.gpr.get .r12 = r120 ∧
      regsF.gpr.get .r13 = r130 ∧
      regsF.gpr.get .r14 = r140 ∧
      regsF.gpr.get .r15 = r150 ∧
      (∀ r ∈ secretClobberRegs, regsF.gpr.get r = 0#64) ∧
      (∀ k < 8, memF (0x7FFEFFC0#64 + BitVec.ofNat 64 k) = 0#8) := by
  have hchk := ctEq4_compiler_layout_ok
  unfold ctEq4CompilerCheck at hchk
  cases hcomp : compileFunc ctEq4LowIR with
  | error e => simp [hcomp] at hchk
  | ok ef =>
    simp only [hcomp, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hsz, hlay⟩ := hchk
    dsimp only
    let codeBase : BitVec 64 := 0x400000#64
    let retAddr  : BitVec 64 := 0x900000#64
    let rsp0     : BitVec 64 := 0x7FFEFFE8#64
    let memCode  := writeBytesAt bgMem codeBase ef.code
    let mem0 :=
      writeMem64
        (writeMem64
          (writeMem64 memCode rsp0.toNat retAddr)
          (rsp0.toNat + 8) b2)
        (rsp0.toNat + 16) b3
    let s0 := readMem64 memCode (frameBaseNat + 8 * 0)
    let s1 := readMem64 memCode (frameBaseNat + 8 * 1)
    let s2 := readMem64 memCode (frameBaseNat + 8 * 2)
    let s3 := readMem64 memCode (frameBaseNat + 8 * 3)
    let s4 := readMem64 memCode (frameBaseNat + 8 * 4)
    let fsBase : FrameState := {
      rax := 0#64, rcx := a3, rdx := a2, rbx := rbx0,
      rsp := rsp0, rbp := rbp0, rsi := a1, rdi := a0,
      r8  := b0,   r9  := b1, r10 := 0#64, r11 := 0#64,
      r12 := r120, r13 := r130, r14 := r140, r15 := r150,
      s0 := s0, s1 := s1, s2 := s2, s3 := s3, s4 := s4,
      s5 := readMem64 memCode (frameBaseNat + 8 * 5),
      s6 := readMem64 memCode (frameBaseNat + 8 * 6),
      s7 := readMem64 memCode (frameBaseNat + 8 * 7)
    }
    let fs0 : FrameState := { fsBase with s5 := retAddr, s6 := b2, s7 := b3 }
    have hrefCode : MemRefines memCode ef.code fsBase := by
      constructor
      · intro j hj
        exact writeBytesAt_hit bgMem codeBase ef.code (by omega) j hj
      · intro idx hidx
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hcodeLe : ef.code.size ≤ 0x100000 := by omega
    have href1 := memRefines_writeSlot hrefCode hcodeLe (idx := 5) (by omega) retAddr
    have href2 := memRefines_writeSlot href1 hcodeLe (idx := 6) (by omega) b2
    have href3 := memRefines_writeSlot href2 hcodeLe (idx := 7) (by omega) b3
    have href0 : MemRefines mem0 ef.code fs0 := href3
    obtain ⟨fsF, hexec, hrax, hrsp, hrbp, hrbx, hr12, hr13, hr14, hr15, hclob, hwipe⟩ :=
      ctEq4Trace_exec a0 a1 a2 a3 b0 b1 b2 b3 rbp0 rbx0 r120 r130 r140 r150 s0 s1 s2 s3 s4
    obtain ⟨flF, memF, hstepN, hrefF⟩ :=
      execTrace_sound cA aA hcodeLe ctEq4Trace 0 hlay href0 hexec
    have hlen75 : ctEq4Trace.length = 75 := rfl
    have hcb0 : BitVec.ofNat 64 codeBaseNat + BitVec.ofNat 64 0 = codeBase := rfl
    have hg0_eq : fs0.getG = (fun r =>
        match r with
        | .rdi => a0 | .rsi => a1 | .rdx => a2 | .rcx => a3
        | .r8  => b0 | .r9  => b1
        | .rsp => rsp0 | .rbp => rbp0 | .rbx => rbx0
        | .r12 => r120 | .r13 => r130 | .r14 => r140 | .r15 => r150
        | _    => 0#64) := by
      funext r; cases r <;> rfl
    rw [hlen75, hcb0, hg0_eq] at hstepN
    refine ⟨ef, makeBareRegs fsF.getG retAddr flF, memF, rfl, ctEq4_lowir_clean, hstepN, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hrax
    · have hlean := ctEq4_lean_eq_spec
        (UInt64.ofBitVec a0) (UInt64.ofBitVec a1) (UInt64.ofBitVec a2) (UInt64.ofBitVec a3)
        (UInt64.ofBitVec b0) (UInt64.ofBitVec b1) (UInt64.ofBitVec b2) (UInt64.ofBitVec b3)
      simpa [makeBareRegs, Table.get_ofFn, FrameState.getG, hlean] using hrax
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hrsp
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hrbp
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hrbx
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hr12
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hr13
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hr14
    · simpa [makeBareRegs, Table.get_ofFn, FrameState.getG] using hr15
    · intro r hr; simpa [makeBareRegs, Table.get_ofFn] using hclob r hr
    · intro k hk
      have hread0 : readMem64 memF frameBaseNat = 0#64 := by
        simpa [FrameState.getS, hwipe] using hrefF.2 0 (by omega)
      exact readMem64_eq_zero_byte memF frameBaseNat (by simp [frameBaseNat]) hread0 k hk

end LeanSilicon.Verify.CtEq4Proof
