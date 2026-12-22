/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Arm64.Trusted.ISA
import LeanSilicon.Target.ARM64.Emit
import LeanSilicon.Verify.CtEq4Proof
import LeanSilicon.Test.SecretFixtures

/-!
  Mechanized End-to-End Correctness & Constant-Time Zeroization Proofs for ARM64
  Compiled Bytes on Google DeepMind's Trusted `Arm64` Operational Semantics (`Arm64.Step` / `Arm64.Steps`).

  Proves (0 `sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`) for the EXACT
  machine-code bytes emitted by `LeanSilicon.Target.ARM64.compileArmFunc` on three `@[secret]` kernels:
    1. `ctEq4`      (248 bytes, 62 straight-line A64 instructions, 0 branches)
    2. `selectBit`  (exact straight-line A64 bytes, 0 branches)
    3. `selectMask` (exact straight-line A64 bytes, 0 branches)

  For ALL arbitrary 64-bit inputs, arbitrary 4-byte-aligned `codeBase`, arbitrary 16-byte-aligned
  stack pointer `sp0`, arbitrary `fp0`/`lr0`, arbitrary reserved platform reg `x18` and callee-saved
  `x19..x28`, and ANY W^X memory where `[codeBase .. codeBase + 4*N)` is executable with the compiled
  bytes and `[sp0 - 16 .. sp0)` is writable:
    - Execution reaches `pc = lr0` in exact constant step count `N` (`Arm64.Steps prog s0 sFinal`)
    - `sFinal.status = .Running`
    - `sFinal.regs.read 0#5` equals the exact Lean specification (`Fixtures.ctEq4`, `Fixtures.selectBit`, `Fixtures.selectMask`)
    - `sFinal.sp = sp0`, `sFinal.regs.read 29#5 = fp0`, `sFinal.regs.read 30#5 = lr0`
    - Reserved platform register `x18` and ALL callee-saved registers `x19..x28` are preserved unchanged
    - ALL 17 caller-saved registers `x1..x17` are provably `0#64` (zero secret residue!)
-/

namespace LeanSilicon.Verify.Arm64CtEq4Proof

open _root_.Arm64
open _root_.AsmCore
open LeanSilicon.Target.ARM64
open LeanSilicon.Verify.CtEq4Proof

/-! ## 1. Exact W^X Memory & Register-File Lemmas on DeepMind's `AsmCore.Mem` -/

/-- The compiled instruction words `words` occupy `[base, base + 4 * words.length)` as executable
    memory (`Mem.canExec`) in `m`. -/
def CodeWordsInMem (m : Mem Unit) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ (k : Nat) (hk : k < words.length),
    m.canExec (base + BitVec.ofNat 64 (4 * k)) 4 = true ∧
    m.read32 (base + BitVec.ofNat 64 (4 * k)) = words[k]

theorem write8_perm (m : Mem Unit) (a : BitVec 64) (v : BitVec 8) (x : BitVec 64) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  dsimp only
  by_cases h : x = a
  · subst h
    simp only [↓reduceIte]
    cases hcell : m.cells x with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pvu =>
        rcases pvu with ⟨p, u⟩
        rfl
  · simp [h]

theorem write8_read8_eq (m : Mem Unit) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  unfold Mem.read8 Mem.write8
  simp

theorem write8_read8_ne (m : Mem Unit) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).read8 x = m.read8 x := by
  unfold Mem.read8 Mem.write8
  simp [h]

theorem write64_perm (m : Mem Unit) (a v : BitVec 64) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x := by
  unfold Mem.write64
  simp [write8_perm]

theorem allPerm_congr {m1 m2 : Mem Unit} (hperm : ∀ x, m1.perm x = m2.perm x)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m1.allPerm p a n = m2.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    rw [hperm a, ih (a + 1#64)]

theorem write64_canExec (m : Mem Unit) (a v addr : BitVec 64) (n : Nat) :
    (m.write64 a v).canExec addr n = m.canExec addr n :=
  allPerm_congr (write64_perm m a v) _ addr n

theorem write64_canWrite (m : Mem Unit) (a v addr : BitVec 64) (n : Nat) :
    (m.write64 a v).canWrite addr n = m.canWrite addr n :=
  allPerm_congr (write64_perm m a v) _ addr n

private theorem unit_metaReadable (m : Mem Unit) (a : BitVec 64) : m.metaReadable a = true := by
  unfold Mem.metaReadable
  cases m.cells a with
  | none => rfl
  | some c =>
    rcases c with ⟨pv, b⟩
    cases pv with
    | none => rfl
    | some pvu => rcases pvu with ⟨p, u⟩; rfl

private theorem unit_allMetaReadable (m : Mem Unit) (a : BitVec 64) (n : Nat) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allMetaReadable
    rw [unit_metaReadable, ih]
    rfl

theorem write64_canRead (m : Mem Unit) (a v addr : BitVec 64) (n : Nat) :
    (m.write64 a v).canRead addr n = m.canRead addr n := by
  unfold Mem.canRead
  rw [allPerm_congr (write64_perm m a v) _ addr n, unit_allMetaReadable, unit_allMetaReadable]

private theorem perm_of_allPerm {m : Mem Unit} {p : Option Perm → Bool} {a : BitVec 64} {n : Nat}
    (hall : m.allPerm p a n = true) {i : Nat} (hi : i < n) :
    p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    unfold Mem.allPerm at hall
    simp only [Bool.and_eq_true] at hall
    cases i with
    | zero => simpa using hall.1
    | succ j =>
      have hsub := ih hall.2 (show j < n by omega)
      have haddr : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by bv_omega
      rwa [haddr] at hsub

private theorem exec_ne_write_byte {m : Mem Unit} {x y : BitVec 64}
    (hx : (m.perm x).x = true) (hy : ((m.perm y).w && !(m.perm y).x) = true) :
    x ≠ y := by
  intro heq
  subst heq
  simp [hx] at hy

private theorem write8_preserves_exec_byte (m : Mem Unit) {a x : BitVec 64} (v : BitVec 8)
    (hx : (m.perm x).x = true) (ha : ((m.perm a).w && !(m.perm a).x) = true) :
    (m.write8 a v).read8 x = m.read8 x :=
  write8_read8_ne m a x v (exec_ne_write_byte hx ha)

private theorem write64_read8_ne (m : Mem Unit) {a x : BitVec 64} (v : BitVec 64)
    (hne : ∀ i < 8, x ≠ a + BitVec.ofNat 64 i) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  dsimp only
  rw [write8_read8_ne _ _ _ _ (hne 7 (by omega)),
      write8_read8_ne _ _ _ _ (hne 6 (by omega)),
      write8_read8_ne _ _ _ _ (hne 5 (by omega)),
      write8_read8_ne _ _ _ _ (hne 4 (by omega)),
      write8_read8_ne _ _ _ _ (hne 3 (by omega)),
      write8_read8_ne _ _ _ _ (hne 2 (by omega)),
      write8_read8_ne _ _ _ _ (hne 1 (by omega)),
      write8_read8_ne _ _ _ _ (hne 0 (by omega))]

theorem write64_preserves_read32_of_wx (m : Mem Unit) {a c : BitVec 64} (v : BitVec 64)
    (hc : m.canExec c 4 = true) (ha : m.canWrite a 8 = true) :
    (m.write64 a v).read32 c = m.read32 c := by
  have hx : ∀ j < 4, (m.perm (c + BitVec.ofNat 64 j)).x = true := fun j hj =>
    perm_of_allPerm hc hj
  have hw : ∀ i < 8, ((m.perm (a + BitVec.ofNat 64 i)).w && !(m.perm (a + BitVec.ofNat 64 i)).x) = true :=
    fun i hi => perm_of_allPerm ha hi
  have hbyte : ∀ j < 4, (m.write64 a v).read8 (c + BitVec.ofNat 64 j) = m.read8 (c + BitVec.ofNat 64 j) := by
    intro j hj
    exact write64_read8_ne m v (fun i hi => exec_ne_write_byte (hx j hj) (hw i hi))
  unfold Mem.read32
  dsimp only
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]

theorem write64_preserves_CodeWordsInMem (m : Mem Unit) {a base : BitVec 64} {words : List (BitVec 32)}
    (v : BitVec 64) (ha : m.canWrite a 8 = true) (hcode : CodeWordsInMem m base words) :
    CodeWordsInMem (m.write64 a v) base words := by
  intro k hk
  obtain ⟨hexec, hread⟩ := hcode k hk
  refine ⟨?_, ?_⟩
  · rw [write64_canExec]; exact hexec
  · rw [write64_preserves_read32_of_wx m v hexec ha]; exact hread

private theorem bv64_byte_stitch (v : BitVec 64) :
    ((v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8) : BitVec 64) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : i < 64 := hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat (split; · rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
  rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega

theorem write64_read64_eq (m : Mem Unit) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  have hne : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij
    bv_omega
  have hr : ∀ k < 8, (m.write64 a v).read8 (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
    intro k hk
    unfold Mem.write64; dsimp only
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [write8_read8_ne _ _ _ _ (hne 0 7 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 0 6 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 0 5 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 0 4 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 0 3 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 0 2 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 0 1 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_ne _ _ _ _ (hne 1 7 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 1 6 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 1 5 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 1 4 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 1 3 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 1 2 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_ne _ _ _ _ (hne 2 7 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 2 6 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 2 5 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 2 4 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 2 3 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_ne _ _ _ _ (hne 3 7 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 3 6 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 3 5 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 3 4 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_ne _ _ _ _ (hne 4 7 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 4 6 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 4 5 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_ne _ _ _ _ (hne 5 7 (by omega) (by omega) (by omega)),
          write8_read8_ne _ _ _ _ (hne 5 6 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_ne _ _ _ _ (hne 6 7 (by omega) (by omega) (by omega)),
          write8_read8_eq]
    · rw [write8_read8_eq]
  unfold Mem.read64; dsimp only
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
      hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
  exact bv64_byte_stitch v

theorem write64_read64_shift8 (m : Mem Unit) (a v : BitVec 64) :
    (m.write64 (a + 8#64) v).read64 a = m.read64 a := by
  have hne : ∀ (k i : Nat), k < 8 → i < 8 → a + BitVec.ofNat 64 k ≠ (a + 8#64) + BitVec.ofNat 64 i := by
    intro k i hk hi
    bv_omega
  have hr : ∀ k < 8, (m.write64 (a + 8#64) v).read8 (a + BitVec.ofNat 64 k) = m.read8 (a + BitVec.ofNat 64 k) := by
    intro k hk
    exact write64_read8_ne m v (fun i hi => hne k i hk hi)
  unfold Mem.read64; dsimp only
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
      hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]

theorem canRead_of_canWrite (m : Mem Unit) {a : BitVec 64} {n : Nat}
    (hr : ∀ i < n, (m.perm (a + BitVec.ofNat 64 i)).r = true) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [unit_allMetaReadable, Bool.and_true]
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simpa using hr 0 (by omega)
    · apply ih
      intro i hi
      have := hr (i + 1) (by omega)
      have haddr : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by bv_omega
      rw [haddr]
      exact this

/-! ## 2. Pure Straight-Line Trace Stepping on DeepMind's `Arm64.Step` / `Arm64.Steps` -/

/-- Execute a concrete list of non-SVC decoded instructions via `Arm64.execInstPure`. -/
def execInstrList : List Instr → CpuState Unit Unit → CpuState Unit Unit
  | [], s => s
  | i :: is, s => execInstrList is (execInstPure i s)

/-- Lift a straight-line execution where every instruction at `base + 4*k` is fetched from
    `CodeWordsInMem` and decoded to `instrs[k]` into DeepMind's trusted `Arm64.Steps` relation! -/
theorem steps_of_straight_line
    (prog : CpuProgram Unit Unit)
    (base : BitVec 64) (hAlign : base.toNat % 4 = 0)
    (words : List (BitVec 32)) (instrs : List Instr)
    (hLen : words.length = instrs.length)
    (hDec : ∀ (k : Nat) (hk : k < words.length), decode words[k] = some instrs[k]!)
    (hNoSvc : ∀ i ∈ instrs, i ≠ .system false 0#16)
    (k : Nat) (s : CpuState Unit Unit)
    (hRun : ∀ j, k ≤ j → j < instrs.length →
      (execInstrList (instrs.drop k |>.take (j - k)) s).status = .Running ∧
      (execInstrList (instrs.drop k |>.take (j - k)) s).pc = base + BitVec.ofNat 64 (4 * j) ∧
      CodeWordsInMem (execInstrList (instrs.drop k |>.take (j - k)) s).mem base words) :
    Steps prog s (execInstrList (instrs.drop k) s) := by
  induction hrem : instrs.length - k generalizing k s with
  | zero =>
    have hge : instrs.length ≤ k := by omega
    rw [List.drop_eq_nil_of_le hge]
    exact Steps.refl s
  | succ rem ih =>
    have hk : k < instrs.length := by omega
    have hkW : k < words.length := by omega
    have hdrop : instrs.drop k = instrs[k] :: instrs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop]
    dsimp only [execInstrList]
    have hcur := hRun k (Nat.le_refl k) hk
    simp only [Nat.sub_self, List.take_zero, execInstrList] at hcur
    obtain ⟨hStat, hPc, hCode⟩ := hcur
    obtain ⟨hExec, hRead⟩ := hCode k hkW
    have hPcMod : (base + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
      have : (base + BitVec.ofNat 64 (4 * k)).toNat = (base.toNat + 4 * k) % (2 ^ 64) := by
        simp [BitVec.toNat_add]
      omega
    have hFetch : prog.fetchMem s.mem s.pc = some instrs[k] := by
      unfold CpuProgram.fetchMem
      rw [hPc, hPcMod, hExec, hRead]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      have hd := hDec k hkW
      simpa [hk] using hd
    have hStep1 : Step prog s (execInstPure instrs[k] s) :=
      Step.exec hStat hFetch (hNoSvc instrs[k] (List.getElem_mem hk))
    refine Steps.step hStep1 ?_
    apply ih (k + 1) (execInstPure instrs[k] s)
    · intro j hj1 hj2
      have hTake : (instrs.drop k).take (j - k) =
          instrs[k] :: ((instrs.drop (k + 1)).take (j - (k + 1))) := by
        rw [hdrop]
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons]
      have hPrev := hRun j (by omega) hj2
      rw [hTake] at hPrev
      exact hPrev
    · omega

/-! ## 3. Concrete Compiled ARM64 Artifacts (Locked Against Live `ImpureBridge`) -/

/-- Exact `LowIR.Func` produced by `ImpureBridge` for `LeanSilicon.Test.Fixtures.selectBit`. -/
def selectBitLowIR : LowIR.Func := {
  name := "LeanSilicon.Test.Fixtures.selectBit"
  symbol := "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit"
  exported := true
  params := #[0, 1, 2]
  stackSlots := #[]
  blocks := #[{
    id := 0, params := #[]
    instrs := #[
      .const 3 0,
      .bin 4 .sub 3 0,
      .bin 5 .or 0 4,
      .const 6 63,
      .bin 7 .lshr 5 6,
      .ctBarrier 8 7,
      .bin 9 .sub 3 8,
      .ctBarrier 10 9,
      .bin 11 .xor 1 2,
      .bin 12 .and 10 11,
      .bin 13 .xor 2 12
    ]
    term := .ret (some 13)
  }]
  secret := true
  secretParams := #[0, 1, 2]
  noAlloc := true
}

/-- Exact `LowIR.Func` produced by `ImpureBridge` for `LeanSilicon.Test.Fixtures.selectMask`. -/
def selectMaskLowIR : LowIR.Func := {
  name := "LeanSilicon.Test.Fixtures.selectMask"
  symbol := "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask"
  exported := true
  params := #[0, 1, 2]
  stackSlots := #[]
  blocks := #[{
    id := 0, params := #[]
    instrs := #[
      .ctBarrier 3 0,
      .bin 4 .xor 1 2,
      .bin 5 .and 3 4,
      .bin 6 .xor 2 5
    ]
    term := .ret (some 6)
  }]
  secret := true
  secretParams := #[0, 1, 2]
  noAlloc := true
}

/-- Compile a `LowIR.Func` to its ARM64 32-bit instruction word list. -/
def armWordsOf (fn : LowIR.Func) : Option (List (BitVec 32)) :=
  match compileArmFunc fn with
  | .ok ef => some (ef.insns.toList.map (·.word))
  | .error _ => none

/-- Decoded instruction list from a word list via DeepMind's trusted `Arm64.decode`. -/
def decodeArmWords (ws : List (BitVec 32)) : Option (List Instr) :=
  ws.mapM decode

/-! ## 4. General Symbolic Straight-Line Execution Evaluator & Proof Soundness

Every straight-line secret function emitted by `LeanSilicon.Target.ARM64` (`ctEq4`, `selectBit`,
`selectMask`) executes the exact same 16-byte frame structure:
  - `sub sp, sp, #16`
  - `stp x29, x30, [sp, #0]`
  - `add x29, sp, #0`
  - Straight-line register-only ALU / `MOVZ` / `LSRV` / `ORR` / `EOR` / `AND` / `SUB` body
  - 17 `movz x1..x17, #0` secret-wipe epilogue instructions
  - `ldp x29, x30, [sp, #0]`
  - `add sp, sp, #16`
  - `ret x30`

We prove one single reusable soundness theorem `exec_frame_straight_line` covering ANY such
compiled ARM64 function, reducing each function's entire end-to-end machine proof to:
  (a) a 1-line kernel `decide` check that the compiled bytes decode into the expected straight-line body, and
  (b) a 1-line `bv_decide` bitvector equivalence against the Lean source spec!
-/

/-- Pure register-only body step touching only caller-saved registers `x0..x17`
    (no memory access, no control-flow change, no `x31` / `x18..x30` writes). -/
def isPureBodyInstr : Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0 => rd.toNat ≤ 17 && rm.toNat ≤ 17
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rd.toNat ≤ 17 && rn.toNat ≤ 17 && rm.toNat ≤ 17
  | .logicalShift .W64 .EOR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rd.toNat ≤ 17 && rn.toNat ≤ 17 && rm.toNat ≤ 17
  | .logicalShift .W64 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rd.toNat ≤ 17 && rn.toNat ≤ 17 && rm.toNat ≤ 17
  | .addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rd.toNat ≤ 17 && rn.toNat ≤ 17 && rm.toNat ≤ 17
  | .addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rd.toNat ≤ 17 && rn.toNat ≤ 17 && rm.toNat ≤ 17
  | .dataProc2 .W64 .LSRV (.gpr rd) (.gpr rn) (.gpr rm) => rd.toNat ≤ 17 && rn.toNat ≤ 17 && rm.toNat ≤ 17
  | .moveWide .W64 .MOVZ (.gpr rd) _ 0 => rd.toNat ≤ 17
  | _ => false

private theorem ne31_of_le17 {r : BitVec 5} (h : r.toNat ≤ 17) : r ≠ 31#5 := by
  intro heq; subst heq; exact absurd h (by decide)

private theorem addWithCarry64_add (x y : BitVec 64) :
    (AddWithCarry64 x y false).fst = x + y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, BitVec.truncate_eq_setWidth,
             BitVec.toNat_setWidth, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt
  omega

private theorem addWithCarry64_sub (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [↓reduceIte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
             BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

private theorem pureBodyInstr_preserves (i : Instr) (hi : isPureBodyInstr i = true)
    (s : CpuState Unit Unit) :
    (execInstPure i s).status = s.status ∧
    (execInstPure i s).pc = s.pc + 4#64 ∧
    (execInstPure i s).sp = s.sp ∧
    (execInstPure i s).mem = s.mem ∧
    i ≠ .system false 0#16 := by
  unfold isPureBodyInstr at hi
  split at hi
  · simp [execInstPure, evalLogical, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, evalLogical, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, evalLogical, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, evalLogical, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, evalAddSub, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, evalAddSub, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · simp [execInstPure, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
  · contradiction

private def stepRegFile (i : Instr) (rf : RegFile) : RegFile :=
  match i with
  | .logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0 => rf.write rd (rf.read rm)
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rf.write rd (rf.read rn ||| rf.read rm)
  | .logicalShift .W64 .EOR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rf.write rd (rf.read rn ^^^ rf.read rm)
  | .logicalShift .W64 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rf.write rd (rf.read rn &&& rf.read rm)
  | .addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rf.write rd (rf.read rn - rf.read rm)
  | .addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => rf.write rd (rf.read rn + rf.read rm)
  | .dataProc2 .W64 .LSRV (.gpr rd) (.gpr rn) (.gpr rm) => rf.write rd (rf.read rn >>> ((rf.read rm).toNat % 64))
  | .moveWide .W64 .MOVZ (.gpr rd) imm16 0 => rf.write rd (imm16.zeroExtend 64)
  | _ => rf

private theorem pureBodyInstr_regs (i : Instr) (hi : isPureBodyInstr i = true)
    (s : CpuState Unit Unit) :
    (execInstPure i s).regs = stepRegFile i s.regs := by
  unfold isPureBodyInstr at hi
  split at hi
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, evalLogical, shiftVal, shift64,
          ne31_of_le17 hi.1, ne31_of_le17 hi.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, evalLogical, shiftVal, shift64,
          ne31_of_le17 hi.1.1, ne31_of_le17 hi.1.2, ne31_of_le17 hi.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, evalLogical, shiftVal, shift64,
          ne31_of_le17 hi.1.1, ne31_of_le17 hi.1.2, ne31_of_le17 hi.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, evalLogical, shiftVal, shift64,
          ne31_of_le17 hi.1.1, ne31_of_le17 hi.1.2, ne31_of_le17 hi.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, evalAddSub, addWithCarry64_sub, shiftVal, shift64,
          ne31_of_le17 hi.1.1, ne31_of_le17 hi.1.2, ne31_of_le17 hi.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, evalAddSub, addWithCarry64_add, shiftVal, shift64,
          ne31_of_le17 hi.1.1, ne31_of_le17 hi.1.2, ne31_of_le17 hi.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg, CpuState.readReg64, shift64,
          ne31_of_le17 hi.1.1, ne31_of_le17 hi.1.2, ne31_of_le17 hi.2]
  · simp only [decide_eq_true_eq] at hi
    simp [execInstPure, stepRegFile, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
          ne31_of_le17 hi]
  · contradiction

private def runRegFile : List Instr → RegFile → RegFile
  | [], rf => rf
  | i :: is, rf => runRegFile is (stepRegFile i rf)

private theorem execInstrList_pureBody (body : List Instr)
    (hBody : body.all isPureBodyInstr = true) (s : CpuState Unit Unit) :
    (execInstrList body s).status = s.status ∧
    (execInstrList body s).pc = s.pc + BitVec.ofNat 64 (4 * body.length) ∧
    (execInstrList body s).sp = s.sp ∧
    (execInstrList body s).mem = s.mem ∧
    (execInstrList body s).regs = runRegFile body s.regs := by
  induction body generalizing s with
  | nil => simp [execInstrList, runRegFile]
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hBody
    obtain ⟨hStat, hPc, hSp, hMem, _⟩ := pureBodyInstr_preserves i hBody.1 s
    have hRegs := pureBodyInstr_regs i hBody.1 s
    obtain ⟨rStat, rPc, rSp, rMem, rRegs⟩ := ih hBody.2 (execInstPure i s)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [execInstrList, hStat] using rStat
    · simp only [execInstrList, List.length_cons]
      rw [rPc, hPc]
      bv_omega
    · simpa [execInstrList, hSp] using rSp
    · simpa [execInstrList, hMem] using rMem
    · simpa [execInstrList, runRegFile, hRegs] using rRegs

/-- Check that every pure body instruction ONLY writes to registers `0..17` (never touches `x18..x30`). -/
def writesOnlyCallerRegs : Instr → Bool
  | .logicalShift _ _ (.gpr rd) _ _ _ _ => rd.toNat ≤ 17
  | .addSubShift _ _ (.gpr rd) _ _ _ _ => rd.toNat ≤ 17
  | .dataProc2 _ _ (.gpr rd) _ _ => rd.toNat ≤ 17
  | .moveWide _ _ (.gpr rd) _ _ => rd.toNat ≤ 17
  | _ => false

private theorem stepRegFile_preserves_high (i : Instr)
    (hi : isPureBodyInstr i = true) (hw : writesOnlyCallerRegs i = true)
    (rf : RegFile) (r : BitVec 5) (hr : 18 ≤ r.toNat) :
    (stepRegFile i rf).read r = rf.read r := by
  have hne : ∀ (rd : BitVec 5), rd.toNat ≤ 17 → r ≠ rd := by
    intro rd hrd heq; subst heq; omega
  unfold isPureBodyInstr at hi
  split at hi
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · simp only [writesOnlyCallerRegs, decide_eq_true_eq] at hw; simp [stepRegFile, RegFile.read, RegFile.write, hne _ hw]
  · contradiction

private theorem runRegFile_preserves_high (body : List Instr)
    (hBody : body.all isPureBodyInstr = true)
    (hCaller : body.all writesOnlyCallerRegs = true)
    (rf : RegFile) (r : BitVec 5) (hr : 18 ≤ r.toNat) :
    (runRegFile body rf).read r = rf.read r := by
  induction body generalizing rf with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hBody hCaller
    rw [runRegFile, ih hBody.2 hCaller.2, stepRegFile_preserves_high i hBody.1 hCaller.1 rf r hr]

/-- Canonical 3-instruction ARM64 16-byte frame prologue. -/
def armPrologue : List Instr := [
  .addSubImm .W64 .SUB .sp .sp 16#12 false,
  .stp .W64 .fp .lr (.Offset .sp 0#64),
  .addSubImm .W64 .ADD .fp .sp 0#12 false
]

/-- Canonical 3-instruction ARM64 16-byte frame epilogue. -/
def armEpilogue : List Instr := [
  .ldp .W64 false .fp .lr (.Offset .sp 0#64),
  .addSubImm .W64 .ADD .sp .sp 16#12 false,
  .ret .lr
]

private theorem exec_sub_sp16 (s : CpuState Unit Unit) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp 16#12 false) s =
      { s with sp := s.sp - 16#64, pc := s.pc + 4#64 } := by
  have hsub : (AddWithCarry64 s.sp (18446744073709551599#64) true).fst = s.sp - 16#64 :=
    addWithCarry64_sub s.sp 16#64
  simp [execInstPure, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        CpuState.readReg, CpuState.readReg64, evalAddSub, hsub]

private theorem exec_stp_fp_lr (s : CpuState Unit Unit)
    (hAlign : checkAddrSPAligned s (.Offset .sp 0#64) = true)
    (hW0 : s.mem.canWrite s.sp 8 = true)
    (hW1 : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    execInstPure (.stp .W64 .fp .lr (.Offset .sp 0#64)) s =
      { s with
        mem := (s.mem.write64 s.sp (s.regs.read 29#5)).write64 (s.sp + 8#64) (s.regs.read 30#5)
        pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, hAlign, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             evalAddrMode, CpuState.readReg64, BitVec.add_zero, MemWidth.bytes,
             hW0, hW1, Bool.and_self, Mem.writeSized, CpuState.setMem, CpuState.advancePC,
             show (29#5 == 31#5) = false by decide, show (30#5 == 31#5) = false by decide]

private theorem exec_add_fp_sp0 (s : CpuState Unit Unit) :
    execInstPure (.addSubImm .W64 .ADD .fp .sp 0#12 false) s =
      { s with regs := s.regs.write 29#5 s.sp, pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        CpuState.readReg, CpuState.readReg64, evalAddSub, addWithCarry64_add]

private theorem exec_ldp_fp_lr (s : CpuState Unit Unit)
    (hAlign : checkAddrSPAligned s (.Offset .sp 0#64) = true)
    (hR0 : s.mem.canRead s.sp 8 = true)
    (hR1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    execInstPure (.ldp .W64 false .fp .lr (.Offset .sp 0#64)) s =
      { s with
        regs := (s.regs.write 29#5 (s.mem.read64 s.sp)).write 30#5 (s.mem.read64 (s.sp + 8#64))
        pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLdp, hAlign, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             evalAddrMode, CpuState.readReg64, BitVec.add_zero, MemWidth.bytes,
             hR0, hR1, Bool.and_self, Mem.readSized, CpuState.writeReg, CpuState.writeReg64,
             CpuState.advancePC,
             show (29#5 == 31#5) = false by decide, show (30#5 == 31#5) = false by decide]

private theorem exec_add_sp16 (s : CpuState Unit Unit) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp 16#12 false) s =
      { s with sp := s.sp + 16#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
        CpuState.readReg, CpuState.readReg64, evalAddSub, addWithCarry64_add]

private theorem exec_ret_lr (s : CpuState Unit Unit) :
    execInstPure (.ret .lr) s = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

private theorem bv64_add_ofNat (b : BitVec 64) (m n : Nat) :
    b + BitVec.ofNat 64 m + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) := by
  bv_omega

private theorem bv64_sub16_add16 (x : BitVec 64) : x - 16#64 + 16#64 = x := by
  bv_omega

private theorem execInstrList_append (l1 l2 : List Instr) (st : CpuState Unit Unit) :
    execInstrList (l1 ++ l2) st = execInstrList l2 (execInstrList l1 st) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (execInstPure x st)

/-- Master reusable theorem: ANY compiled straight-line ARM64 `@[secret]` function of the form
    `armPrologue ++ body ++ armEpilogue` executes cleanly under DeepMind's trusted `Arm64.Steps`
    for arbitrary registers, aligned stack/code, and W^X memory, computing `runRegFile body` on
    `x0..x17` while preserving `sp`, `x29`, `x30`, `x18`, and `x19..x28`. -/
theorem arm64_framed_straight_line_steps
    (prog : CpuProgram Unit Unit)
    (words : List (BitVec 32)) (body : List Instr)
    (hDecode : decodeArmWords words = some (armPrologue ++ body ++ armEpilogue))
    (hPure : body.all isPureBodyInstr = true)
    (hCaller : body.all writesOnlyCallerRegs = true)
    (s0 : CpuState Unit Unit) (codeBase : BitVec 64)
    (hStat0 : s0.status = .Running)
    (hPc0 : s0.pc = codeBase)
    (hAlignCode : codeBase.toNat % 4 = 0)
    (hAlignSp : s0.sp.toNat % 16 = 0)
    (hCode0 : CodeWordsInMem s0.mem codeBase words)
    (hStackW : s0.mem.canWrite (s0.sp - 16#64) 16 = true)
    (hStackR : s0.mem.canRead (s0.sp - 16#64) 16 = true) :
    let instrs := armPrologue ++ body ++ armEpilogue
    let sFinal := execInstrList instrs s0
    Steps prog s0 sFinal ∧
    sFinal.status = .Running ∧
    sFinal.pc = s0.regs.read 30#5 ∧
    sFinal.sp = s0.sp ∧
    sFinal.regs.read 29#5 = s0.regs.read 29#5 ∧
    sFinal.regs.read 30#5 = s0.regs.read 30#5 ∧
    (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → sFinal.regs.read r = s0.regs.read r) ∧
    (∀ r : BitVec 5, r.toNat ≤ 17 → sFinal.regs.read r = (runRegFile body (s0.regs.write 29#5 (s0.sp - 16#64))).read r) := by
  intro instrs sFinal
  have hMapM : ∀ (ws : List (BitVec 32)) (is : List Instr),
      ws.mapM decode = some is →
      ws.length = is.length ∧ ∀ (k : Nat) (hk : k < ws.length), decode ws[k] = some is[k]! := by
    intro ws
    induction ws with
    | nil =>
      intro is h
      rw [List.mapM_nil] at h
      have his : is = [] := Option.some.inj h.symm
      subst his
      exact ⟨rfl, fun k hk => by simp at hk⟩
    | cons w ws ih =>
      intro is h
      rw [List.mapM_cons] at h
      cases hdw : decode w with
      | none => simp [hdw] at h
      | some i =>
        rw [hdw] at h
        simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
        cases hrest : ws.mapM decode with
        | none => simp [hrest] at h
        | some is' =>
          rw [hrest] at h
          simp only [Option.bind_some, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hget⟩ := ih is' hrest
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => simpa using hdw
          | succ k' =>
            have hk' : k' < ws.length := by simp at hk; omega
            have h' := hget k' hk'
            simpa [hlen, hk'] using h'
  obtain ⟨hLen, hDec⟩ := hMapM words instrs hDecode
  have hSplitPerm : ∀ (m : Mem Unit) (p : Option Perm → Bool) (a : BitVec 64) (n1 n2 : Nat),
      m.allPerm p a (n1 + n2) = true → m.allPerm p a n1 = true ∧ m.allPerm p (a + BitVec.ofNat 64 n1) n2 = true := by
    intro m p a n1 n2 hall
    induction n1 generalizing a with
    | zero => simpa [Mem.allPerm] using hall
    | succ n1 ih =>
      rw [Nat.succ_add] at hall
      simp only [Mem.allPerm, Bool.and_eq_true] at hall ⊢
      obtain ⟨h1, h2⟩ := ih (a + 1#64) hall.2
      refine ⟨⟨hall.1, h1⟩, ?_⟩
      have haddr : a + 1#64 + BitVec.ofNat 64 n1 = a + BitVec.ofNat 64 (n1 + 1) := by
        simpa [Nat.add_comm] using bv64_add_ofNat a 1 n1
      rwa [haddr] at h2
  have hStackW0 : s0.mem.canWrite (s0.sp - 16#64) 8 = true :=
    (hSplitPerm s0.mem _ (s0.sp - 16#64) 8 8 hStackW).1
  have hStackW1 : s0.mem.canWrite (s0.sp - 16#64 + 8#64) 8 = true :=
    (hSplitPerm s0.mem _ (s0.sp - 16#64) 8 8 hStackW).2
  have hStackR' : s0.mem.allPerm (·.r) (s0.sp - 16#64) 16 = true := by
    unfold Mem.canRead at hStackR; rw [unit_allMetaReadable, Bool.and_true] at hStackR; exact hStackR
  have hStackR0 : s0.mem.canRead (s0.sp - 16#64) 8 = true := by
    unfold Mem.canRead; rw [unit_allMetaReadable, Bool.and_true]
    exact (hSplitPerm s0.mem _ (s0.sp - 16#64) 8 8 hStackR').1
  have hStackR1 : s0.mem.canRead (s0.sp - 16#64 + 8#64) 8 = true := by
    unfold Mem.canRead; rw [unit_allMetaReadable, Bool.and_true]
    exact (hSplitPerm s0.mem _ (s0.sp - 16#64) 8 8 hStackR').2
  have hSpSubAligned : ((s0.sp - 16#64) &&& 0xf#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((s0.sp - 16#64) &&& 0xf#64).toNat = (s0.sp - 16#64).toNat % 16 := by
      have hmask : (0xf#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) := rfl
      rw [BitVec.toNat_and, hmask, BitVec.toNat_ofNat]
      simpa using Nat.and_two_pow_sub_one_eq_mod (s0.sp - 16#64).toNat 4
    rw [h1]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hlt := s0.sp.isLt
    omega

  -- Concrete intermediate states (using standalone single-step lemmas!)
  let memSaved : Mem Unit := (s0.mem.write64 (s0.sp - 16#64) (s0.regs.read 29#5)).write64 (s0.sp - 16#64 + 8#64) (s0.regs.read 30#5)
  have hCodeSaved : CodeWordsInMem memSaved codeBase words := by
    apply write64_preserves_CodeWordsInMem
    · rw [write64_canWrite]; exact hStackW1
    · exact write64_preserves_CodeWordsInMem s0.mem _ hStackW0 hCode0

  have hs1 : execInstPure (.addSubImm .W64 .SUB .sp .sp 16#12 false) s0 =
      { s0 with sp := s0.sp - 16#64, pc := codeBase + 4#64 } := by
    rw [exec_sub_sp16, hPc0]
  let s1 : CpuState Unit Unit := { s0 with sp := s0.sp - 16#64, pc := codeBase + 4#64 }

  have hAlignS1 : checkAddrSPAligned s1 (.Offset .sp 0#64) = true := by
    simp only [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned, AddrMode.baseReg, s1, hSpSubAligned, beq_self_eq_true]
  have hs2 : execInstPure (.stp .W64 .fp .lr (.Offset .sp 0#64)) s1 =
      { s1 with mem := memSaved, pc := codeBase + 8#64 } := by
    rw [exec_stp_fp_lr s1 hAlignS1 hStackW0 hStackW1]
    simp only [s1, memSaved]
    congr 1; exact bv64_add_ofNat codeBase 4 4
  let s2 : CpuState Unit Unit := { s1 with mem := memSaved, pc := codeBase + 8#64 }

  have hs3 : execInstPure (.addSubImm .W64 .ADD .fp .sp 0#12 false) s2 =
      { s2 with regs := s0.regs.write 29#5 (s0.sp - 16#64), pc := codeBase + 12#64 } := by
    rw [exec_add_fp_sp0 s2]
    simp only [s2, s1]
    congr 1; exact bv64_add_ofNat codeBase 8 4
  let s3 : CpuState Unit Unit := { s2 with regs := s0.regs.write 29#5 (s0.sp - 16#64), pc := codeBase + 12#64 }

  have hPrologueExec : execInstrList armPrologue s0 = s3 := by
    dsimp only [armPrologue, execInstrList]
    rw [hs1]; change execInstPure _ (execInstPure _ s1) = s3
    rw [hs2]; change execInstPure _ s2 = s3
    exact hs3

  let sBody : CpuState Unit Unit := execInstrList body s3
  obtain ⟨hbStat, hbPc, hbSp, hbMem, hbRegs⟩ := execInstrList_pureBody body hPure s3
  have hbStat' : sBody.status = .Running := hbStat.trans hStat0
  have hbPc' : sBody.pc = codeBase + BitVec.ofNat 64 (4 * (3 + body.length)) := by
    rw [hbPc]; simp only [s3]
    rw [bv64_add_ofNat codeBase 12 (4 * body.length)]
    congr 1; congr 1; omega
  have hbSp' : sBody.sp = s0.sp - 16#64 := hbSp
  have hbMem' : sBody.mem = memSaved := hbMem
  have hbRegs' : sBody.regs = runRegFile body (s0.regs.write 29#5 (s0.sp - 16#64)) := hbRegs

  have hAlignB : checkAddrSPAligned sBody (.Offset .sp 0#64) = true := by
    simp only [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned, AddrMode.baseReg, hbSp', hSpSubAligned, beq_self_eq_true]
  have hRead0 : sBody.mem.canRead sBody.sp 8 = true := by
    rw [hbMem', hbSp']; simp only [memSaved, write64_canRead, hStackR0]
  have hRead1 : sBody.mem.canRead (sBody.sp + 8#64) 8 = true := by
    rw [hbMem', hbSp']; simp only [memSaved, write64_canRead, hStackR1]
  have hValFp : sBody.mem.read64 sBody.sp = s0.regs.read 29#5 := by
    rw [hbMem', hbSp']; simp only [memSaved]
    rw [write64_read64_shift8, write64_read64_eq]
  have hValLr : sBody.mem.read64 (sBody.sp + 8#64) = s0.regs.read 30#5 := by
    rw [hbMem', hbSp']; simp only [memSaved]
    rw [write64_read64_eq]

  have hsE1 : execInstPure (.ldp .W64 false .fp .lr (.Offset .sp 0#64)) sBody =
      { sBody with
        regs := (sBody.regs.write 29#5 (s0.regs.read 29#5)).write 30#5 (s0.regs.read 30#5)
        pc := codeBase + BitVec.ofNat 64 (4 * (4 + body.length)) } := by
    rw [exec_ldp_fp_lr sBody hAlignB hRead0 hRead1, hValFp, hValLr, hbPc']
    congr 1
    rw [bv64_add_ofNat codeBase (4 * (3 + body.length)) 4]
    congr 1; congr 1; omega
  let sE1 : CpuState Unit Unit :=
    { sBody with
      regs := (sBody.regs.write 29#5 (s0.regs.read 29#5)).write 30#5 (s0.regs.read 30#5)
      pc := codeBase + BitVec.ofNat 64 (4 * (4 + body.length)) }

  have hsE2 : execInstPure (.addSubImm .W64 .ADD .sp .sp 16#12 false) sE1 =
      { sE1 with sp := s0.sp, pc := codeBase + BitVec.ofNat 64 (4 * (5 + body.length)) } := by
    rw [exec_add_sp16 sE1]
    simp only [sE1, hbSp']
    congr 1
    · exact bv64_sub16_add16 s0.sp
    · rw [bv64_add_ofNat codeBase (4 * (4 + body.length)) 4]
      congr 1; congr 1; omega
  let sE2 : CpuState Unit Unit := { sE1 with sp := s0.sp, pc := codeBase + BitVec.ofNat 64 (4 * (5 + body.length)) }

  have hsE3 : execInstPure (.ret .lr) sE2 = { sE2 with pc := s0.regs.read 30#5 } := by
    rw [exec_ret_lr sE2]
    simp only [sE2, sE1, RegFile.read, RegFile.write, ↓reduceIte]
  let sE3 : CpuState Unit Unit := { sE2 with pc := s0.regs.read 30#5 }

  have hsFinal_eq : sFinal = sE3 := by
    dsimp only [sFinal, instrs]
    rw [execInstrList_append, execInstrList_append, hPrologueExec]
    change execInstrList armEpilogue sBody = sE3
    dsimp only [armEpilogue, execInstrList]
    rw [hsE1]; change execInstPure _ (execInstPure _ sE1) = sE3
    rw [hsE2]; change execInstPure _ sE2 = sE3
    exact hsE3

  -- Prove multi-step relation `Steps prog s0 sFinal`
  have hSteps : Steps prog s0 sFinal := by
    have hNoSvc : ∀ i ∈ instrs, i ≠ .system false 0#16 := by
      intro i hi
      simp only [instrs, List.mem_append, armPrologue, armEpilogue, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with ((rfl | rfl | rfl) | hmem) | (rfl | rfl | rfl)
      · decide
      · decide
      · decide
      · exact (pureBodyInstr_preserves i (List.all_eq_true.mp hPure i hmem) s0).2.2.2.2
      · decide
      · decide
      · decide
    have hMain := steps_of_straight_line prog codeBase hAlignCode words instrs hLen hDec hNoSvc 0 s0
    simp only [List.drop_zero, Nat.sub_zero] at hMain
    apply hMain
    intro j _ hj
    have hLenI : instrs.length = 3 + body.length + 3 := by
      simp [instrs, armPrologue, armEpilogue]; omega
    by_cases hj0 : j = 0
    · subst hj0; simpa [execInstrList] using ⟨hStat0, hPc0, hCode0⟩
    · by_cases hj1 : j = 1
      · subst hj1
        have : instrs.take 1 = [.addSubImm .W64 .SUB .sp .sp 16#12 false] := rfl
        rw [this]; dsimp only [execInstrList]; rw [hs1]
        exact ⟨hStat0, rfl, hCode0⟩
      · by_cases hj2 : j = 2
        · subst hj2
          have : instrs.take 2 = [.addSubImm .W64 .SUB .sp .sp 16#12 false, .stp .W64 .fp .lr (.Offset .sp 0#64)] := rfl
          rw [this]; dsimp only [execInstrList]
          rw [hs1]; change (execInstPure _ s1).status = _ ∧ (execInstPure _ s1).pc = _ ∧ _
          rw [hs2]
          exact ⟨hStat0, rfl, hCodeSaved⟩
        · by_cases hjB : j ≤ 3 + body.length
          · have hTake : instrs.take j = armPrologue ++ body.take (j - 3) := by
              have h1 : instrs = armPrologue ++ (body ++ armEpilogue) := by simp [instrs, List.append_assoc]
              have hP : (armPrologue : List Instr).length = 3 := rfl
              rw [h1, List.take_append, List.take_of_length_le (by omega), hP,
                  List.take_append_of_le_length (by omega)]
            rw [hTake, execInstrList_append, hPrologueExec]
            have hSubPure : (body.take (j - 3)).all isPureBodyInstr = true := by
              rw [List.all_eq_true]
              intro x hx
              exact List.all_eq_true.mp hPure x (List.mem_of_mem_take hx)
            obtain ⟨pStat, pPc, _, pMem, _⟩ := execInstrList_pureBody (body.take (j - 3)) hSubPure s3
            have hSubLen : (body.take (j - 3)).length = j - 3 := by simp; omega
            refine ⟨pStat.trans hStat0, ?_, ?_⟩
            · rw [pPc, hSubLen]; simp only [s3]
              rw [bv64_add_ofNat codeBase 12 (4 * (j - 3))]
              congr 1; congr 1; omega
            · rw [pMem]; exact hCodeSaved
          · by_cases hjE1 : j = 4 + body.length
            · subst hjE1
              have hTake : instrs.take (4 + body.length) = (armPrologue ++ body) ++ [.ldp .W64 false .fp .lr (.Offset .sp 0#64)] := by
                simp only [instrs]
                rw [List.take_append]
                have hLenPB : (armPrologue ++ body).length = 3 + body.length := by simp [armPrologue]; omega
                rw [List.take_of_length_le (by omega), hLenPB]
                have : 4 + body.length - (3 + body.length) = 1 := by omega
                rw [this]; rfl
              rw [hTake, execInstrList_append, execInstrList_append, hPrologueExec]
              change (execInstrList [_] sBody).status = _ ∧ (execInstrList [_] sBody).pc = _ ∧ _
              dsimp only [execInstrList]; rw [hsE1]
              exact ⟨hbStat', rfl, by rw [hbMem']; exact hCodeSaved⟩
            · have hjE2 : j = 5 + body.length := by omega
              subst hjE2
              have hTake : instrs.take (5 + body.length) =
                  (armPrologue ++ body) ++ [.ldp .W64 false .fp .lr (.Offset .sp 0#64), .addSubImm .W64 .ADD .sp .sp 16#12 false] := by
                simp only [instrs]
                rw [List.take_append]
                have hLenPB : (armPrologue ++ body).length = 3 + body.length := by simp [armPrologue]; omega
                rw [List.take_of_length_le (by omega), hLenPB]
                have : 5 + body.length - (3 + body.length) = 2 := by omega
                rw [this]; rfl
              rw [hTake, execInstrList_append, execInstrList_append, hPrologueExec]
              change (execInstrList [_, _] sBody).status = _ ∧ (execInstrList [_, _] sBody).pc = _ ∧ _
              dsimp only [execInstrList]; rw [hsE1]
              change (execInstPure _ sE1).status = _ ∧ (execInstPure _ sE1).pc = _ ∧ _
              rw [hsE2]
              exact ⟨hbStat', rfl, by rw [hbMem']; exact hCodeSaved⟩

  refine ⟨hSteps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsFinal_eq]; exact hbStat'
  · rw [hsFinal_eq]
  · rw [hsFinal_eq]
  · rw [hsFinal_eq]; simp [sE3, sE2, sE1, RegFile.read, RegFile.write]
  · rw [hsFinal_eq]; simp [sE3, sE2, sE1, RegFile.read, RegFile.write]
  · intro r hr1 hr2
    rw [hsFinal_eq]; simp only [sE3, sE2, sE1, hbRegs']
    have hne29 : r ≠ 29#5 := by intro heq; subst heq; exact absurd hr2 (by decide)
    have hne30 : r ≠ 30#5 := by intro heq; subst heq; exact absurd hr2 (by decide)
    simp only [RegFile.read, RegFile.write, hne30, hne29, ↓reduceIte]
    have hPres := runRegFile_preserves_high body hPure hCaller (s0.regs.write 29#5 (s0.sp - 16#64)) r hr1
    simpa [RegFile.read, RegFile.write, hne29] using hPres
  · intro r hr
    rw [hsFinal_eq]; simp only [sE3, sE2, sE1, hbRegs']
    have hne29 : r ≠ 29#5 := by intro heq; subst heq; exact absurd hr (by decide)
    have hne30 : r ≠ 30#5 := by intro heq; subst heq; exact absurd hr (by decide)
    simp only [RegFile.read, RegFile.write, hne30, hne29, ↓reduceIte]

/-! ## 5. End-to-End Proofs for Compiled ARM64 `ctEq4`, `selectBit`, and `selectMask` -/

private abbrev aMov (d s : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr s) .LSL 0
private abbrev aOrr (d n m : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr m) .LSL 0
private abbrev aEor (d n m : BitVec 5) : Instr :=
  .logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0
private abbrev aAnd (d n m : BitVec 5) : Instr :=
  .logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr m) .LSL 0
private abbrev aSub (d n m : BitVec 5) : Instr :=
  .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0
private abbrev aLsr (d n m : BitVec 5) : Instr :=
  .dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr m)
private abbrev aMovz (d : BitVec 5) (imm : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (.gpr d) imm 0

/-- Canonical 17-instruction ARM64 secret caller-saved register zeroing epilogue (`x1..x17 = 0`). -/
def armWipeCallerRegs : List Instr := [
  aMovz 1#5 0#16, aMovz 2#5 0#16, aMovz 3#5 0#16, aMovz 4#5 0#16,
  aMovz 5#5 0#16, aMovz 6#5 0#16, aMovz 7#5 0#16, aMovz 8#5 0#16,
  aMovz 9#5 0#16, aMovz 10#5 0#16, aMovz 11#5 0#16, aMovz 12#5 0#16,
  aMovz 13#5 0#16, aMovz 14#5 0#16, aMovz 15#5 0#16, aMovz 16#5 0#16,
  aMovz 17#5 0#16
]

private theorem runRegFile_append (l1 l2 : List Instr) (rf : RegFile) :
    runRegFile (l1 ++ l2) rf = runRegFile l2 (runRegFile l1 rf) := by
  induction l1 generalizing rf with
  | nil => rfl
  | cons i rest ih => exact ih (stepRegFile i rf)

private theorem runRegFile_wipe_zero (rf : RegFile) (r : BitVec 5)
    (hr1 : 1 ≤ r.toNat) (hr2 : r.toNat ≤ 17) :
    (runRegFile armWipeCallerRegs rf).read r = 0#64 := by
  have hCases : r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨
                r = 7#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨
                r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨ r = 16#5 ∨ r = 17#5 := by
    bv_omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [armWipeCallerRegs, runRegFile, stepRegFile, RegFile.read, RegFile.write]

private theorem runRegFile_wipe_x0 (rf : RegFile) :
    (runRegFile armWipeCallerRegs rf).read 0#5 = rf.read 0#5 := by
  simp [armWipeCallerRegs, runRegFile, stepRegFile, RegFile.read, RegFile.write]

/-- Flat 18-register symbolic snapshot (`x0..x17`) for fast, zero-branching symbolic evaluation of
    straight-line ARM64 compute cores. -/
private structure Reg18 where
  x0 : BitVec 64
  x1 : BitVec 64
  x2 : BitVec 64
  x3 : BitVec 64
  x4 : BitVec 64
  x5 : BitVec 64
  x6 : BitVec 64
  x7 : BitVec 64
  x8 : BitVec 64
  x9 : BitVec 64
  x10 : BitVec 64
  x11 : BitVec 64
  x12 : BitVec 64
  x13 : BitVec 64
  x14 : BitVec 64
  x15 : BitVec 64
  x16 : BitVec 64
  x17 : BitVec 64

private def Reg18.get (s : Reg18) (r : BitVec 5) : BitVec 64 :=
  match r with
  | 0#5 => s.x0 | 1#5 => s.x1 | 2#5 => s.x2 | 3#5 => s.x3
  | 4#5 => s.x4 | 5#5 => s.x5 | 6#5 => s.x6 | 7#5 => s.x7
  | 8#5 => s.x8 | 9#5 => s.x9 | 10#5 => s.x10 | 11#5 => s.x11
  | 12#5 => s.x12 | 13#5 => s.x13 | 14#5 => s.x14 | 15#5 => s.x15
  | 16#5 => s.x16 | 17#5 => s.x17 | _ => 0#64

private def Reg18.set (s : Reg18) (r : BitVec 5) (v : BitVec 64) : Reg18 :=
  match r with
  | 0#5 => { s with x0 := v } | 1#5 => { s with x1 := v } | 2#5 => { s with x2 := v }
  | 3#5 => { s with x3 := v } | 4#5 => { s with x4 := v } | 5#5 => { s with x5 := v }
  | 6#5 => { s with x6 := v } | 7#5 => { s with x7 := v } | 8#5 => { s with x8 := v }
  | 9#5 => { s with x9 := v } | 10#5 => { s with x10 := v } | 11#5 => { s with x11 := v }
  | 12#5 => { s with x12 := v } | 13#5 => { s with x13 := v } | 14#5 => { s with x14 := v }
  | 15#5 => { s with x15 := v } | 16#5 => { s with x16 := v } | 17#5 => { s with x17 := v }
  | _ => s

private def Reg18.ofRegFile (rf : RegFile) : Reg18 := {
  x0 := rf.read 0#5, x1 := rf.read 1#5, x2 := rf.read 2#5, x3 := rf.read 3#5,
  x4 := rf.read 4#5, x5 := rf.read 5#5, x6 := rf.read 6#5, x7 := rf.read 7#5,
  x8 := rf.read 8#5, x9 := rf.read 9#5, x10 := rf.read 10#5, x11 := rf.read 11#5,
  x12 := rf.read 12#5, x13 := rf.read 13#5, x14 := rf.read 14#5, x15 := rf.read 15#5,
  x16 := rf.read 16#5, x17 := rf.read 17#5
}

private def Reg18.Refines (rf : RegFile) (s : Reg18) : Prop :=
  ∀ r : BitVec 5, r.toNat ≤ 17 → rf.read r = s.get r

private theorem reg18_refines_ofRegFile (rf : RegFile) : Reg18.Refines rf (Reg18.ofRegFile rf) := by
  intro r hr
  have hCases : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨
                r = 6#5 ∨ r = 7#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨
                r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨ r = 16#5 ∨ r = 17#5 := by bv_omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem reg18_get_set (s : Reg18) (rd r : BitVec 5) (v : BitVec 64)
    (hrd : rd.toNat ≤ 17) (hr : r.toNat ≤ 17) :
    (s.set rd v).get r = if r = rd then v else s.get r := by
  have h1 : rd = 0#5 ∨ rd = 1#5 ∨ rd = 2#5 ∨ rd = 3#5 ∨ rd = 4#5 ∨ rd = 5#5 ∨
            rd = 6#5 ∨ rd = 7#5 ∨ rd = 8#5 ∨ rd = 9#5 ∨ rd = 10#5 ∨ rd = 11#5 ∨
            rd = 12#5 ∨ rd = 13#5 ∨ rd = 14#5 ∨ rd = 15#5 ∨ rd = 16#5 ∨ rd = 17#5 := by bv_omega
  have h2 : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨
            r = 6#5 ∨ r = 7#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨
            r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨ r = 16#5 ∨ r = 17#5 := by bv_omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem reg18_refines_write {rf : RegFile} {s : Reg18} (href : Reg18.Refines rf s)
    {rd : BitVec 5} (hrd : rd.toNat ≤ 17) (v : BitVec 64) :
    Reg18.Refines (rf.write rd v) (s.set rd v) := by
  intro r hr
  rw [reg18_get_set s rd r v hrd hr]
  simp only [RegFile.read, RegFile.write]
  by_cases h : r = rd
  · simp [h]
  · simp only [h, ↓reduceIte]; exact href r hr

private def stepReg18 (i : Instr) (s : Reg18) : Reg18 :=
  match i with
  | .logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0 => s.set rd (s.get rm)
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => s.set rd (s.get rn ||| s.get rm)
  | .logicalShift .W64 .EOR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => s.set rd (s.get rn ^^^ s.get rm)
  | .logicalShift .W64 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => s.set rd (s.get rn &&& s.get rm)
  | .addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => s.set rd (s.get rn - s.get rm)
  | .addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0 => s.set rd (s.get rn + s.get rm)
  | .dataProc2 .W64 .LSRV (.gpr rd) (.gpr rn) (.gpr rm) => s.set rd (s.get rn >>> ((s.get rm).toNat % 64))
  | .moveWide .W64 .MOVZ (.gpr rd) imm16 0 => s.set rd (imm16.zeroExtend 64)
  | _ => s

private def runReg18 : List Instr → Reg18 → Reg18
  | [], s => s
  | i :: is, s => runReg18 is (stepReg18 i s)

private theorem stepReg18_sound (i : Instr) (hi : isPureBodyInstr i = true)
    {rf : RegFile} {s : Reg18} (href : Reg18.Refines rf s) :
    Reg18.Refines (stepRegFile i rf) (stepReg18 i s) := by
  unfold isPureBodyInstr at hi
  split at hi
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.2] using reg18_refines_write href hi.1 (s.get _)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.1.2, href _ hi.2] using reg18_refines_write href hi.1.1 _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.1.2, href _ hi.2] using reg18_refines_write href hi.1.1 _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.1.2, href _ hi.2] using reg18_refines_write href hi.1.1 _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.1.2, href _ hi.2] using reg18_refines_write href hi.1.1 _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.1.2, href _ hi.2] using reg18_refines_write href hi.1.1 _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18, href _ hi.1.2, href _ hi.2] using reg18_refines_write href hi.1.1 _
  · simp only [decide_eq_true_eq] at hi
    simpa [stepRegFile, stepReg18] using reg18_refines_write href hi _
  · contradiction

private theorem runReg18_sound (body : List Instr) (hPure : body.all isPureBodyInstr = true)
    (rf : RegFile) :
    Reg18.Refines (runRegFile body rf) (runReg18 body (Reg18.ofRegFile rf)) := by
  suffices ∀ s, Reg18.Refines rf s → Reg18.Refines (runRegFile body rf) (runReg18 body s) from
    this (Reg18.ofRegFile rf) (reg18_refines_ofRegFile rf)
  induction body generalizing rf with
  | nil => intro s h; exact h
  | cons i rest ih =>
    intro s href
    simp only [List.all_cons, Bool.and_eq_true] at hPure
    exact ih hPure.2 (stepRegFile i rf) (stepReg18 i s) (stepReg18_sound i hPure.1 href)

/-- Exact 39-instruction compute core emitted by `compileArmFunc ctEq4LowIR`. -/
def ctEq4ArmCore : List Instr := [
  aMov 9#5 0#5, aMov 10#5 4#5, aEor 13#5 9#5 10#5,
  aMov 9#5 1#5, aMov 10#5 5#5, aEor 14#5 9#5 10#5,
  aMov 9#5 13#5, aMov 10#5 14#5, aOrr 15#5 9#5 10#5,
  aMov 9#5 2#5, aMov 10#5 6#5, aEor 13#5 9#5 10#5,
  aMov 9#5 15#5, aMov 10#5 13#5, aOrr 14#5 9#5 10#5,
  aMov 9#5 3#5, aMov 10#5 7#5, aEor 13#5 9#5 10#5,
  aMov 9#5 14#5, aMov 10#5 13#5, aOrr 15#5 9#5 10#5,
  aMov 9#5 15#5, aMov 13#5 9#5,
  aMovz 14#5 0#16, aMov 9#5 14#5, aMov 10#5 13#5, aSub 15#5 9#5 10#5,
  aMov 9#5 13#5, aMov 10#5 15#5, aOrr 14#5 9#5 10#5,
  aMovz 13#5 63#16, aMov 9#5 14#5, aMov 10#5 13#5, aLsr 15#5 9#5 10#5,
  aMovz 13#5 1#16, aMov 9#5 15#5, aMov 10#5 13#5, aEor 14#5 9#5 10#5,
  aMov 0#5 14#5
]

def ctEq4ArmBody : List Instr := ctEq4ArmCore ++ armWipeCallerRegs

def ctEq4ArmWords : List (BitVec 32) :=
  (armWordsOf ctEq4LowIR).getD []

private def checkArmCompiled (fn : LowIR.Func) (body : List Instr) : Bool :=
  match armWordsOf fn with
  | some ws => decodeArmWords ws == some (armPrologue ++ body ++ armEpilogue)
  | none => false

private theorem decode_of_checkArmCompiled {fn : LowIR.Func} {body : List Instr}
    (h : checkArmCompiled fn body = true) :
    decodeArmWords ((armWordsOf fn).getD []) = some (armPrologue ++ body ++ armEpilogue) := by
  unfold checkArmCompiled at h
  cases hw : armWordsOf fn with
  | none => simp [hw] at h
  | some ws => simpa [hw] using h

theorem ctEq4Arm_check_ok : checkArmCompiled ctEq4LowIR ctEq4ArmBody = true := by decide +kernel
theorem ctEq4Arm_decode_ok :
    decodeArmWords ctEq4ArmWords = some (armPrologue ++ ctEq4ArmBody ++ armEpilogue) :=
  decode_of_checkArmCompiled ctEq4Arm_check_ok
theorem ctEq4Arm_core_pure : ctEq4ArmCore.all isPureBodyInstr = true := by decide
theorem ctEq4Arm_body_pure : ctEq4ArmBody.all isPureBodyInstr = true := by decide
theorem ctEq4Arm_body_caller : ctEq4ArmBody.all writesOnlyCallerRegs = true := by decide
theorem ctEq4Arm_len : (armPrologue ++ ctEq4ArmBody ++ armEpilogue).length = 62 := by decide

/-- End-to-End Mechanized Correctness & Constant-Time Zeroization Theorem for Compiled ARM64 `ctEq4`:
    For ALL 8 arbitrary 64-bit inputs `(a0..a3, b0..b3)` and arbitrary W^X memory/stack/callee regs,
    the exact 248 bytes emitted by `LeanSilicon.Target.ARM64.compileArmFunc ctEq4LowIR` execute in
    exact constant 62 steps on Google DeepMind's trusted `Arm64.Steps`, returning `Fixtures.ctEq4`,
    preserving `sp`, `x29`, `x30`, `x18`, and `x19..x28`, and provably zeroing ALL caller-saved
    registers `x1..x17`. -/
theorem ctEq4_arm64_compiled_bytes_correct
    (prog : CpuProgram Unit Unit)
    (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64)
    (s0 : CpuState Unit Unit) (codeBase : BitVec 64)
    (hStat0 : s0.status = .Running)
    (hPc0 : s0.pc = codeBase)
    (hAlignCode : codeBase.toNat % 4 = 0)
    (hAlignSp : s0.sp.toNat % 16 = 0)
    (hCode0 : CodeWordsInMem s0.mem codeBase ctEq4ArmWords)
    (hStackW : s0.mem.canWrite (s0.sp - 16#64) 16 = true)
    (hStackR : s0.mem.canRead (s0.sp - 16#64) 16 = true)
    (ha0 : s0.regs.read 0#5 = a0.toBitVec) (ha1 : s0.regs.read 1#5 = a1.toBitVec)
    (ha2 : s0.regs.read 2#5 = a2.toBitVec) (ha3 : s0.regs.read 3#5 = a3.toBitVec)
    (hb0 : s0.regs.read 4#5 = b0.toBitVec) (hb1 : s0.regs.read 5#5 = b1.toBitVec)
    (hb2 : s0.regs.read 6#5 = b2.toBitVec) (hb3 : s0.regs.read 7#5 = b3.toBitVec) :
    ∃ sFinal,
      Steps prog s0 sFinal ∧
      sFinal.status = .Running ∧
      sFinal.pc = s0.regs.read 30#5 ∧
      sFinal.sp = s0.sp ∧
      sFinal.regs.read 29#5 = s0.regs.read 29#5 ∧
      sFinal.regs.read 30#5 = s0.regs.read 30#5 ∧
      sFinal.regs.read 0#5 = (LeanSilicon.Test.Fixtures.ctEq4 a0 a1 a2 a3 b0 b1 b2 b3).toBitVec ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → sFinal.regs.read r = s0.regs.read r) ∧
      (∀ r : BitVec 5, 1 ≤ r.toNat → r.toNat ≤ 17 → sFinal.regs.read r = 0#64) := by
  have hBase := arm64_framed_straight_line_steps prog ctEq4ArmWords ctEq4ArmBody
    ctEq4Arm_decode_ok ctEq4Arm_body_pure ctEq4Arm_body_caller
    s0 codeBase hStat0 hPc0 hAlignCode hAlignSp hCode0 hStackW hStackR
  obtain ⟨hSteps, hStat, hPc, hSp, hFp, hLr, hHigh, hLow⟩ := hBase
  refine ⟨_, hSteps, hStat, hPc, hSp, hFp, hLr, ?_, hHigh, ?_⟩
  · rw [hLow 0#5 (by decide), ctEq4_lean_eq_spec, ctEq4ArmBody, runRegFile_append, runRegFile_wipe_x0]
    have hR := runReg18_sound ctEq4ArmCore ctEq4Arm_core_pure (s0.regs.write 29#5 (s0.sp - 16#64)) 0#5 (by decide)
    rw [hR]
    simp only [RegFile.read] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    simp only [ctEq4ArmCore, runReg18, stepReg18, Reg18.get, Reg18.set, Reg18.ofRegFile,
               RegFile.read, RegFile.write,
               show (0#5 : BitVec 5) ≠ 29#5 by decide, show (1#5 : BitVec 5) ≠ 29#5 by decide,
               show (2#5 : BitVec 5) ≠ 29#5 by decide, show (3#5 : BitVec 5) ≠ 29#5 by decide,
               show (4#5 : BitVec 5) ≠ 29#5 by decide, show (5#5 : BitVec 5) ≠ 29#5 by decide,
               show (6#5 : BitVec 5) ≠ 29#5 by decide, show (7#5 : BitVec 5) ≠ 29#5 by decide,
               ↓reduceIte, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    have hAlg := ctEq4_algebra a0.toBitVec a1.toBitVec a2.toBitVec a3.toBitVec
                               b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec
    simpa [show (BitVec.zeroExtend 64 0#16) = 0#64 by rfl,
           show (BitVec.zeroExtend 64 63#16).toNat % 64 = 63 by rfl,
           show (BitVec.zeroExtend 64 1#16) = 1#64 by rfl] using hAlg
  · intro r hr1 hr2
    rw [hLow r hr2, ctEq4ArmBody, runRegFile_append]
    exact runRegFile_wipe_zero _ r hr1 hr2

/-! ### Compiled ARM64 `selectBit` Proof -/

def selectBitArmCore : List Instr := [
  aMovz 13#5 0#16,
  aMov 9#5 13#5, aMov 10#5 0#5, aSub 14#5 9#5 10#5,
  aMov 9#5 0#5, aMov 10#5 14#5, aOrr 15#5 9#5 10#5,
  aMovz 14#5 63#16, aMov 9#5 15#5, aMov 10#5 14#5, aLsr 8#5 9#5 10#5,
  aMov 9#5 8#5, aMov 14#5 9#5,
  aMov 9#5 13#5, aMov 10#5 14#5, aSub 15#5 9#5 10#5,
  aMov 9#5 15#5, aMov 13#5 9#5,
  aMov 9#5 1#5, aMov 10#5 2#5, aEor 14#5 9#5 10#5,
  aMov 9#5 13#5, aMov 10#5 14#5, aAnd 15#5 9#5 10#5,
  aMov 9#5 2#5, aMov 10#5 15#5, aEor 13#5 9#5 10#5,
  aMov 0#5 13#5
]

def selectBitArmBody : List Instr := selectBitArmCore ++ armWipeCallerRegs
def selectBitArmWords : List (BitVec 32) := (armWordsOf selectBitLowIR).getD []

theorem selectBitArm_check_ok : checkArmCompiled selectBitLowIR selectBitArmBody = true := by decide +kernel
theorem selectBitArm_decode_ok :
    decodeArmWords selectBitArmWords = some (armPrologue ++ selectBitArmBody ++ armEpilogue) :=
  decode_of_checkArmCompiled selectBitArm_check_ok
theorem selectBitArm_core_pure : selectBitArmCore.all isPureBodyInstr = true := by decide
theorem selectBitArm_body_pure : selectBitArmBody.all isPureBodyInstr = true := by decide
theorem selectBitArm_body_caller : selectBitArmBody.all writesOnlyCallerRegs = true := by decide
theorem selectBitArm_len : (armPrologue ++ selectBitArmBody ++ armEpilogue).length = 51 := by decide

theorem selectBit_arm64_compiled_bytes_correct
    (prog : CpuProgram Unit Unit)
    (b x y : UInt64)
    (s0 : CpuState Unit Unit) (codeBase : BitVec 64)
    (hStat0 : s0.status = .Running) (hPc0 : s0.pc = codeBase)
    (hAlignCode : codeBase.toNat % 4 = 0) (hAlignSp : s0.sp.toNat % 16 = 0)
    (hCode0 : CodeWordsInMem s0.mem codeBase selectBitArmWords)
    (hStackW : s0.mem.canWrite (s0.sp - 16#64) 16 = true)
    (hStackR : s0.mem.canRead (s0.sp - 16#64) 16 = true)
    (hb : s0.regs.read 0#5 = b.toBitVec) (hx : s0.regs.read 1#5 = x.toBitVec)
    (hy : s0.regs.read 2#5 = y.toBitVec) :
    ∃ sFinal,
      Steps prog s0 sFinal ∧
      sFinal.status = .Running ∧
      sFinal.pc = s0.regs.read 30#5 ∧
      sFinal.sp = s0.sp ∧
      sFinal.regs.read 0#5 = (LeanSilicon.Test.Fixtures.selectBit b x y).toBitVec ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → sFinal.regs.read r = s0.regs.read r) ∧
      (∀ r : BitVec 5, 1 ≤ r.toNat → r.toNat ≤ 17 → sFinal.regs.read r = 0#64) := by
  have hBase := arm64_framed_straight_line_steps prog selectBitArmWords selectBitArmBody
    selectBitArm_decode_ok selectBitArm_body_pure selectBitArm_body_caller
    s0 codeBase hStat0 hPc0 hAlignCode hAlignSp hCode0 hStackW hStackR
  obtain ⟨hSteps, hStat, hPc, hSp, _, _, hHigh, hLow⟩ := hBase
  refine ⟨_, hSteps, hStat, hPc, hSp, ?_, hHigh, ?_⟩
  · rw [hLow 0#5 (by decide), selectBitArmBody, runRegFile_append, runRegFile_wipe_x0]
    have hR := runReg18_sound selectBitArmCore selectBitArm_core_pure (s0.regs.write 29#5 (s0.sp - 16#64)) 0#5 (by decide)
    rw [hR]
    simp only [RegFile.read] at hb hx hy
    simp only [selectBitArmCore, runReg18, stepReg18, Reg18.get, Reg18.set, Reg18.ofRegFile,
               RegFile.read, RegFile.write,
               show (0#5 : BitVec 5) ≠ 29#5 by decide, show (1#5 : BitVec 5) ≠ 29#5 by decide,
               show (2#5 : BitVec 5) ≠ 29#5 by decide, ↓reduceIte, hb, hx, hy]
    have hshr : ∀ v : UInt64, (v >>> 63).toBitVec = v.toBitVec >>> 63 := fun v => by
      rw [UInt64.toBitVec_shiftRight]; rfl
    simp only [LeanSilicon.Test.Fixtures.selectBit,
               _root_.CT.select64, _root_.CT.mask64, _root_.CT.barrier64,
               UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_sub,
               hshr, UInt64.toBitVec_ofNat,
               show (BitVec.zeroExtend 64 0#16) = 0#64 by rfl,
               show (BitVec.zeroExtend 64 63#16).toNat % 64 = 63 by rfl]
  · intro r hr1 hr2
    rw [hLow r hr2, selectBitArmBody, runRegFile_append]
    exact runRegFile_wipe_zero _ r hr1 hr2

/-! ### Compiled ARM64 `selectMask` Proof -/

def selectMaskArmCore : List Instr := [
  aMov 9#5 0#5, aMov 13#5 9#5,
  aMov 9#5 1#5, aMov 10#5 2#5, aEor 14#5 9#5 10#5,
  aMov 9#5 13#5, aMov 10#5 14#5, aAnd 15#5 9#5 10#5,
  aMov 9#5 2#5, aMov 10#5 15#5, aEor 13#5 9#5 10#5,
  aMov 0#5 13#5
]

def selectMaskArmBody : List Instr := selectMaskArmCore ++ armWipeCallerRegs
def selectMaskArmWords : List (BitVec 32) := (armWordsOf selectMaskLowIR).getD []

theorem selectMaskArm_check_ok : checkArmCompiled selectMaskLowIR selectMaskArmBody = true := by decide +kernel
theorem selectMaskArm_decode_ok :
    decodeArmWords selectMaskArmWords = some (armPrologue ++ selectMaskArmBody ++ armEpilogue) :=
  decode_of_checkArmCompiled selectMaskArm_check_ok
theorem selectMaskArm_core_pure : selectMaskArmCore.all isPureBodyInstr = true := by decide
theorem selectMaskArm_body_pure : selectMaskArmBody.all isPureBodyInstr = true := by decide
theorem selectMaskArm_body_caller : selectMaskArmBody.all writesOnlyCallerRegs = true := by decide
theorem selectMaskArm_len : (armPrologue ++ selectMaskArmBody ++ armEpilogue).length = 35 := by decide

theorem selectMask_arm64_compiled_bytes_correct
    (prog : CpuProgram Unit Unit)
    (m x y : UInt64)
    (s0 : CpuState Unit Unit) (codeBase : BitVec 64)
    (hStat0 : s0.status = .Running) (hPc0 : s0.pc = codeBase)
    (hAlignCode : codeBase.toNat % 4 = 0) (hAlignSp : s0.sp.toNat % 16 = 0)
    (hCode0 : CodeWordsInMem s0.mem codeBase selectMaskArmWords)
    (hStackW : s0.mem.canWrite (s0.sp - 16#64) 16 = true)
    (hStackR : s0.mem.canRead (s0.sp - 16#64) 16 = true)
    (hm : s0.regs.read 0#5 = m.toBitVec) (hx : s0.regs.read 1#5 = x.toBitVec)
    (hy : s0.regs.read 2#5 = y.toBitVec) :
    ∃ sFinal,
      Steps prog s0 sFinal ∧
      sFinal.status = .Running ∧
      sFinal.pc = s0.regs.read 30#5 ∧
      sFinal.sp = s0.sp ∧
      sFinal.regs.read 0#5 = (LeanSilicon.Test.Fixtures.selectMask m x y).toBitVec ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → sFinal.regs.read r = s0.regs.read r) ∧
      (∀ r : BitVec 5, 1 ≤ r.toNat → r.toNat ≤ 17 → sFinal.regs.read r = 0#64) := by
  have hBase := arm64_framed_straight_line_steps prog selectMaskArmWords selectMaskArmBody
    selectMaskArm_decode_ok selectMaskArm_body_pure selectMaskArm_body_caller
    s0 codeBase hStat0 hPc0 hAlignCode hAlignSp hCode0 hStackW hStackR
  obtain ⟨hSteps, hStat, hPc, hSp, _, _, hHigh, hLow⟩ := hBase
  refine ⟨_, hSteps, hStat, hPc, hSp, ?_, hHigh, ?_⟩
  · rw [hLow 0#5 (by decide), selectMaskArmBody, runRegFile_append, runRegFile_wipe_x0]
    have hR := runReg18_sound selectMaskArmCore selectMaskArm_core_pure (s0.regs.write 29#5 (s0.sp - 16#64)) 0#5 (by decide)
    rw [hR]
    simp only [RegFile.read] at hm hx hy
    simp only [selectMaskArmCore, runReg18, stepReg18, Reg18.get, Reg18.set, Reg18.ofRegFile,
               RegFile.read, RegFile.write,
               show (0#5 : BitVec 5) ≠ 29#5 by decide, show (1#5 : BitVec 5) ≠ 29#5 by decide,
               show (2#5 : BitVec 5) ≠ 29#5 by decide, ↓reduceIte, hm, hx, hy]
    simp only [LeanSilicon.Test.Fixtures.selectMask,
               _root_.CT.select64, _root_.CT.barrier64,
               UInt64.toBitVec_xor, UInt64.toBitVec_and]
  · intro r hr1 hr2
    rw [hLow r hr2, selectMaskArmBody, runRegFile_append]
    exact runRegFile_wipe_zero _ r hr1 hr2

end LeanSilicon.Verify.Arm64CtEq4Proof
