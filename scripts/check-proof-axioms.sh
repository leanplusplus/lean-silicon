#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# CI gate for the 9 mechanized machine-code equivalence theorems (lean-silicon#4):
#   1. LeanSilicon.Verify.CtEq4Proof.ctEq4_compiled_bytes_correct          (x86-64 Rattle)
#   2. LeanSilicon.Verify.Arm64CtEq4Proof.ctEq4_arm64_compiled_bytes_correct   (ARM64 DeepMind)
#   3. LeanSilicon.Verify.Arm64CtEq4Proof.selectBit_arm64_compiled_bytes_correct (ARM64 DeepMind)
#   4. LeanSilicon.Verify.Arm64CtEq4Proof.selectMask_arm64_compiled_bytes_correct (ARM64 DeepMind)
#   5-9. LeanSilicon.Verify.Arm64ExclAtomicsProof: the ARMv8.0-A LDAXR/STLXR loops equal
#        LDADDAL/SWPAL for every finite STLXR failure schedule (exclRmw32_reaches,
#        exclRmw32_equiv_lse), and compileArmFunc emits those loops (compiled_*_has_loop)
#
# Verifies:
#   - All proof modules compile cleanly under `lake build`
#   - All 9 symbols are genuine kernel `theorem`s (not axioms/defs)
#   - Their transitive axiom dependencies are a subset of the 3 standard Lean axioms
#     {propext, Classical.choice, Quot.sound} (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms)
#   - Negative control: confirms the same checker rejects a planted custom axiom and `sorry`.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== [PROOF-GATE 1/3] Building CtEq4Proof, Arm64CtEq4Proof and Arm64ExclAtomicsProof ==="
lake build LeanSilicon.Verify.CtEq4Proof LeanSilicon.Verify.Arm64CtEq4Proof \
  LeanSilicon.Verify.Arm64ExclAtomicsProof

echo "=== [PROOF-GATE 2/3] Auditing axioms of all 9 machine-code equivalence theorems ==="
lake env lean --stdin <<'EOF'
import Lean
import LeanSilicon.Verify.CtEq4Proof
import LeanSilicon.Verify.Arm64CtEq4Proof
import LeanSilicon.Verify.Arm64ExclAtomicsProof

open Lean

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def auditTheorem (nm : Name) : CoreM Unit := do
  let env ← getEnv
  match env.find? nm with
  | some (.thmInfo _) => pure ()
  | some _ => throwError "FAIL: {nm} exists but is not a theorem"
  | none => throwError "FAIL: theorem {nm} not found in environment"
  let axioms ← Lean.collectAxioms nm
  let bad := axioms.filter fun ax => !allowedAxioms.contains ax
  if !bad.isEmpty then
    throwError "FAIL: {nm} depends on disallowed axiom(s): {bad} (all axioms: {axioms})"
  IO.println s!"  [OK] {nm}: axioms = {axioms.toList}"

#eval show CoreM Unit from do
  let targets : Array Name := #[
    ``LeanSilicon.Verify.CtEq4Proof.ctEq4_compiled_bytes_correct,
    ``LeanSilicon.Verify.Arm64CtEq4Proof.ctEq4_arm64_compiled_bytes_correct,
    ``LeanSilicon.Verify.Arm64CtEq4Proof.selectBit_arm64_compiled_bytes_correct,
    ``LeanSilicon.Verify.Arm64CtEq4Proof.selectMask_arm64_compiled_bytes_correct,
    ``LeanSilicon.Verify.Arm64ExclAtomicsProof.exclRmw32_reaches,
    ``LeanSilicon.Verify.Arm64ExclAtomicsProof.exclRmw32_equiv_lse,
    ``LeanSilicon.Verify.Arm64ExclAtomicsProof.compiled_atomicFetchAdd32_has_loop,
    ``LeanSilicon.Verify.Arm64ExclAtomicsProof.compiled_atomicSub32_has_loop,
    ``LeanSilicon.Verify.Arm64ExclAtomicsProof.compiled_atomicXchg32_has_loop
  ]
  for nm in targets do
    auditTheorem nm
  IO.println s!"  Verified {targets.size}/9 theorems: standard axioms only (0 sorry, 0 native_decide, 0 custom axioms)."

#print axioms LeanSilicon.Verify.CtEq4Proof.ctEq4_compiled_bytes_correct
#print axioms LeanSilicon.Verify.Arm64CtEq4Proof.ctEq4_arm64_compiled_bytes_correct
#print axioms LeanSilicon.Verify.Arm64CtEq4Proof.selectBit_arm64_compiled_bytes_correct
#print axioms LeanSilicon.Verify.Arm64CtEq4Proof.selectMask_arm64_compiled_bytes_correct
#print axioms LeanSilicon.Verify.Arm64ExclAtomicsProof.exclRmw32_reaches
#print axioms LeanSilicon.Verify.Arm64ExclAtomicsProof.exclRmw32_equiv_lse
#print axioms LeanSilicon.Verify.Arm64ExclAtomicsProof.compiled_atomicFetchAdd32_has_loop
#print axioms LeanSilicon.Verify.Arm64ExclAtomicsProof.compiled_atomicSub32_has_loop
#print axioms LeanSilicon.Verify.Arm64ExclAtomicsProof.compiled_atomicXchg32_has_loop
EOF

echo "=== [PROOF-GATE 3/3] Negative control: planted custom axiom & sorry must FAIL ==="
TMP_ERR="$(mktemp)"
trap 'rm -f "$TMP_ERR"' EXIT

if lake env lean --stdin >"$TMP_ERR" 2>&1 <<'EOF'
import Lean
open Lean

axiom planted_custom_axiom : True
theorem planted_bad_thm : True := planted_custom_axiom

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let axioms ← Lean.collectAxioms ``planted_bad_thm
  let bad := axioms.filter fun ax => !allowedAxioms.contains ax
  if !bad.isEmpty then
    throwError "REJECTED_PLANTED_AXIOM: {bad}"
EOF
then
  echo "ERROR: negative control FAILED — planted custom axiom was NOT rejected!" >&2
  cat "$TMP_ERR" >&2
  exit 1
fi
if ! grep -q "REJECTED_PLANTED_AXIOM" "$TMP_ERR"; then
  echo "ERROR: negative control exited non-zero for unexpected reason:" >&2
  cat "$TMP_ERR" >&2
  exit 1
fi
echo "  [OK] negative control rejected planted_custom_axiom as expected"

if lake env lean --stdin >"$TMP_ERR" 2>&1 <<'EOF'
import Lean
open Lean

theorem planted_sorry_thm : True := by sorry

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let axioms ← Lean.collectAxioms ``planted_sorry_thm
  let bad := axioms.filter fun ax => !allowedAxioms.contains ax
  if !bad.isEmpty then
    throwError "REJECTED_SORRY_AXIOM: {bad}"
EOF
then
  echo "ERROR: negative control FAILED — planted sorryAx was NOT rejected!" >&2
  cat "$TMP_ERR" >&2
  exit 1
fi
if ! grep -q "REJECTED_SORRY_AXIOM" "$TMP_ERR"; then
  echo "ERROR: negative control exited non-zero for unexpected reason:" >&2
  cat "$TMP_ERR" >&2
  exit 1
fi
echo "  [OK] negative control rejected sorryAx as expected"

echo "=== ALL 9 MACHINE-CODE EQUIVALENCE PROOF AXIOM GATES PASSED ==="
