#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Runs test-litmus/ under Arm's AArch64 memory model: the ARMv8.0-A loops from
# LeanSilicon/Target/ARM64/March.lean must allow the same outcomes as LDADDAL/SWPAL.
# Needs herd7 (`opam install herdtools7`), so CI does not run it.
# herd7 explores a bounded number of retries (UNROLL), so a pass is evidence, not a proof.
set -euo pipefail

cd "$(dirname "$0")/../test-litmus"
command -v herd7 >/dev/null || { echo "run-litmus-test.sh: herd7 not found" >&2; exit 2; }
UNROLL="${UNROLL:-3}"
fail=0

check() {
  local out got
  out="$(herd7 -unroll "$UNROLL" "$1.litmus" 2>&1)" || true
  got="$(awk '$1 == "Observation" { print $3 }' <<<"$out")"
  if [[ "$got" == "$2" ]]; then
    echo "  [OK] $1: $got"
  else
    echo "  [FAIL] $1: expected $2, got '${got:-no result}'"; fail=1
  fi
  STATES="$(grep -E '^([0-9]+:X[0-9]+|\[[a-z]+\])=' <<<"$out" || true)"
}

# A loop and its LSE counterpart must also reach the same set of final states.
pair() {
  local loop
  check "$1-loop" "$2"; loop="$STATES"
  check "$1-lse" "$2"
  [[ "$loop" == "$STATES" ]] || { echo "  [FAIL] $1: loop and LSE final states differ"; fail=1; }
}

pair add Always
pair swp Always
pair MP Never
pair SB Never
pair SBrmw Never
check SB-loop-nodmb Sometimes
check add-plain Sometimes

[[ $fail == 0 ]] || exit 1
echo "=== LITMUS TESTS PASSED (unroll $UNROLL) ==="
