#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Link lean-silicon emitted ARM64 Mach-O .o files directly against the real host Lean 4
# runtime (`libleanshared.dylib`) and execute natively on Apple Silicon.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/build/macos-arm64"
mkdir -p "$OUT"

LEAN_SYSROOT="$(cd "$ROOT" && lake env lean --print-prefix)"
LEAN_LIB="$LEAN_SYSROOT/lib/lean"
[[ -f "$LEAN_LIB/libleanshared.dylib" ]] || {
  echo "run-macos-arm64-test.sh: libleanshared.dylib not found in $LEAN_LIB" >&2
  exit 2
}

# Default (LSE) objects, then the same modules built with --march armv8.0-a (LDAXR/STLXR loops).
for sfx in "" _v80; do
  cc -O2 -Wall -Wextra -Werror \
    "$ROOT/test-macos/main.c" \
    "$ROOT/build/lean_silicon_demo_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_boxed_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_float_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_bytearray_le_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_stack_audit_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_zerocopy_prod_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_zerocopy_cons_arm64$sfx.o" \
    "$ROOT/build/lean_silicon_zerocopy_boxed_arm64$sfx.o" \
    -L"$LEAN_LIB" -lleanshared -Wl,-rpath,"$LEAN_LIB" \
    -o "$OUT/silicon-macos-test$sfx"

  "$OUT/silicon-macos-test$sfx"
done
