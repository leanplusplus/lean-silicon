#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# End-to-end @[secret] native emission & lean-bincheck audit gate (lean-silicon#3):
#   1. Compiles a real Lean 4 @[secret] module (barriers, caller-saved reg wipes, stack-slot
#      wipes, heap @* ctor wipes, @pub branches, @[secret scrub] -> lean_scrub_stack) to
#      x86-64 ELF64 + .secret.json manifest and audits the linked ELF64 with `lean-bincheck --strict`.
#   2. Compiles the SAME module to ARM64 Mach-O + .secret.json manifest, links natively against
#      `libleanshared.dylib`, executes every @[secret] function on Apple Silicon, verifies
#      `lean_scrub_stack` call emission, and audits the linked Mach-O binary with `lean-bincheck --strict`.
#   3. Negative controls:
#      a. `lean-silicon compile-file` REJECTS a leaky @[secret] branch at compile time.
#      b. `lean-bincheck --strict` REJECTS a leaky branch compiled to x86-64 ELF64.
#      c. `lean-bincheck --strict` REJECTS a leaky branch compiled to ARM64 Mach-O.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

LS="$ROOT/.lake/build/bin/lean-silicon"
[[ -x "$LS" ]] || { echo "run-secret-e2e-test.sh: build lean-silicon first (missing $LS)" >&2; exit 2; }

SYSROOT="$(lake env lean --print-prefix)"
BINCHECK="${LEAN_BINCHECK:-$SYSROOT/bin/lean-bincheck}"
[[ -x "$BINCHECK" ]] || {
  echo "run-secret-e2e-test.sh: lean-bincheck not found at $BINCHECK (set LEAN_BINCHECK=...)" >&2
  exit 1
}

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

# Locate ld.lld (or symlink to toolchain ld64.lld for ELF64 linking on macOS)
LD_LLD="${LD_LLD:-}"
if [[ -z "$LD_LLD" ]]; then
  if command -v ld.lld >/dev/null 2>&1; then
    LD_LLD="$(command -v ld.lld)"
  else
    for cand in \
      "$SYSROOT/bin/ld64.lld" \
      "$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/ld64.lld" \
      "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/ld64.lld" \
      "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/ld64.lld" \
      /opt/homebrew/opt/lld/bin/ld.lld \
      /opt/homebrew/opt/llvm/bin/ld.lld; do
      if [[ -x "$cand" ]]; then
        ln -sf "$cand" "$TMP/ld.lld"
        LD_LLD="$TMP/ld.lld"
        break
      fi
    done
  fi
fi
[[ -n "$LD_LLD" && -x "$LD_LLD" ]] || {
  echo "run-secret-e2e-test.sh: ld.lld / ld64.lld not found (set LD_LLD=...)" >&2
  exit 1
}

echo "Using lean-bincheck: $BINCHECK"
echo "Using ld.lld:        $LD_LLD"

cat > "$TMP/SecretE2E.lean" <<'EOF'
import Init.Data.CT

namespace SecretE2E

@[secret]
structure Fe where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

def feC : UInt64 := 0x1000003D1

@[inline, secret]
def carryOf (a b s : UInt64) : UInt64 :=
  ((a &&& b) ||| ((a ||| b) &&& ~~~s)) >>> 63

@[export silo_ct_eq4, noinline, secret]
def ctEq4 (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : UInt64 :=
  CT.isZero64 ((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3))

@[export silo_select_bit, noinline, secret]
def selectBit (bit x y : UInt64) : UInt64 :=
  CT.select64 (CT.mask64 bit) x y

@[noinline, secret]
def feAddInPlace (a : @& Fe) (b : @* Fe) : @* Fe :=
  let s0 := a.a0 + b.a0
  let k0 := carryOf a.a0 b.a0 s0
  let s1 := a.a1 + b.a1 + k0
  let k1 := carryOf a.a1 b.a1 s1
  let s2 := a.a2 + b.a2 + k1
  let k2 := carryOf a.a2 b.a2 s2
  let s3 := a.a3 + b.a3 + k2
  let k3 := carryOf a.a3 b.a3 s3
  let m1 := CT.mask64 k3
  let r0 := s0 + (feC &&& m1)
  let c0 := carryOf s0 (feC &&& m1) r0
  let r1 := s1 + c0
  let c1 := carryOf s1 0 r1
  let r2 := s2 + c1
  let c2 := carryOf s2 0 r2
  let r3 := s3 + c2
  ⟨r0, r1, r2, r3⟩

@[noinline, secret]
def feCtEq (a b : @& Fe) : Bool :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  let z := declassify% "eq" (CT.isZero64 d)
  z == 1

@[export silo_fe_consume_wipe, noinline, secret]
def feConsumeWipe (x : @* Fe) : UInt64 :=
  declassify% "sum" (x.a0 + x.a1 + x.a2 + x.a3)

@[export silo_pub_mix_wipe, noinline, secret]
def pubMixWipe (pubFlag : @pub Bool) (pubMask : @pub UInt64) (x : @* Fe) : UInt64 :=
  let v := if pubFlag then x.a0 ^^^ pubMask else x.a1 ^^^ pubMask
  declassify% "res" v

@[export silo_fe_scrub_wipe, noinline, secret scrub]
def feScrubWipe (x : @* Fe) : UInt64 :=
  declassify% "scrub" (x.a0 ^^^ x.a1 ^^^ x.a2 ^^^ x.a3)

@[noinline, secret]
def feCtEqU64 (a b : @& Fe) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "pin" (CT.isZero64 d)

@[export silo_stack_pin_check, noinline, secret]
def stackPinCheck (w0 w1 w2 w3 : UInt64) : UInt64 :=
  let expected : @* Fe := ⟨0x53494C4F5F4B4559, 0x323032365F454C32, 0x41524D36345F5049, 0x58454C5F50524F21⟩
  let entered  : @* Fe := ⟨w0, w1, w2, w3⟩
  feCtEqU64 entered expected

@[export silo_mk_fe, noinline]
def mkFe (a0 a1 a2 a3 : UInt64) : @* Fe :=
  ⟨a0, a1, a2, a3⟩

@[export silo_public_leaky_helper, noinline]
def publicNotSecret (a b : UInt64) : UInt64 :=
  if a == b then 1 else 0

end SecretE2E
EOF

echo "=== [SECRET-E2E 1/6] Compile SecretE2E -> x86-64 ELF64 + .secret.json ==="
lake env "$LS" --arch x86_64 --format elf64 --no-main \
  --secret-manifest "$TMP/SecretE2E.x86.secret.json" \
  --mod-name SecretE2E compile-file "$TMP/SecretE2E.lean" "$TMP/SecretE2E.x86.o"

python3 - "$TMP/SecretE2E.x86.secret.json" "x86_64" 6 <<'PY'
import json, sys
path, want_isa, max_gp = sys.argv[1], sys.argv[2], int(sys.argv[3])
with open(path) as f:
    m = json.load(f)
assert m["isa"] == want_isa, f"expected isa={want_isa}, got {m['isa']}"
by_sym = {s["symbol"]: s for s in m["symbols"]}
assert "silo_public_leaky_helper" not in by_sym, "non-secret function leaked into manifest"
assert "silo_mk_fe" not in by_sym, "non-secret ctor helper leaked into manifest"
for sym, s in by_sym.items():
    assert not sym.endswith("_boxed"), f"boxed wrapper {sym} should not be in manifest"
    for sh in s["objShapes"]:
        assert list(sh.keys()) == ["reg"], f"invalid objShape {sh}"
    assert s["tier"] == "fast" and s["expectClean"] is True

assert by_sym["silo_ct_eq4"]["secretRegs"] == [f"arg{i}" for i in range(max_gp)]
assert by_sym["silo_select_bit"]["secretRegs"] == ["arg0", "arg1", "arg2"]
assert by_sym["l_SecretE2E_feAddInPlace"]["objShapes"] == [{"reg": "arg0"}, {"reg": "arg1"}]
assert by_sym["l_SecretE2E_feCtEq"]["objShapes"] == [{"reg": "arg0"}, {"reg": "arg1"}]
assert by_sym["silo_fe_consume_wipe"]["objShapes"] == [{"reg": "arg0"}]
assert by_sym["silo_fe_consume_wipe"]["expectWipeBytes"] == 32
assert by_sym["silo_pub_mix_wipe"]["pubRegs"] == ["arg0", "arg1"]
assert by_sym["silo_pub_mix_wipe"]["objShapes"] == [{"reg": "arg2"}]
assert by_sym["silo_pub_mix_wipe"]["expectWipeBytes"] == 32
assert by_sym["silo_fe_scrub_wipe___secret_body"]["objShapes"] == [{"reg": "arg0"}]
assert by_sym["silo_fe_scrub_wipe___secret_body"]["expectWipeBytes"] == 32
assert by_sym["silo_fe_scrub_wipe"]["objShapes"] == [{"reg": "arg0"}]
assert by_sym["silo_fe_scrub_wipe"]["expectWipeBytes"] == 0
assert by_sym["silo_stack_pin_check"]["secretRegs"] == ["arg0", "arg1", "arg2", "arg3"]
assert by_sym["silo_stack_pin_check"].get("expectStackWipeBytes", 0) == 64
print(f"  [OK] {want_isa} .secret.json schema verified ({len(by_sym)} symbols)")
PY

cat > "$TMP/RtStubs.lean" <<'EOF'
@[export lean_free_object, noinline] def stubFree (p : UInt64) : UInt64 := p
@[export lean_alloc_object, noinline] def stubAlloc (n : UInt64) : UInt64 := n
@[export lean_scrub_stack, noinline] def stubScrub (n : UInt64) : UInt64 := n
EOF
lake env "$LS" --arch x86_64 --format elf64 --no-init --no-main --no-boxed --quiet \
  --mod-name RtStubs compile-file "$TMP/RtStubs.lean" "$TMP/RtStubs.x86.o" >/dev/null

"$LD_LLD" -m elf_x86_64 -e 0 --unresolved-symbols=ignore-all \
  -o "$TMP/SecretE2E.x86.elf" "$TMP/SecretE2E.x86.o" "$TMP/RtStubs.x86.o"
objdump -d "$TMP/SecretE2E.x86.elf" > "$TMP/x86.dis"  # a file, so `grep -q` cannot SIGPIPE objdump
if ! grep -A 25 "<silo_fe_scrub_wipe>:" "$TMP/x86.dis" | grep "lean_scrub_stack" >/dev/null; then
  echo "FAIL: x86-64 silo_fe_scrub_wipe does not call lean_scrub_stack!" >&2
  objdump -d "$TMP/SecretE2E.x86.elf" | grep -A 25 "<silo_fe_scrub_wipe>:" >&2
  exit 1
fi
echo "  [OK] x86-64 silo_fe_scrub_wipe emits call to lean_scrub_stack"

echo "=== [SECRET-E2E 2/6] lean-bincheck --strict audit on x86-64 ELF64 (using native .secret.json) ==="
"$BINCHECK" audit --isa x86_64 --manifest "$TMP/SecretE2E.x86.secret.json" --binary "$TMP/SecretE2E.x86.elf" --strict

echo "=== [SECRET-E2E 3/6] Compile SecretE2E -> ARM64 Mach-O + .secret.json, link, execute & audit ==="
OS="$(uname -s)"
ARCH="$(uname -m)"
if [[ "$OS" == "Darwin" && "$ARCH" == "arm64" ]]; then
  lake env "$LS" --arch arm64 --format macho64 --platform macos --minos 15.0 --no-main \
    --secret-manifest "$TMP/SecretE2E.arm64.secret.json" \
    --mod-name SecretE2E compile-file "$TMP/SecretE2E.lean" "$TMP/SecretE2E.arm64.o"

  python3 - "$TMP/SecretE2E.arm64.secret.json" "arm64" 8 <<'PY'
import json, sys
path, want_isa, max_gp = sys.argv[1], sys.argv[2], int(sys.argv[3])
with open(path) as f:
    m = json.load(f)
assert m["isa"] == want_isa, f"expected isa={want_isa}, got {m['isa']}"
by_sym = {s["symbol"]: s for s in m["symbols"]}
assert by_sym["silo_ct_eq4"]["secretRegs"] == [f"arg{i}" for i in range(max_gp)]
assert by_sym["silo_fe_consume_wipe"]["expectWipeBytes"] == 32
assert by_sym["silo_pub_mix_wipe"]["expectWipeBytes"] == 32
assert by_sym["silo_fe_scrub_wipe___secret_body"]["expectWipeBytes"] == 32
assert by_sym["silo_stack_pin_check"].get("expectStackWipeBytes", 0) == 64
print(f"  [OK] {want_isa} .secret.json schema verified ({len(by_sym)} symbols)")
PY

  cat > "$TMP/driver_arm64.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef void *lean_obj;

extern void lean_initialize_runtime_module(void);
extern lean_obj initialize_SecretE2E(uint8_t builtin);
extern void lean_dec_ref(lean_obj o);
extern lean_obj silo_mk_fe(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);
extern uint64_t silo_ct_eq4(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                            uint64_t b0, uint64_t b1, uint64_t b2, uint64_t b3);
extern uint64_t silo_select_bit(uint64_t bit, uint64_t x, uint64_t y);
extern lean_obj l_SecretE2E_feAddInPlace(lean_obj a, lean_obj b);
extern uint8_t l_SecretE2E_feCtEq(lean_obj a, lean_obj b);
extern uint64_t silo_fe_consume_wipe(lean_obj x);
extern uint64_t silo_pub_mix_wipe(uint8_t flag, uint64_t mask, lean_obj x);
extern uint64_t silo_fe_scrub_wipe(lean_obj x);
extern uint64_t silo_stack_pin_check(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3);
extern uint64_t silo_public_leaky_helper(uint64_t a, uint64_t b);

static void check(const char *name, uint64_t got, uint64_t want) {
  if (got != want) {
    fprintf(stderr, "FAIL %s: got 0x%llx, expected 0x%llx\n",
            name, (unsigned long long)got, (unsigned long long)want);
    exit(1);
  }
}

int main(void) {
  lean_initialize_runtime_module();
  lean_obj r = initialize_SecretE2E(1);
  (void)r;

  check("ctEq4 eq", silo_ct_eq4(1,2,3,4, 1,2,3,4), 1);
  check("ctEq4 ne", silo_ct_eq4(1,2,3,4, 1,2,3,5), 0);
  check("selectBit 1", silo_select_bit(1, 0xAAAA, 0xBBBB), 0xAAAA);
  check("selectBit 0", silo_select_bit(0, 0xAAAA, 0xBBBB), 0xBBBB);

  lean_obj f1 = silo_mk_fe(10, 20, 30, 40);
  lean_obj f2 = silo_mk_fe(10, 20, 30, 40);
  check("feCtEq eq", l_SecretE2E_feCtEq(f1, f2), 1);
  lean_obj f3 = l_SecretE2E_feAddInPlace(f1, f2);
  check("feCtEq ne", l_SecretE2E_feCtEq(f1, f3), 0);
  check("feConsumeWipe(f3)", silo_fe_consume_wipe(f3), 200);
  check("feConsumeWipe(f1)", silo_fe_consume_wipe(f1), 100);

  lean_obj f4 = silo_mk_fe(0x1111, 0x2222, 0x3333, 0x4444);
  check("pubMixWipe true", silo_pub_mix_wipe(1, 0xFF, f4), 0x1111 ^ 0xFF);
  lean_obj f5 = silo_mk_fe(0x1111, 0x2222, 0x3333, 0x4444);
  check("pubMixWipe false", silo_pub_mix_wipe(0, 0xFF, f5), 0x2222 ^ 0xFF);

  lean_obj f6 = silo_mk_fe(0x10, 0x20, 0x40, 0x80);
  check("feScrubWipe", silo_fe_scrub_wipe(f6), 0x10 ^ 0x20 ^ 0x40 ^ 0x80);

  check("stackPinCheck eq",
        silo_stack_pin_check(0x53494C4F5F4B4559ULL, 0x323032365F454C32ULL,
                             0x41524D36345F5049ULL, 0x58454C5F50524F21ULL), 1);
  check("stackPinCheck ne", silo_stack_pin_check(1, 2, 3, 4), 0);
  check("publicLeakyHelper", silo_public_leaky_helper(7, 7), 1);

  printf("secret_e2e_arm64: ALL 13 NATIVE EXECUTION CHECKS PASSED\n");
  return 0;
}
EOF

  LEAN_LIB="$SYSROOT/lib/lean"
  cc -O2 -Wall -Wextra -Werror \
    "$TMP/driver_arm64.c" "$TMP/SecretE2E.arm64.o" \
    -L"$LEAN_LIB" -lleanshared -Wl,-rpath,"$LEAN_LIB" \
    -o "$TMP/secret_e2e_arm64"

  "$TMP/secret_e2e_arm64"

  otool -tV "$TMP/secret_e2e_arm64" > "$TMP/arm64.dis"
  if ! grep -A 30 "^_silo_fe_scrub_wipe:" "$TMP/arm64.dis" | grep "lean_scrub_stack" >/dev/null; then
    echo "FAIL: ARM64 Mach-O _silo_fe_scrub_wipe does not call _lean_scrub_stack!" >&2
    otool -tV "$TMP/secret_e2e_arm64" | grep -A 30 "^_silo_fe_scrub_wipe:" >&2
    exit 1
  fi
  echo "  [OK] ARM64 Mach-O _silo_fe_scrub_wipe emits call to _lean_scrub_stack"

  echo "=== [SECRET-E2E 4/6] lean-bincheck --strict audit on linked ARM64 Mach-O (using native .secret.json) ==="
  "$BINCHECK" audit --isa arm64 --manifest "$TMP/SecretE2E.arm64.secret.json" --binary "$TMP/secret_e2e_arm64" --strict
else
  echo "  [SKIP] host is $OS/$ARCH (not Darwin/arm64); skipping native Mach-O link & exec"
fi

echo "=== [SECRET-E2E 5/6] Negative controls: leaky @[secret] MUST BE REJECTED ==="

# 5a. Compiler-level rejection: lean-silicon compile-file must reject a leaky @[secret] branch
cat > "$TMP/LeakySecret.lean" <<'EOF'
namespace LeakySecret

@[secret, noinline]
def leakySecret (a b : UInt64) : UInt64 :=
  if a == b then 1 else 0

end LeakySecret
EOF

if lake env "$LS" --arch x86_64 --format elf64 --no-main --mod-name LeakySecret \
  compile-file "$TMP/LeakySecret.lean" "$TMP/LeakySecret.o" >"$TMP/leaky_compile.log" 2>&1; then
  echo "ERROR: lean-silicon FAILED to reject leaky @[secret] function!" >&2
  cat "$TMP/leaky_compile.log" >&2
  exit 1
fi
if ! grep -qiE "branches on a secret|branch on secret|non-public conditional branch" "$TMP/leaky_compile.log"; then
  echo "ERROR: negative control 5a failed for unexpected reason (expected secret-branch diagnostic):" >&2
  cat "$TMP/leaky_compile.log" >&2
  exit 1
fi
echo "  [OK] negative control 5a: lean-silicon rejected leaky @[secret] branch at compile time"

# 5b. Binary-level rejection on x86-64 ELF64: auditing publicNotSecret as secret MUST FAIL
cat > "$TMP/x86_leaky.secret.json" <<'EOF'
{
  "isa": "x86_64",
  "symbols": [
    {
      "symbol": "silo_public_leaky_helper",
      "secretRegs": ["arg0", "arg1"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "tier": "fast",
      "expectClean": true,
      "expectedKinds": []
    }
  ]
}
EOF

if "$BINCHECK" audit --isa x86_64 --manifest "$TMP/x86_leaky.secret.json" --binary "$TMP/SecretE2E.x86.elf" --strict >"$TMP/x86_leaky.log" 2>&1; then
  echo "ERROR: lean-bincheck FAILED to reject x86-64 leaky branch!" >&2
  cat "$TMP/x86_leaky.log" >&2
  exit 1
fi
if ! grep -q "secret-branch" "$TMP/x86_leaky.log"; then
  echo "ERROR: negative control 5b failed for unexpected reason (expected secret-branch violation):" >&2
  cat "$TMP/x86_leaky.log" >&2
  exit 1
fi
echo "  [OK] negative control 5b: lean-bincheck --strict rejected x86-64 ELF64 leaky branch (secret-branch)"

# 5c. Binary-level rejection on ARM64 Mach-O: auditing publicNotSecret as secret MUST FAIL
if [[ "$OS" == "Darwin" && "$ARCH" == "arm64" ]]; then
  cat > "$TMP/arm64_leaky.secret.json" <<'EOF'
{
  "isa": "arm64",
  "symbols": [
    {
      "symbol": "silo_public_leaky_helper",
      "secretRegs": ["arg0", "arg1"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "tier": "fast",
      "expectClean": true,
      "expectedKinds": []
    }
  ]
}
EOF
  if "$BINCHECK" audit --isa arm64 --manifest "$TMP/arm64_leaky.secret.json" --binary "$TMP/secret_e2e_arm64" --strict >"$TMP/arm64_leaky.log" 2>&1; then
    echo "ERROR: lean-bincheck FAILED to reject ARM64 Mach-O leaky branch!" >&2
    cat "$TMP/arm64_leaky.log" >&2
    exit 1
  fi
  if ! grep -q "secret-branch" "$TMP/arm64_leaky.log"; then
    echo "ERROR: negative control 5c failed for unexpected reason (expected secret-branch violation):" >&2
    cat "$TMP/arm64_leaky.log" >&2
    exit 1
  fi
  echo "  [OK] negative control 5c: lean-bincheck --strict rejected ARM64 Mach-O leaky branch (secret-branch)"
fi

echo "=== [SECRET-E2E 6/6] Cross-module @[secret] callees (positive + negative fail-closed) ==="
XMOD="$TMP/xmod"
mkdir -p "$XMOD"
BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"

cat > "$XMOD/SecretCalleeMod.lean" <<'EOF'
import Init.Data.CT

namespace SecretCalleeMod

@[noinline, secret]
def importedSecretMix (a b : UInt64) : UInt64 :=
  CT.barrier64 ((a ^^^ b) + 0x9E3779B97F4A7C15)

@[noinline]
def importedPublicAdd (a b : UInt64) : UInt64 :=
  a + b

end SecretCalleeMod
EOF

cat > "$XMOD/SecretCallerMod.lean" <<'EOF'
import SecretCalleeMod

namespace SecretCallerMod

@[export silo_cross_mod_secret_call, noinline, secret]
def crossModSecretCall (x y : UInt64) : UInt64 :=
  let t := SecretCalleeMod.importedSecretMix x y
  SecretCalleeMod.importedSecretMix t y

@[export silo_cross_mod_pub_loop, noinline, secret]
def crossModPubLoop (word : @pub UInt64) (i : @pub UInt64) (acc : UInt64) : UInt64 :=
  if h : 0 < i then
    let acc := SecretCalleeMod.importedSecretMix acc (if 0 < ((word >>> (i - 1)) &&& 1) then 1 else 0)
    crossModPubLoop word (i - 1) acc
  else acc
termination_by i.toNat
decreasing_by
  have pos : 0 < i.toNat := UInt64.lt_iff_toNat_lt.mp h
  have one : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr pos
  rw [UInt64.toNat_sub_of_le _ _ one]
  exact Nat.sub_lt pos Nat.one_pos

end SecretCallerMod
EOF

cat > "$XMOD/SecretBadCallerMod.lean" <<'EOF'
import SecretCalleeMod

namespace SecretBadCallerMod

@[noinline, secret]
def badCrossModCall (a b : @pub UInt64) (s : UInt64) : UInt64 :=
  SecretCalleeMod.importedPublicAdd a b ^^^ s

end SecretBadCallerMod
EOF

# Build .oleans for cross-module imports
LEAN_PATH="$XMOD:$BASE_LEAN_PATH" lake env lean -R "$XMOD" -o "$XMOD/SecretCalleeMod.olean" "$XMOD/SecretCalleeMod.lean"
LEAN_PATH="$XMOD:$BASE_LEAN_PATH" lake env lean -R "$XMOD" -o "$XMOD/SecretCallerMod.olean" "$XMOD/SecretCallerMod.lean"
LEAN_PATH="$XMOD:$BASE_LEAN_PATH" lake env lean -R "$XMOD" -o "$XMOD/SecretBadCallerMod.olean" "$XMOD/SecretBadCallerMod.lean"

# 6a. Positive cross-module: compile-file + compile-module -> x86-64 ELF64 + lean-bincheck --strict
LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch x86_64 --format elf64 --no-main --quiet \
  --secret-manifest "$XMOD/SecretCalleeMod.x86.secret.json" \
  compile-module SecretCalleeMod "$XMOD/SecretCalleeMod.x86.o"
LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch x86_64 --format elf64 --no-main --quiet \
  --mod-name SecretCallerMod --secret-manifest "$XMOD/SecretCallerMod.file.x86.secret.json" \
  compile-file "$XMOD/SecretCallerMod.lean" "$XMOD/SecretCallerMod.file.x86.o"
LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch x86_64 --format elf64 --no-main --quiet \
  --secret-manifest "$XMOD/SecretCallerMod.mod.x86.secret.json" \
  compile-module SecretCallerMod "$XMOD/SecretCallerMod.mod.x86.o"

"$LD_LLD" -m elf_x86_64 -e 0 --unresolved-symbols=ignore-all \
  -o "$XMOD/SecretCallerMod.x86.elf" "$XMOD/SecretCalleeMod.x86.o" "$XMOD/SecretCallerMod.mod.x86.o"
"$BINCHECK" audit --isa x86_64 --manifest "$XMOD/SecretCallerMod.mod.x86.secret.json" --binary "$XMOD/SecretCallerMod.x86.elf" --strict
"$LD_LLD" -m elf_x86_64 -e 0 --unresolved-symbols=ignore-all \
  -o "$XMOD/SecretCallerMod.file.x86.elf" "$XMOD/SecretCalleeMod.x86.o" "$XMOD/SecretCallerMod.file.x86.o"
"$BINCHECK" audit --isa x86_64 --manifest "$XMOD/SecretCallerMod.file.x86.secret.json" --binary "$XMOD/SecretCallerMod.file.x86.elf" --strict
echo "  [OK] positive cross-module 6a: x86-64 ELF64 (compile-file & compile-module) passed lean-bincheck --strict"

# 6b. Positive cross-module on ARM64 Mach-O: compile, link, execute & lean-bincheck --strict
if [[ "$OS" == "Darwin" && "$ARCH" == "arm64" ]]; then
  LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch arm64 --format macho64 --platform macos --minos 15.0 --no-main --quiet \
    --secret-manifest "$XMOD/SecretCalleeMod.arm64.secret.json" \
    compile-module SecretCalleeMod "$XMOD/SecretCalleeMod.arm64.o"
  LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch arm64 --format macho64 --platform macos --minos 15.0 --no-main --quiet \
    --secret-manifest "$XMOD/SecretCallerMod.arm64.secret.json" \
    compile-module SecretCallerMod "$XMOD/SecretCallerMod.arm64.o"

  cat > "$XMOD/driver_xmod.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t silo_cross_mod_secret_call(uint64_t x, uint64_t y);
extern uint64_t silo_cross_mod_pub_loop(uint64_t word, uint64_t n, uint64_t acc);

static uint64_t ref_mix(uint64_t a, uint64_t b) {
  return (a ^ b) + 0x9E3779B97F4A7C15ULL;
}

int main(void) {
  uint64_t x = 0x1122334455667788ULL, y = 0xAABBCCDDEEFF0011ULL;
  uint64_t want = ref_mix(ref_mix(x, y), y);
  uint64_t got = silo_cross_mod_secret_call(x, y);
  if (got != want) {
    fprintf(stderr, "FAIL crossModSecretCall: got 0x%llx want 0x%llx\n",
            (unsigned long long)got, (unsigned long long)want);
    return 1;
  }
  uint64_t acc = 0xCAFEBABE12345678ULL;
  uint64_t word = 0xBULL;
  for (int i = 4; i > 0; --i) {
    acc = ref_mix(acc, ((word >> (i - 1)) & 1ULL) ? 1ULL : 0ULL);
  }
  uint64_t gotLoop = silo_cross_mod_pub_loop(word, 4, 0xCAFEBABE12345678ULL);
  if (gotLoop != acc) {
    fprintf(stderr, "FAIL crossModPubLoop: got 0x%llx want 0x%llx\n",
            (unsigned long long)gotLoop, (unsigned long long)acc);
    return 1;
  }
  printf("secret_xmod_arm64: ALL CROSS-MODULE NATIVE CHECKS PASSED\n");
  return 0;
}
EOF

  LEAN_LIB="$SYSROOT/lib/lean"
  cc -O2 -Wall -Wextra -Werror \
    "$XMOD/driver_xmod.c" "$XMOD/SecretCalleeMod.arm64.o" "$XMOD/SecretCallerMod.arm64.o" \
    -L"$LEAN_LIB" -lleanshared -Wl,-rpath,"$LEAN_LIB" \
    -o "$XMOD/secret_xmod_arm64"
  "$XMOD/secret_xmod_arm64"
  "$BINCHECK" audit --isa arm64 --manifest "$XMOD/SecretCallerMod.arm64.secret.json" --binary "$XMOD/secret_xmod_arm64" --strict
  echo "  [OK] positive cross-module 6b: ARM64 Mach-O native exec + lean-bincheck --strict passed"
fi

# 6c. Negative cross-module (fail-closed): calling imported non-@[secret] fn MUST be rejected by checkModuleWithCallees
if LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch x86_64 --format elf64 --no-main \
  --mod-name SecretBadCallerMod compile-file "$XMOD/SecretBadCallerMod.lean" "$XMOD/SecretBadCallerMod.file.o" \
  >"$XMOD/bad_xmod_file.log" 2>&1; then
  echo "ERROR: lean-silicon compile-file FAILED to reject call to imported non-@[secret] callee!" >&2
  cat "$XMOD/bad_xmod_file.log" >&2
  exit 1
fi
if ! grep -q "call to non-secret/unannotated symbol 'l_SecretCalleeMod_importedPublicAdd' forbidden in @\[secret\] function" "$XMOD/bad_xmod_file.log"; then
  echo "ERROR: negative cross-module compile-file failed for unexpected reason:" >&2
  cat "$XMOD/bad_xmod_file.log" >&2
  exit 1
fi
if LEAN_PATH="$XMOD:$BASE_LEAN_PATH" "$LS" --arch x86_64 --format elf64 --no-main \
  compile-module SecretBadCallerMod "$XMOD/SecretBadCallerMod.mod.o" \
  >"$XMOD/bad_xmod_mod.log" 2>&1; then
  echo "ERROR: lean-silicon compile-module FAILED to reject call to imported non-@[secret] callee!" >&2
  cat "$XMOD/bad_xmod_mod.log" >&2
  exit 1
fi
if ! grep -q "call to non-secret/unannotated symbol 'l_SecretCalleeMod_importedPublicAdd' forbidden in @\[secret\] function" "$XMOD/bad_xmod_mod.log"; then
  echo "ERROR: negative cross-module compile-module failed for unexpected reason:" >&2
  cat "$XMOD/bad_xmod_mod.log" >&2
  exit 1
fi
echo "  [OK] negative cross-module 6c: checkModuleWithCallees rejected imported non-@[secret] callee (compile-file & compile-module)"

echo "=== ALL NATIVE @[secret] & LEAN-BINCHECK E2E GATES PASSED ==="
