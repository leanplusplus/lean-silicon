#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

BINCHECK="${LEAN_BINCHECK:-}"
if [ -z "$BINCHECK" ]; then
  for cand in \
    "$HOME/.gemini/antigravity/scratch/lean-bincheck-rattle-x86/.lake/build/bin/lean-bincheck" \
    "$HOME/.elan/toolchains/lean4-stack-v4/bin/lean-bincheck"; do
    if [ -x "$cand" ]; then
      BINCHECK="$cand"
      break
    fi
  done
fi

if [ -z "$BINCHECK" ] || [ ! -x "$BINCHECK" ]; then
  echo "ERROR: lean-bincheck binary not found (set LEAN_BINCHECK=/path/to/lean-bincheck)" >&2
  exit 1
fi

echo "Using lean-bincheck: $BINCHECK"

for obj in \
  build/lean_silicon_demo.o \
  build/lean_silicon_leaky.o \
  build/lean_silicon_demo_arm64_elf.o \
  build/lean_silicon_leaky_arm64_elf.o; do
  if [ ! -f "$obj" ]; then
    echo "Generating test object files via lean-silicon-test..."
    lake exe lean-silicon-test
    break
  fi
done

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

# Locate ld.lld (or create ELF ld.lld symlink to elan's multi-call ld64.lld on macOS)
LD_LLD="${LD_LLD:-}"
if [ -z "$LD_LLD" ]; then
  if command -v ld.lld >/dev/null 2>&1; then
    LD_LLD="$(command -v ld.lld)"
  else
    for cand in \
      "$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/ld64.lld" \
      "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/ld64.lld" \
      "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/ld64.lld" \
      /opt/homebrew/opt/lld/bin/ld.lld \
      /opt/homebrew/opt/llvm/bin/ld.lld; do
      if [ -x "$cand" ]; then
        ln -sf "$cand" "$TMPDIR/ld.lld"
        LD_LLD="$TMPDIR/ld.lld"
        break
      fi
    done
  fi
fi
if [ -z "$LD_LLD" ] || [ ! -x "$LD_LLD" ]; then
  echo "ERROR: ld.lld / ld64.lld not found (set LD_LLD=...)" >&2
  exit 1
fi

"$LD_LLD" -m elf_x86_64 -e 0 --unresolved-symbols=ignore-all -o "$TMPDIR/x86_clean.elf" build/lean_silicon_demo.o
"$LD_LLD" -m elf_x86_64 -e 0 --unresolved-symbols=ignore-all -o "$TMPDIR/x86_leaky.elf" build/lean_silicon_leaky.o
"$LD_LLD" -m aarch64elf -e 0 --unresolved-symbols=ignore-all -o "$TMPDIR/arm64_clean.elf" build/lean_silicon_demo_arm64_elf.o
"$LD_LLD" -m aarch64elf -e 0 --unresolved-symbols=ignore-all -o "$TMPDIR/arm64_leaky.elf" build/lean_silicon_leaky_arm64_elf.o

# 1. x86-64 clean manifest
cat > "$TMPDIR/x86_clean.json" <<'EOF'
{
  "isa": "x86_64",
  "symbols": [
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4",
      "secretRegs": ["arg0", "arg1", "arg2", "arg3", "arg4", "arg5"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit",
      "secretRegs": ["arg0", "arg1", "arg2"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask",
      "secretRegs": ["arg0", "arg1", "arg2"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf",
      "secretRegs": ["arg0", "arg1", "arg2"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "silicon_secret_stack_wipe",
      "secretRegs": ["arg0", "arg1", "arg2", "arg3"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "silicon_ct_mem_eq",
      "secretRegs": [],
      "pubRegs": ["arg0", "arg1", "arg2"],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    }
  ]
}
EOF

# 2. x86-64 leaky control manifest
cat > "$TMPDIR/x86_leaky.json" <<'EOF'
{
  "isa": "x86_64",
  "symbols": [
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_leakyBranch",
      "secretRegs": ["arg0", "arg1"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    }
  ]
}
EOF

# 3. ARM64 clean manifest
cat > "$TMPDIR/arm64_clean.json" <<'EOF'
{
  "isa": "arm64",
  "symbols": [
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4",
      "secretRegs": ["arg0", "arg1", "arg2", "arg3", "arg4", "arg5", "arg6", "arg7"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit",
      "secretRegs": ["arg0", "arg1", "arg2"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask",
      "secretRegs": ["arg0", "arg1", "arg2"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf",
      "secretRegs": ["arg0", "arg1", "arg2"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_checkVaultPin",
      "secretRegs": ["arg0", "arg1", "arg2", "arg3"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "silicon_secret_stack_wipe",
      "secretRegs": ["arg0", "arg1", "arg2", "arg3"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    },
    {
      "tier": "fast",
      "symbol": "silicon_ct_mem_eq",
      "secretRegs": [],
      "pubRegs": ["arg0", "arg1", "arg2"],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    }
  ]
}
EOF

# 4. ARM64 leaky control manifest
cat > "$TMPDIR/arm64_leaky.json" <<'EOF'
{
  "isa": "arm64",
  "symbols": [
    {
      "tier": "fast",
      "symbol": "lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_leakyBranch",
      "secretRegs": ["arg0", "arg1"],
      "pubRegs": [],
      "objShapes": [],
      "expectWipeBytes": 0,
      "expectClean": true
    }
  ]
}
EOF

echo "=== [BINCHECK 1/4] x86-64 clean @[secret] ELF64 (expect PASS) ==="
"$BINCHECK" audit --isa x86_64 --manifest "$TMPDIR/x86_clean.json" --binary "$TMPDIR/x86_clean.elf" --strict

echo "=== [BINCHECK 2/4] x86-64 leaky control ELF64 (expect REJECT) ==="
if "$BINCHECK" audit --isa x86_64 --manifest "$TMPDIR/x86_leaky.json" --binary "$TMPDIR/x86_leaky.elf" --strict; then
  echo "ERROR: lean-bincheck FAILED to reject x86-64 leakyBranch!" >&2
  exit 1
else
  echo "  [OK] x86-64 leakyBranch rejected by lean-bincheck --strict"
fi

echo "=== [BINCHECK 3/4] ARM64 clean @[secret] ELF64 (expect PASS) ==="
"$BINCHECK" audit --isa arm64 --manifest "$TMPDIR/arm64_clean.json" --binary "$TMPDIR/arm64_clean.elf" --strict

echo "=== [BINCHECK 4/4] ARM64 leaky control ELF64 (expect REJECT) ==="
if "$BINCHECK" audit --isa arm64 --manifest "$TMPDIR/arm64_leaky.json" --binary "$TMPDIR/arm64_leaky.elf" --strict; then
  echo "ERROR: lean-bincheck FAILED to reject ARM64 leakyBranch!" >&2
  exit 1
else
  echo "  [OK] ARM64 leakyBranch rejected by lean-bincheck --strict"
fi

echo "=== ALL 4 LEAN-BINCHECK STRICT GATES (X86-64 + ARM64, CLEAN + LEAKY) PASSED ==="
