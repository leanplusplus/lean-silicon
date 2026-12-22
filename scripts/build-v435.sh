#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Build `lean-silicon` CLI against upstream `leanprover/lean4:v4.35.0` (for MailVault v3, Winnow,
# DeskPilot, Coffer, etc.) into `build/v435/lean-silicon` without disturbing the primary
# `.lake` cache (built with the toolchain lean-toolchain names).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WS="$ROOT/build/v435-ws"
OUT="$ROOT/build/v435/lean-silicon"

mkdir -p "$WS/vendor/x86" "$WS/vendor/arm64" "$ROOT/build/v435"

printf 'leanprover/lean4:v4.35.0\n' > "$WS/lean-toolchain"

cat > "$WS/lakefile.toml" <<'EOF'
name = "lean-silicon"
defaultTargets = ["lean-silicon"]

[[require]]
name = "x86"
path = "vendor/x86"

[[require]]
name = "arm64"
path = "vendor/arm64"

[[lean_lib]]
name = "LeanSilicon"
globs = [
  "LeanSilicon.LowIR.*",
  "LeanSilicon.RegAlloc.*",
  "LeanSilicon.Target.*",
  "LeanSilicon.Target.X86.*",
  "LeanSilicon.Target.ARM64.*",
  "LeanSilicon.Object.*",
  "LeanSilicon.Frontend.*",
  "LeanSilicon.Runtime.*",
  "LeanSilicon.ObjC.*",
  "LeanSilicon.Daemon",
  "LeanSilicon.Lake",
  "LeanSilicon.Verify.X86Sim",
  "LeanSilicon.Main",
]

[[lean_exe]]
name = "lean-silicon"
root = "LeanSilicon.Main"
supportInterpreter = true
EOF

ln -sfn "$ROOT/LeanSilicon" "$WS/LeanSilicon"
ln -sfn "$ROOT/vendor/x86/X86" "$WS/vendor/x86/X86"
ln -sfn "$ROOT/vendor/x86/X86.lean" "$WS/vendor/x86/X86.lean"
ln -sfn "$ROOT/vendor/x86/lakefile.toml" "$WS/vendor/x86/lakefile.toml"
ln -sfn "$ROOT/vendor/arm64/Arm64" "$WS/vendor/arm64/Arm64"
ln -sfn "$ROOT/vendor/arm64/AsmCore" "$WS/vendor/arm64/AsmCore"
ln -sfn "$ROOT/vendor/arm64/lakefile.toml" "$WS/vendor/arm64/lakefile.toml"

(
  cd "$WS"
  env -u LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u ELAN_TOOLCHAIN \
    lake build lean-silicon
)
cp -f "$WS/.lake/build/bin/lean-silicon" "$OUT"
echo "Built upstream v4.35.0 lean-silicon -> $OUT"
