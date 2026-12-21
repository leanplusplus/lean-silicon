#!/usr/bin/env bash
# Syncs Google DeepMind's formal AArch64 Lean 4 ISA semantics
# (`google-deepmind/code-verification`, `arm64-semantics/{AsmCore,Arm64/Trusted/{Pure,ISA}}`)
# into `vendor/arm64` as a self-contained, zero-dep Lake package (Apache-2.0).
#
# Usage:
#   ./scripts/sync-deepmind-arm64.sh [--rev <commit-or-branch>] [--repo <url>]
#                                    [--from-local <checkout>] [--dest <dir>]
#                                    [--no-build]

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
UPSTREAM_URL="https://github.com/google-deepmind/code-verification.git"
DEFAULT_REV="af5086ea93b3b41e989462d01991333ff78d5553"
REV="$DEFAULT_REV"
FROM_LOCAL=""
DEST="$REPO_ROOT/vendor/arm64"
RUN_BUILD=1

while [[ $# -gt 0 ]]; do
  case "$1" in
    --rev)        REV="$2"; shift 2 ;;
    --repo)       UPSTREAM_URL="$2"; shift 2 ;;
    --from-local) FROM_LOCAL="$2"; shift 2 ;;
    --dest)       DEST="$2"; shift 2 ;;
    --no-build)   RUN_BUILD=0; shift ;;
    -h|--help)
      sed -n '2,10p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 1
      ;;
  esac
done

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

if [[ -n "$FROM_LOCAL" ]]; then
  SRC="$FROM_LOCAL"
  RESOLVED_REV="$(git -C "$SRC" rev-parse HEAD 2>/dev/null || echo "$REV")"
else
  SRC="$TMP_DIR/dm-arm64"
  echo "==> Sparse-cloning $UPSTREAM_URL @ $REV ..."
  git clone --filter=blob:none --no-checkout --depth 1 "$UPSTREAM_URL" "$SRC" >/dev/null 2>&1 || \
    git clone --filter=blob:none --no-checkout "$UPSTREAM_URL" "$SRC"
  git -C "$SRC" sparse-checkout init --no-cone
  git -C "$SRC" sparse-checkout set \
    '/arm64-semantics/LICENSE' \
    '/arm64-semantics/AsmCore/Pure.lean' \
    '/arm64-semantics/AsmCore/Pure/**' \
    '/arm64-semantics/AsmCore/ExecStatus.lean' \
    '/arm64-semantics/AsmCore/Memory.lean' \
    '/arm64-semantics/Arm64/Trusted/Pure.lean' \
    '/arm64-semantics/Arm64/Trusted/Pure/**' \
    '/arm64-semantics/Arm64/Trusted/ISA.lean' \
    '/arm64-semantics/Arm64/Trusted/ISA/**' \
    '/arm64-semantics/Arm64/Testing/Harness/SveEncode.lean' \
    '/arm64-semantics/Arm64/Testing/Harness/Encode.lean'
  git -C "$SRC" fetch --depth 1 origin "$REV" >/dev/null 2>&1 || git -C "$SRC" fetch origin "$REV"
  git -C "$SRC" checkout --detach FETCH_HEAD >/dev/null
  RESOLVED_REV="$(git -C "$SRC" rev-parse HEAD)"
fi

ARM_SRC="$SRC/arm64-semantics"
if [[ ! -f "$ARM_SRC/Arm64/Trusted/ISA.lean" ]]; then
  echo "ERROR: $ARM_SRC/Arm64/Trusted/ISA.lean not found" >&2
  exit 1
fi

STAGE="$TMP_DIR/stage"
mkdir -p "$STAGE/AsmCore" "$STAGE/Arm64/Trusted" "$STAGE/Arm64/Testing/Harness"

cp -RL "$ARM_SRC/AsmCore/Pure.lean" "$STAGE/AsmCore/Pure.lean"
cp -RL "$ARM_SRC/AsmCore/Pure" "$STAGE/AsmCore/Pure"
cp -RL "$ARM_SRC/AsmCore/ExecStatus.lean" "$STAGE/AsmCore/ExecStatus.lean"
cp -RL "$ARM_SRC/AsmCore/Memory.lean" "$STAGE/AsmCore/Memory.lean"
cp -RL "$ARM_SRC/Arm64/Trusted/Pure.lean" "$STAGE/Arm64/Trusted/Pure.lean"
cp -RL "$ARM_SRC/Arm64/Trusted/Pure" "$STAGE/Arm64/Trusted/Pure"
cp -RL "$ARM_SRC/Arm64/Trusted/ISA.lean" "$STAGE/Arm64/Trusted/ISA.lean"
cp -RL "$ARM_SRC/Arm64/Trusted/ISA" "$STAGE/Arm64/Trusted/ISA"
cp -RL "$ARM_SRC/Arm64/Testing/Harness/SveEncode.lean" "$STAGE/Arm64/Testing/Harness/SveEncode.lean"
cp -RL "$ARM_SRC/Arm64/Testing/Harness/Encode.lean" "$STAGE/Arm64/Testing/Harness/Encode.lean"

cp "$ARM_SRC/LICENSE" "$STAGE/LICENSE"

cat > "$STAGE/lakefile.toml" <<'EOF'
# Copyright 2026 Google LLC
# SPDX-License-Identifier: Apache-2.0
# Vendored from google-deepmind/code-verification (`arm64-semantics`) via
# `scripts/sync-deepmind-arm64.sh`.
name = "arm64"
defaultTargets = ["Arm64"]
leanOptions = { autoImplicit = false, relaxedAutoImplicit = false }

[[lean_lib]]
name = "AsmCore"
globs = [
  "AsmCore.Pure.*",
  "AsmCore.Pure",
  "AsmCore.ExecStatus",
  "AsmCore.Memory",
]

[[lean_lib]]
name = "Arm64"
globs = [
  "Arm64.Trusted.Pure.*",
  "Arm64.Trusted.Pure",
  "Arm64.Trusted.ISA.*",
  "Arm64.Trusted.ISA",
  "Arm64.Testing.Harness.SveEncode",
  "Arm64.Testing.Harness.Encode",
]
EOF

cat > "$STAGE/UPSTREAM_REV" <<EOF
repo: $UPSTREAM_URL
subDir: arm64-semantics/{AsmCore,Arm64/Trusted/{Pure,ISA}}
rev: $RESOLVED_REV
EOF

mkdir -p "$DEST"
rm -rf "$DEST/AsmCore" "$DEST/Arm64" "$DEST/lakefile.toml" "$DEST/LICENSE" "$DEST/UPSTREAM_REV"
cp -R "$STAGE/." "$DEST/"

FILE_COUNT="$(find "$DEST/AsmCore" "$DEST/Arm64" -name '*.lean' | wc -l | tr -d ' ')"
SIZE_KB="$(du -sk "$DEST/AsmCore" "$DEST/Arm64" | awk '{s+=$1} END{print s}')"
echo "==> Synced $FILE_COUNT Lean files (~${SIZE_KB} KB) into $DEST (rev $RESOLVED_REV)"

if [[ "$RUN_BUILD" -eq 1 ]]; then
  echo "==> Verifying lake build Arm64.Trusted.ISA Arm64.Testing.Harness.Encode in $REPO_ROOT ..."
  (cd "$REPO_ROOT" && lake build Arm64.Trusted.ISA Arm64.Testing.Harness.Encode)
fi
