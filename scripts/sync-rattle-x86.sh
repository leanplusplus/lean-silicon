#!/usr/bin/env bash
# Syncs Anthropic Rattle's formal x86-64 Lean 4 model (`x86-model/x86/lean`)
# into `vendor/x86` as a self-contained, symlink-free Lake package (~3.5 MB).
#
# Usage:
#   ./scripts/sync-rattle-x86.sh [--rev <commit-or-branch>] [--repo <url>]
#                                [--from-local <rattle-checkout>] [--dest <dir>]
#                                [--no-build]
#
# Examples:
#   ./scripts/sync-rattle-x86.sh                          # sync pinned rev from GitHub
#   ./scripts/sync-rattle-x86.sh --rev main               # bump to latest upstream main
#   ./scripts/sync-rattle-x86.sh --from-local /path/to/rattle

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
UPSTREAM_URL="https://github.com/anthropics/rattle.git"
DEFAULT_REV="3237c1496bb7566637d2bacf51c67d8c984d4e56"
REV="$DEFAULT_REV"
FROM_LOCAL=""
DEST="$REPO_ROOT/vendor/x86"
RUN_BUILD=1

while [[ $# -gt 0 ]]; do
  case "$1" in
    --rev)        REV="$2"; shift 2 ;;
    --repo)       UPSTREAM_URL="$2"; shift 2 ;;
    --from-local) FROM_LOCAL="$2"; shift 2 ;;
    --dest)       DEST="$2"; shift 2 ;;
    --no-build)   RUN_BUILD=0; shift ;;
    -h|--help)
      sed -n '2,15p' "$0"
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
  SRC="$TMP_DIR/rattle"
  echo "==> Sparse-cloning $UPSTREAM_URL @ $REV ..."
  git clone --filter=blob:none --no-checkout --depth 1 "$UPSTREAM_URL" "$SRC" >/dev/null 2>&1 || \
    git clone --filter=blob:none --no-checkout "$UPSTREAM_URL" "$SRC"
  git -C "$SRC" sparse-checkout init --no-cone
  git -C "$SRC" sparse-checkout set \
    '/LICENSE' \
    '/NOTICE' \
    '/x86-model/x86/NOTICE' \
    '/x86-model/x86/lean/**' \
    '/x86-model/third_party/xed/LICENSE' \
    '/x86-model/third_party/xed/x86/lean/**'
  git -C "$SRC" fetch --depth 1 origin "$REV" >/dev/null 2>&1 || git -C "$SRC" fetch origin "$REV"
  git -C "$SRC" checkout --detach FETCH_HEAD >/dev/null
  RESOLVED_REV="$(git -C "$SRC" rev-parse HEAD)"
fi

LEAN_SRC="$SRC/x86-model/x86/lean"
if [[ ! -f "$LEAN_SRC/X86.lean" ]]; then
  echo "ERROR: $LEAN_SRC/X86.lean not found" >&2
  exit 1
fi

STAGE="$TMP_DIR/stage"
mkdir -p "$STAGE"

# Dereference the 43 relative symlinks in X86/{Decode,Encode}/Map/*.lean -> third_party/xed/x86/lean/
cp -RL "$LEAN_SRC/X86.lean" "$STAGE/X86.lean"
cp -RL "$LEAN_SRC/X86" "$STAGE/X86"

# Verify zero symlinks remain
LEFT_LINKS="$(find "$STAGE" -type l)"
if [[ -n "$LEFT_LINKS" ]]; then
  echo "ERROR: Dereferencing left symlinks behind:" >&2
  echo "$LEFT_LINKS" >&2
  exit 1
fi

# License & attribution files (Apache-2.0 + Intel XED / Cephes notices)
cp "$SRC/LICENSE" "$STAGE/LICENSE"
[[ -f "$SRC/NOTICE" ]] && cp "$SRC/NOTICE" "$STAGE/NOTICE.rattle"
[[ -f "$SRC/x86-model/x86/NOTICE" ]] && cp "$SRC/x86-model/x86/NOTICE" "$STAGE/NOTICE"
[[ -f "$SRC/x86-model/third_party/xed/LICENSE" ]] && \
  cp "$SRC/x86-model/third_party/xed/LICENSE" "$STAGE/THIRD_PARTY_XED_LICENSE"

# Self-contained lakefile.toml (drops the relative `../example` target from upstream)
cat > "$STAGE/lakefile.toml" <<'EOF'
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Vendored from anthropics/rattle (`x86-model/x86/lean`) via `scripts/sync-rattle-x86.sh`.
name = "x86"
defaultTargets = ["X86"]
leanOptions = { autoImplicit = false }

[[lean_lib]]
name = "X86"
globs = ["X86"]
EOF

cat > "$STAGE/UPSTREAM_REV" <<EOF
repo: $UPSTREAM_URL
subDir: x86-model/x86/lean
rev: $RESOLVED_REV
EOF

# Replace tracked files in $DEST while preserving any local $DEST/.lake cache
mkdir -p "$DEST"
rm -rf "$DEST/X86" "$DEST/X86.lean" "$DEST/lakefile.toml" \
       "$DEST/LICENSE" "$DEST/NOTICE" "$DEST/NOTICE.rattle" \
       "$DEST/THIRD_PARTY_XED_LICENSE" "$DEST/UPSTREAM_REV"
cp -R "$STAGE/." "$DEST/"

FILE_COUNT="$(find "$DEST/X86" -name '*.lean' | wc -l | tr -d ' ')"
SIZE_KB="$(du -sk "$DEST/X86" "$DEST/X86.lean" | awk '{s+=$1} END{print s}')"
echo "==> Synced $FILE_COUNT Lean files (~${SIZE_KB} KB) into $DEST (rev $RESOLVED_REV, 0 symlinks)"

if [[ "$RUN_BUILD" -eq 1 ]]; then
  echo "==> Verifying lake build X86 in $REPO_ROOT ..."
  (cd "$REPO_ROOT" && lake build X86)
fi
