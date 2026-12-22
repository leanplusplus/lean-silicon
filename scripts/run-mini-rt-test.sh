#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Verify freestanding & MiniRt guarantees (lean-silicon#5):
#   1. `emit-mini-rt --small-nat` RC/COW/panic unit tests (`rt_live == 0`)
#   2. `Init.Util` compiles cleanly on both `arm64/macho64` and `x86_64/elf64` without `--no-init`
#   3. `compile-module Init.Prelude` produces 0 `PANIC` lines on stderr
#   4. `--no-init` emits a clear stderr warning on modules with non-trivial initializers,
#      and stays silent on pure scalar modules with no initializers
#   5. Freestanding Lean module + real transitive `Init.*` initializers links with zero
#      `libleanrt`/`libgmp`/`libuv` and executes with exit 0 and `transient_live == 0`.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

LS="$ROOT/.lake/build/bin/lean-silicon"
[[ -x "$LS" ]] || { echo "run-mini-rt-test.sh: build lean-silicon first (missing $LS)" >&2; exit 2; }

OS="$(uname -s)"
ARCH="$(uname -m)"
if [[ "$OS" == "Darwin" && "$ARCH" == "arm64" ]]; then
  HOST_SILICON_FLAGS=(--arch arm64 --format macho64 --platform macos --minos 15.0)
  CC_CMD=(cc -arch arm64 -mmacosx-version-min=15.0 -O2 -Wall -Wextra -Werror)
  LINK_FLAGS=("-Wl,-dead_strip")
elif [[ "$OS" == "Linux" && "$ARCH" == "x86_64" ]]; then
  HOST_SILICON_FLAGS=(--arch x86_64 --format elf64)
  CC_CMD=(cc -O2 -Wall -Wextra -Werror)
  LINK_FLAGS=("-Wl,--gc-sections" -no-pie)
elif [[ "$OS" == "Linux" && "$ARCH" == "aarch64" ]]; then
  HOST_SILICON_FLAGS=(--arch arm64 --format elf64)
  CC_CMD=(cc -O2 -Wall -Wextra -Werror)
  LINK_FLAGS=("-Wl,--gc-sections" -no-pie)
else
  echo "run-mini-rt-test.sh: unsupported host $OS $ARCH" >&2
  exit 2
fi

SYSROOT="$(lake env lean --print-prefix)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [1/5] MiniRt native RC/COW/panic unit tests (rt_live == 0) ==="
"$LS" "${HOST_SILICON_FLAGS[@]}" --quiet emit-mini-rt --small-nat "$TMP/minirt.o" >/dev/null
"${CC_CMD[@]}" "${LINK_FLAGS[@]}" "$TMP/minirt.o" "$ROOT/test-mini-rt/test_mini_rc.c" -o "$TMP/test_mini_rc"
"$TMP/test_mini_rc"

echo "=== [2/5] Init.Util on arm64/macho64 and x86_64/elf64 (no --no-init) ==="
lake env "$LS" --arch arm64 --format macho64 --platform macos --minos 15.0 --no-main --quiet \
  --mod-name Init.Util compile-file "$SYSROOT/src/lean/Init/Util.lean" "$TMP/Init.Util.arm64.o"
lake env "$LS" --arch x86_64 --format elf64 --no-main --quiet \
  --mod-name Init.Util compile-file "$SYSROOT/src/lean/Init/Util.lean" "$TMP/Init.Util.x86_64.o"

echo "=== [3/5] compile-module Init.Prelude (0 PANIC lines) ==="
lake env "$LS" "${HOST_SILICON_FLAGS[@]}" --no-main --quiet \
  compile-module Init.Prelude "$TMP/Init.Prelude.o" 2>"$TMP/prelude.err"
if grep -q "PANIC" "$TMP/prelude.err"; then
  echo "FAIL: compile-module Init.Prelude emitted PANIC lines:" >&2
  head -n 20 "$TMP/prelude.err" >&2
  exit 1
fi
echo "  compile-module Init.Prelude: 0 PANIC lines"

echo "=== [4/5] --no-init safety warning check ==="
lake env "$LS" "${HOST_SILICON_FLAGS[@]}" --no-init --no-main --quiet \
  compile-module LeanSilicon.Test.BoxedFixtures "$TMP/boxed_noinit.o" >/dev/null 2>"$TMP/boxed_noinit.err"
if ! grep -q "warning: --no-init used on LeanSilicon.Test.BoxedFixtures" "$TMP/boxed_noinit.err"; then
  echo "FAIL: expected --no-init warning for BoxedFixtures, got:" >&2
  cat "$TMP/boxed_noinit.err" >&2
  exit 1
fi
cat "$TMP/boxed_noinit.err"
cat > "$TMP/PureScalar.lean" <<'EOF'
@[export pure_add]
def pureAdd (a b : UInt64) : UInt64 := a + b
EOF
lake env "$LS" "${HOST_SILICON_FLAGS[@]}" --no-init --no-main --quiet \
  --mod-name PureScalar compile-file "$TMP/PureScalar.lean" "$TMP/PureScalar.o" >/dev/null 2>"$TMP/scalar_noinit.err"
if grep -q "warning: --no-init" "$TMP/scalar_noinit.err"; then
  echo "FAIL: unexpected --no-init warning on pure scalar module:" >&2
  cat "$TMP/scalar_noinit.err" >&2
  exit 1
fi
echo "  pure scalar module with --no-init: 0 spurious warnings"

echo "=== [5/5] Freestanding execution with real transitive Init.* initializers ==="
python3 - "$SYSROOT" "$TMP" "$ROOT/test-mini-rt/FreestandingInit.lean" <<'PY'
import os, re, sys
sysroot, tmp, entry = sys.argv[1], sys.argv[2], sys.argv[3]
src_root = os.path.join(sysroot, "src/lean")
def parse_imports(path):
    imps = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            m = re.match(r'^(?:public\s+|private\s+)?(meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', s)
            if m and not m.group(1):
                imps.append(m.group(2))
    return imps
visited, seen = [], set()
def dfs(mod):
    if mod in seen:
        return
    seen.add(mod)
    p = os.path.join(src_root, mod.replace('.', '/') + '.lean')
    if not os.path.exists(p):
        return
    for imp in parse_imports(p):
        dfs(imp)
    visited.append(mod)
for imp in parse_imports(entry):
    dfs(imp)
with open(os.path.join(tmp, "init_mods.txt"), "w") as out:
    out.write("\n".join(visited) + "\n")
print(f"  transitive Init.* closure: {len(visited)} modules")
PY

mkdir -p "$TMP/init-objs" "$TMP/init-err"
export LS TMP
lake env bash -c '
  HOST_FLAGS=("$@")
  export HOST_FLAGS_STR="${HOST_FLAGS[*]}"
  cat "$TMP/init_mods.txt" | xargs -P 8 -I {} bash -c '\''
    m="$1"
    base="${m//./_}"
    read -ra flags <<< "$HOST_FLAGS_STR"
    "$LS" "${flags[@]}" --no-main --quiet compile-module "$m" "$TMP/init-objs/$base.o" >/dev/null 2>"$TMP/init-err/$base.err"
    rc=$?
    if [ $rc -ne 0 ]; then echo "FAIL compile-module $m (rc=$rc)" >&2; cat "$TMP/init-err/$base.err" >&2; exit 1; fi
    if grep -q "PANIC" "$TMP/init-err/$base.err"; then echo "PANIC in compile-module $m" >&2; head -n 10 "$TMP/init-err/$base.err" >&2; exit 1; fi
  '\'' _ {}
' _ "${HOST_SILICON_FLAGS[@]}"

lake env "$LS" "${HOST_SILICON_FLAGS[@]}" --no-main --quiet --mod-name FreestandingInit \
  compile-file "$ROOT/test-mini-rt/FreestandingInit.lean" "$TMP/FreestandingInit.o" >/dev/null
"${CC_CMD[@]}" "${LINK_FLAGS[@]}" \
  "$ROOT/test-mini-rt/freestanding_main.c" "$TMP/FreestandingInit.o" "$TMP"/init-objs/*.o "$TMP/minirt.o" \
  -o "$TMP/freestanding_init"
"$TMP/freestanding_init"
echo "=== ALL MINI-RT & FREESTANDING INIT CHECKS PASSED ==="
