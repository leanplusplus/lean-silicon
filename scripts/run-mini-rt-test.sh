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
#   6. Cross-module `._boxed` wrappers for `@[extern]` (`_l_String_toByteArray___boxed`) and
#      `explicitBoxing` decls (`_l_instDecidableEqString___boxed`) link & run without `libInit.a`
#      (lean-silicon#7).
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

echo "=== [1/6] MiniRt native RC/COW/panic unit tests (rt_live == 0) ==="
"$LS" "${HOST_SILICON_FLAGS[@]}" --quiet emit-mini-rt --small-nat "$TMP/minirt.o" >/dev/null
"${CC_CMD[@]}" "${LINK_FLAGS[@]}" "$TMP/minirt.o" "$ROOT/test-mini-rt/test_mini_rc.c" -o "$TMP/test_mini_rc"
"$TMP/test_mini_rc"

echo "=== [2/6] Init.Util on arm64/macho64 and x86_64/elf64 (no --no-init) ==="
lake env "$LS" --arch arm64 --format macho64 --platform macos --minos 15.0 --no-main --quiet \
  --mod-name Init.Util compile-file "$SYSROOT/src/lean/Init/Util.lean" "$TMP/Init.Util.arm64.o"
lake env "$LS" --arch x86_64 --format elf64 --no-main --quiet \
  --mod-name Init.Util compile-file "$SYSROOT/src/lean/Init/Util.lean" "$TMP/Init.Util.x86_64.o"

echo "=== [3/6] compile-module Init.Prelude (0 PANIC lines) ==="
lake env "$LS" "${HOST_SILICON_FLAGS[@]}" --no-main --quiet \
  compile-module Init.Prelude "$TMP/Init.Prelude.o" 2>"$TMP/prelude.err"
if grep -q "PANIC" "$TMP/prelude.err"; then
  echo "FAIL: compile-module Init.Prelude emitted PANIC lines:" >&2
  head -n 20 "$TMP/prelude.err" >&2
  exit 1
fi
echo "  compile-module Init.Prelude: 0 PANIC lines"

echo "=== [4/6] --no-init safety warning check ==="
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

echo "=== [5/6] Freestanding execution with real transitive Init.* initializers ==="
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

echo "=== [6/6] Cross-module ._boxed wrappers for @[extern] & explicitBoxing without libInit.a (lean-silicon#7) ==="
# Search a file, not a pipe: `grep -q` exits on the first match, and under `pipefail` the resulting
# SIGPIPE in `nm` would count as a missing symbol.
nm -gU "$TMP/Init.Prelude.o" > "$TMP/prelude.syms"
if ! grep -q "l_String_toByteArray___boxed" "$TMP/prelude.syms"; then
  echo "FAIL: Init.Prelude.o missing l_String_toByteArray___boxed" >&2
  exit 1
fi
if ! grep -q "l_instDecidableEqString___boxed" "$TMP/prelude.syms"; then
  echo "FAIL: Init.Prelude.o missing l_instDecidableEqString___boxed" >&2
  exit 1
fi
echo "  Init.Prelude.o exports both l_String_toByteArray___boxed and l_instDecidableEqString___boxed"

cat > "$TMP/BoxedWrapperRef.lean" <<'EOF'
module
prelude
public import Init.Data.ByteArray.Basic
public import Init.Data.String.Basic

public section

namespace BoxedWrapperRef

@[noinline]
def applyFn {α β : Type} (f : α → β) (x : α) : β := f x

@[noinline]
def listEq {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  decide (xs = ys)

@[export boxed_wrapper_ref_check]
def check (tag : UInt8) : UInt64 :=
  let s1 := "silicon"
  let s2 := "silicon"
  let s3 := "other"
  let ba := applyFn String.toByteArray s1
  let eqSame : UInt64 := if listEq [s1] [s2] then 1 else 0
  let eqDiff : UInt64 := if listEq [s1] [s3] then 1 else 0
  ba.size.toUInt64 + eqSame * 100 + eqDiff * 1000 + tag.toUInt64

end BoxedWrapperRef
EOF

lake env "$LS" "${HOST_SILICON_FLAGS[@]}" --no-main --quiet --mod-name BoxedWrapperRef \
  compile-file "$TMP/BoxedWrapperRef.lean" "$TMP/BoxedWrapperRef.o" >/dev/null

nm -u "$TMP/BoxedWrapperRef.o" > "$TMP/boxed_ref.syms"
if ! grep -q "l_String_toByteArray___boxed" "$TMP/boxed_ref.syms"; then
  echo "FAIL: BoxedWrapperRef.o did not reference l_String_toByteArray___boxed as expected" >&2
  cat "$TMP/boxed_ref.syms" >&2
  exit 1
fi
if ! grep -q "l_instDecidableEqString___boxed" "$TMP/boxed_ref.syms"; then
  echo "FAIL: BoxedWrapperRef.o did not reference l_instDecidableEqString___boxed as expected" >&2
  cat "$TMP/boxed_ref.syms" >&2
  exit 1
fi

cat > "$TMP/boxed_ref_main.c" <<'EOF'
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int32_t rc; uint16_t cs_sz; uint8_t other, tag; } O;
typedef struct { O h; O *f[]; } Ctor;
typedef struct { O h; size_t size, cap; O *f[]; } Arr;

#define SC(o) ((uintptr_t)(o) & 1)
#define BOX(n) ((O *)(uintptr_t)(((size_t)(n) << 1) | 1))

void rt_stop(const char *s) { fprintf(stderr, "boxed_ref stop: %s\n", s); exit(3); }
void *rt_malloc(size_t n) { void *p = malloc(n ? n : 8); if (!p) rt_stop("oom"); return p; }
void rt_free(void *p) { free(p); }
int32_t rt_utf8_strict(uint32_t a, uint32_t b, uint32_t c, uint32_t d, size_t n) {
  (void)a; (void)b; (void)c; (void)d; (void)n; rt_stop("utf8"); return 0;
}

extern O *lean_alloc_object(size_t);
extern O *lean_mk_string_unchecked(const char *, size_t, size_t);
extern void lean_dec_ref_cold(O *o);

O *lean_system_platform_nbits(O *u) { (void)u; return BOX(64); }
uint8_t lean_system_platform_osx(O *u) { (void)u; return 1; }
uint8_t lean_system_platform_linux(O *u) { (void)u; return 0; }
uint8_t lean_system_platform_windows(O *u) { (void)u; return 0; }
uint8_t lean_system_platform_emscripten(O *u) { (void)u; return 0; }
O *lean_system_platform_target(O *u) { (void)u; return lean_mk_string_unchecked("freestanding", 12, 12); }
O *lean_version_get_major(O *u) { (void)u; return BOX(4); }
O *lean_version_get_minor(O *u) { (void)u; return BOX(38); }
O *lean_version_get_patch(O *u) { (void)u; return BOX(0); }
uint8_t lean_version_get_is_release(O *u) { (void)u; return 1; }
O *lean_version_get_special_desc(O *u) { (void)u; return lean_mk_string_unchecked("", 0, 0); }
O *lean_get_githash(O *u) { (void)u; return lean_mk_string_unchecked("", 0, 0); }
O *lean_cstr_to_nat(const char *s) { (void)s; return BOX(0); }
O *lean_nat_pow(O *a, O *b) {
  size_t base = SC(a) ? ((uintptr_t)a >> 1) : 0;
  size_t exp = SC(b) ? ((uintptr_t)b >> 1) : 0;
  size_t acc = 1;
  while (exp--) acc *= base;
  return BOX(acc & (((size_t)1 << 63) - 1));
}
O *lean_string_of_usize(size_t n) {
  char buf[32];
  int len = snprintf(buf, sizeof(buf), "%zu", n);
  return lean_mk_string_unchecked(buf, (size_t)len, (size_t)len);
}
O *lean_array_mk(O *list) {
  size_t n = 0;
  for (O *c = list; !SC(c); c = ((Ctor *)c)->f[1]) n++;
  Arr *a = (Arr *)lean_alloc_object(sizeof(Arr) + n * sizeof(O *));
  a->h.rc = 1; a->h.cs_sz = 0; a->h.other = 0; a->h.tag = 246;
  a->size = n; a->cap = n;
  size_t i = 0;
  for (O *c = list; !SC(c); c = ((Ctor *)c)->f[1]) {
    O *elem = ((Ctor *)c)->f[0];
    if (!SC(elem) && elem->rc > 0) elem->rc++;
    a->f[i++] = elem;
  }
  lean_dec_ref_cold(list);
  return &a->h;
}

extern O *runtime_initialize_BoxedWrapperRef(uint8_t builtin);
extern uint64_t boxed_wrapper_ref_check(uint8_t tag);

int main(void) {
  O *res = runtime_initialize_BoxedWrapperRef(1);
  if (!res || res->tag != 0) { fprintf(stderr, "FAIL: init BoxedWrapperRef\n"); return 1; }
  lean_dec_ref_cold(res);
  uint64_t got = boxed_wrapper_ref_check(5);
  if (got != 112) {
    fprintf(stderr, "FAIL: boxed_wrapper_ref_check returned %llu (expected 112)\n",
            (unsigned long long)got);
    return 1;
  }
  printf("boxed_wrapper_ref: PASS (result=112, linked without libInit.a)\n");
  return 0;
}
EOF

"${CC_CMD[@]}" "${LINK_FLAGS[@]}" \
  "$TMP/boxed_ref_main.c" "$TMP/BoxedWrapperRef.o" "$TMP"/init-objs/*.o "$TMP/minirt.o" \
  -o "$TMP/boxed_wrapper_ref"
"$TMP/boxed_wrapper_ref"
echo "=== ALL MINI-RT & FREESTANDING INIT CHECKS PASSED ==="
