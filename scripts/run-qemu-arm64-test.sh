#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Link lean-silicon emitted AArch64 ELF64 objects into bare-metal images and execute on QEMU:
#   1. Default ARM64 LSE (`-M virt -cpu max`)
#   2. Strict ARMv8.0-A (`--march armv8.0-a` -> `-M virt -cpu cortex-a53`, verifying 0 LSE opcodes)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/build/qemu-arm64"
mkdir -p "$OUT"

CC="${SILO_CLANG:-}"
LD="${SILO_LD:-}"
CLANG_INC="${SILO_CLANG_INC:-}"
if [[ -z "$CC" || -z "$LD" ]]; then
  for tc in "$HOME/.elan/toolchains"/*; do
    if [[ -x "$tc/bin/clang" && ( -x "$tc/bin/ld.lld" || -x "$tc/bin/ld64.lld" ) ]]; then
      CC="${CC:-$tc/bin/clang}"
      CLANG_INC="${CLANG_INC:-$tc/include/clang}"
      if [[ -x "$tc/bin/ld.lld" ]]; then
        LD="${LD:-$tc/bin/ld.lld}"
      else
        ln -sf "$tc/bin/ld64.lld" "$OUT/ld.lld"
        LD="${LD:-$OUT/ld.lld}"
      fi
      break
    fi
  done
fi

[[ -x "$CC" ]] || { echo "run-qemu-arm64-test.sh: clang not found (set SILO_CLANG)" >&2; exit 2; }
[[ -x "$LD" ]] || { echo "run-qemu-arm64-test.sh: ld.lld not found (set SILO_LD)" >&2; exit 2; }
command -v qemu-system-aarch64 >/dev/null || { echo "run-qemu-arm64-test.sh: qemu-system-aarch64 not found" >&2; exit 2; }

"$CC" -c --target=aarch64-unknown-none-elf -march=armv8-a -ffreestanding -fno-pic \
  -o "$OUT/boot.o" "$ROOT/test-qemu-arm64/boot.S"
"$CC" -c --target=aarch64-unknown-none-elf -march=armv8-a -ffreestanding -nostdinc -isystem "$CLANG_INC" \
  -O2 -Wall -Wextra -Werror -fno-stack-protector -fno-pic -fno-builtin \
  -o "$OUT/harness.o" "$ROOT/test-qemu-arm64/harness.c"
"$CC" -c --target=aarch64-unknown-none-elf -march=armv8-a -ffreestanding -nostdinc -isystem "$CLANG_INC" \
  -O2 -Wall -Wextra -Werror -fno-stack-protector -fno-pic -fno-builtin \
  -o "$OUT/lean_rt.o" "$ROOT/test-qemu/lean_rt.c"

for mode in lse armv80; do
  if [[ "$mode" == "lse" ]]; then
    sfx=""
    cpu="max"
  else
    sfx="_v80"
    cpu="cortex-a53"
  fi
  elf="$OUT/silicon-arm64-$mode.elf"
  "$LD" -static -nostdlib -z max-page-size=0x1000 -T "$ROOT/test-qemu-arm64/link.ld" \
    -o "$elf" \
    "$OUT/boot.o" "$OUT/harness.o" "$OUT/lean_rt.o" \
    "$ROOT/build/lean_silicon_demo_arm64_elf$sfx.o" \
    "$ROOT/build/lean_silicon_boxed_arm64_elf$sfx.o" \
    "$ROOT/build/lean_silicon_zerocopy_prod_arm64_elf$sfx.o" \
    "$ROOT/build/lean_silicon_zerocopy_cons_arm64_elf$sfx.o"

  if [[ "$mode" == "armv80" ]]; then
    python3 - "$elf" \
      "$ROOT/build/lean_silicon_demo_arm64_elf_v80.o" \
      "$ROOT/build/lean_silicon_boxed_arm64_elf_v80.o" \
      "$ROOT/build/lean_silicon_zerocopy_prod_arm64_elf_v80.o" \
      "$ROOT/build/lean_silicon_zerocopy_cons_arm64_elf_v80.o" <<'PY'
import struct, sys
for path in sys.argv[1:]:
    b = open(path, "rb").read()
    assert b[:4] == b"\x7fELF", path
    shoff, = struct.unpack_from("<Q", b, 40)
    shnum, = struct.unpack_from("<H", b, 60)
    lse = 0
    for i in range(shnum):
        _, typ, flags, _, off, size = struct.unpack_from("<IIQQQQ", b, shoff + 64 * i)
        if typ != 1 or not (flags & 4):
            continue
        for (w,) in struct.iter_unpack("<I", b[off:off + size]):
            if (w & 0x3B200C00) == 0x38200000 or (w & 0x3FA07C00) == 0x08A07C00:
                lse += 1
    assert lse == 0, f"FORBIDDEN LSE opcode(s) ({lse}) found in {path}!"
print("  [ARMV80-AUDIT] 0 LSE opcodes across linked Cortex-A53 ELF and all --march armv8.0-a objects")
PY
    if command -v objdump >/dev/null 2>&1; then
      objdump -d "$ROOT/build/lean_silicon_zerocopy_prod_arm64_elf_v80.o" \
                 "$ROOT/build/lean_silicon_zerocopy_cons_arm64_elf_v80.o" > "$OUT/zerocopy_v80.dis"
      if grep -iE '\b(ldadd|ldclr|ldeor|ldset|ldsmax|ldsmin|ldumax|ldumin|swp|cas|ldapr)[a-z]*\b' "$OUT/zerocopy_v80.dis" >/dev/null; then
        echo "FAIL: objdump found LSE mnemonic in --march armv8.0-a zero-copy objects!" >&2
        exit 1
      fi
      echo "  [ARMV80-OBJDUMP] objdump -d confirmed 0 LSE mnemonics in zero-copy v8.0 objects"
    fi
  fi

  echo "=== Running QEMU AArch64 (-M virt -cpu $cpu) ==="
  qemu-system-aarch64 \
    -M virt -accel tcg -cpu "$cpu" -m 128M \
    -display none -monitor none -serial stdio -no-reboot \
    -semihosting-config enable=on,target=native \
    -kernel "$elf"
done
