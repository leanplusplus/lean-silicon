#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Link lean-silicon emitted x86-64 ELF64 objects into a bare-metal PVH image and execute on QEMU.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/build/qemu"
mkdir -p "$OUT"

# Locate clang + ld.lld (from Lean's bundled LLVM toolchain or environment overrides)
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

[[ -x "$CC" ]] || { echo "run-qemu-test.sh: clang not found (set SILO_CLANG)" >&2; exit 2; }
[[ -x "$LD" ]] || { echo "run-qemu-test.sh: ld.lld not found (set SILO_LD)" >&2; exit 2; }

EXTRA_OBJS=("$@")

"$CC" -c --target=x86_64-unknown-none-elf -ffreestanding -fno-pic -o "$OUT/boot.o" "$ROOT/test-qemu/boot.S"
"$CC" -c --target=x86_64-unknown-none-elf -ffreestanding -nostdinc -isystem "$CLANG_INC" \
  -O2 -Wall -Wextra -Werror -fno-stack-protector -mno-red-zone -fno-pic -fno-builtin \
  -mno-sse -mno-sse2 -mno-mmx \
  -o "$OUT/harness.o" "$ROOT/test-qemu/harness.c"
"$CC" -c --target=x86_64-unknown-none-elf -ffreestanding -nostdinc -isystem "$CLANG_INC" \
  -O2 -Wall -Wextra -Werror -fno-stack-protector -mno-red-zone -fno-pic -fno-builtin \
  -mno-sse -mno-sse2 -mno-mmx \
  -o "$OUT/lean_rt.o" "$ROOT/test-qemu/lean_rt.c"

"$LD" -static -nostdlib -z max-page-size=0x1000 -T "$ROOT/test-qemu/link.ld" \
  -o "$OUT/silicon-test.elf" \
  "$OUT/boot.o" "$OUT/harness.o" "$OUT/lean_rt.o" \
  "$ROOT/build/lean_silicon_demo.o" "$ROOT/build/lean_silicon_boxed.o" \
  "$ROOT/build/lean_silicon_zerocopy_prod.o" "$ROOT/build/lean_silicon_zerocopy_cons.o" \
  "${EXTRA_OBJS[@]+"${EXTRA_OBJS[@]}"}"

set +e
qemu-system-x86_64 \
  -machine q35 -accel tcg -cpu max -m 128M \
  -display none -monitor none -serial stdio -no-reboot \
  -device isa-debug-exit,iobase=0xf4,iosize=0x04 \
  -kernel "$OUT/silicon-test.elf"
status=$?
set -e

if [[ $((status % 2)) -eq 1 && "$status" -ge 33 ]]; then
  rc=$(((status - 33) / 2))
  exit "$rc"
fi
echo "run-qemu-test.sh: unexpected QEMU exit status $status" >&2
exit 100
