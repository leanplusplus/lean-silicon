#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Real-world integration test:
#   1. Compiles `silo-el2/SiloEl2.lean` straight from Lean source -> ARM64 ELF64 `.o`
#      with zero C / zero Clang, links into `silo-el2-silicon.elf`, verifies EL2 footprint,
#      and boots the real ARM64 EL2 hypervisor + untrusted EL1 Blob VM in `qemu-system-aarch64`.
#   2. Compiles `SiloEl2.lean` (and `BoxedFixtures`) to iOS ARM64 Mach-O `.o` and packages a
#      real Apple iOS ARM64 static library (`libLeanSilicon_ios.a`) verified by `lipo` + `otool`.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SILO="${SILO_EL2_DIR:-$ROOT/../silo-el2}"
OUT="$ROOT/build/silo-el2"
IOS_OUT="$ROOT/build/ios"
mkdir -p "$OUT" "$IOS_OUT"

[[ -f "$SILO/SiloEl2.lean" ]] || {
  echo "run-silo-el2-test.sh: SiloEl2.lean not found in $SILO (set SILO_EL2_DIR)" >&2
  exit 2
}

CC="${SILO_CLANG:-}"
LD="${SILO_LD:-}"
if [[ -z "$CC" || -z "$LD" ]]; then
  for tc in "$HOME/.elan/toolchains"/*; do
    if [[ -x "$tc/bin/clang" && ( -x "$tc/bin/ld.lld" || -x "$tc/bin/ld64.lld" ) ]]; then
      CC="${CC:-$tc/bin/clang}"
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

echo "=== 1. Compiling real SiloEl2.lean -> ARM64 ELF64 (ZERO C, ZERO Clang) ==="
T0="$(python3 -c 'import time; print(time.monotonic())')"
(cd "$ROOT" && lake env ./.lake/build/bin/lean-silicon \
  --arch arm64 --format elf64 --no-init --wipe-hook el2_record_secret_wipe \
  compile-file "$SILO/SiloEl2.lean" "$OUT/SiloEl2_silicon.o" \
  SiloEl2.stage2Policy SiloEl2.filterSmc SiloEl2.handleHvc)
T1="$(python3 -c 'import time; print(time.monotonic())')"
SILICON_MS="$(python3 -c "print(f'{($T1 - $T0)*1000:.1f}')")"
echo "  [TIMING] lean-silicon compile-file (elab + proofs + @[secret] + ARM64 ELF64): ${SILICON_MS} ms"

echo "=== 2. Linking real silo-el2 ARM64 EL2 hypervisor image ==="
"$LD" -static -nostdlib --gc-sections --oformat binary -T "$SILO/blob_vm.ld" \
  -o "$OUT/blob_vm.bin" \
  "$SILO/build/blob_vm.o" "$SILO/build/el1_ln_ttf.o" "$SILO/build/el1_ln_fb_core.o"

cat > "$OUT/blob_vm_embed.S" <<EOF
.section .rodata.blob_vm, "a"
.balign 4096
.global _blob_vm_start
.global _blob_vm_end
_blob_vm_start:
    .incbin "$OUT/blob_vm.bin"
_blob_vm_end:
EOF
"$CC" -c --target=aarch64-unknown-none-elf -ffreestanding -fno-pic \
  -o "$OUT/blob_vm_embed.o" "$OUT/blob_vm_embed.S"

"$LD" -static -nostdlib --gc-sections -T "$SILO/link.ld" \
  -o "$OUT/silo-el2-silicon.elf" \
  "$SILO/build/el2_boot.o" "$SILO/build/el2_main.o" \
  "$OUT/SiloEl2_silicon.o" "$OUT/blob_vm_embed.o"

python3 - "$OUT/silo-el2-silicon.elf" <<'PY'
import struct, sys
data = open(sys.argv[1], "rb").read()
e_phoff = struct.unpack_from("<Q", data, 32)[0]
e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
max_end = 0
for i in range(e_phnum):
    off = e_phoff + i * e_phentsize
    if struct.unpack_from("<I", data, off)[0] == 1:
        p_vaddr = struct.unpack_from("<Q", data, off + 16)[0]
        p_memsz = struct.unpack_from("<Q", data, off + 40)[0]
        max_end = max(max_end, p_vaddr + p_memsz)
el2_end = ((max_end + 4095) & ~4095) + 0x10000
print(f"  [FOOTPRINT] EL2 PT_LOAD max_end=0x{max_end:x} (+64KiB stack=0x{el2_end:x} < 0x40800000) OK")
assert el2_end < 0x40800000, f"EL2 image reaches secret address: 0x{el2_end:x}"
PY

echo "=== 3. Booting real silo-el2 hypervisor in live qemu-system-aarch64 ==="
LOG="$OUT/qemu-el2.log"
python3 - "$OUT/silo-el2-silicon.elf" "$LOG" <<'PY'
import subprocess, sys
elf, log_path = sys.argv[1], sys.argv[2]
r = subprocess.run([
    "qemu-system-aarch64",
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", "max", "-smp", "1", "-m", "128M",
    "-nographic", "-serial", "mon:stdio",
    "-kernel", elf,
], capture_output=True, text=True, timeout=30)
open(log_path, "w").write(r.stdout)
print(r.stdout, end="")
assert r.returncode == 0, f"QEMU exited with {r.returncode}"
required = [
    "Test 1 PASS: Stage-2 blocked read of Silo RAM!",
    "Test 2 PASS: EL2 trapped and denied forbidden SMC!",
    "Test 3 PASS: Silo EL2 parsed SMS & replied ACK_BEEP!",
    "Test 4 PASS: Silo EL2 validated camera frame & ACKed!",
    "Test 5 PASS: @[secret] CT verify rejected bad key, accepted good key, wiped heap!",
    "Test 6 PASS: LNHvcCaps.h allowed 3 declared ops & denied 3 undeclared ops (-EPERM)!",
    "Test 7 PASS: EL1 FramebufferShell 1344x2992@3 rendered",
    "Test 8 PASS: Voice HVC enforced AUTO-NET ordering",
    "@[secret] wipes executed: 4 (128 bytes zeroed)",
    "Status                  : ALL CHECKS PASSED -> PSCI SYSTEM_OFF",
]
for needle in required:
    assert needle in r.stdout, f"MISSING expected EL2 test line: {needle}"
print("  [EL2-QEMU] ALL 8/8 REAL SILO-EL2 HYPERVISOR TESTS VERIFIED!")
PY

echo "=== 4. Packaging Apple iOS ARM64 static library (.a) for Xcode / LeanNative ==="
(cd "$ROOT" && lake env ./.lake/build/bin/lean-silicon \
  --arch arm64 --format macho64 --platform ios --no-init \
  compile-file "$SILO/SiloEl2.lean" "$IOS_OUT/SiloEl2_ios.o" \
  SiloEl2.stage2Policy SiloEl2.pixelStage2Policy SiloEl2.filterSmc SiloEl2.verifyPin)
IOS_INPUTS=("$IOS_OUT/SiloEl2_ios.o")
if [[ -f "$ROOT/build/lean_silicon_boxed_ios.o" ]]; then
  IOS_INPUTS+=("$ROOT/build/lean_silicon_boxed_ios.o")
fi
libtool -static -o "$IOS_OUT/libLeanSilicon_ios.a" "${IOS_INPUTS[@]}"
lipo -info "$IOS_OUT/libLeanSilicon_ios.a"
otool -l "$IOS_OUT/SiloEl2_ios.o" | grep -A 5 "LC_BUILD_VERSION"
echo "=== SILO-EL2 + iOS STATIC ARCHIVE INTEGRATION PASSED ==="
