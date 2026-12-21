#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Generic native macOS ARM64 Objective-C / AAPCS64 HFA / Block ABI / AppKit verification test.
# ZERO .c files, ZERO .m files, ZERO Clang invocations:
#   normal .lean files -> lean-silicon compile-file (ImpureBridge) -> ARM64 Mach-O .o -> xcrun ld64 -> native execution.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/build/test-objc"
SILICON="${LEAN_SILICON:-$ROOT/.lake/build/bin/lean-silicon}"
SDK="$(xcrun --sdk macosx --show-sdk-path)"

mkdir -p "$OUT"

echo "=== [1/4] Compiling normal .lean files directly to ARM64 Mach-O via lean-silicon (ZERO .m / ZERO Clang) ==="
"$SILICON" --arch arm64 --format macho64 --platform macos --minos 14.0 \
  --no-init --no-main --no-boxed \
  compile-file "$ROOT/test-objc/ObjCDemo.lean" "$OUT/objc_demo.o"

"$SILICON" --arch arm64 --format macho64 --platform macos --minos 14.0 \
  --no-init --no-main --no-boxed \
  compile-file "$ROOT/test-objc/DynPlugin.lean" "$OUT/dyn_plugin.o"

echo "=== [2/4] Auditing Mach-O sections & zero libleanrt undefined symbols ==="
otool -l "$OUT/objc_demo.o" | grep -E 'sectname __(text|const|data|mod_init_func|objc_data|objc_const|objc_classlist|objc_imageinfo)'
nm -g "$OUT/objc_demo.o" | grep -E '(_main|_OBJC_CLASS_\$_LSSiliconStatic|_ls_demo_register_widget)'
if nm -u "$OUT/objc_demo.o" "$OUT/dyn_plugin.o" | grep -q '_lean_'; then
  echo "FAIL: unexpected _lean_* undefined symbol in freestanding ObjC objects:"
  nm -u "$OUT/objc_demo.o" "$OUT/dyn_plugin.o" | grep '_lean_'
  exit 1
fi
echo "OK: 0 _lean_* undefined symbols in objc_demo.o & dyn_plugin.o"

echo "=== [3/4] Linking with Apple ld64 directly (ZERO clang, ZERO .c, ZERO .m) ==="
xcrun ld \
  -arch arm64 \
  -platform_version macos 14.0 14.0 \
  -syslibroot "$SDK" \
  -o "$OUT/objc-demo-test" \
  "$OUT/objc_demo.o" \
  -framework Foundation \
  -framework AppKit \
  -lobjc \
  -lSystem

BUNDLE="$OUT/DynPlugin.bundle"
mkdir -p "$BUNDLE/Contents/MacOS"
xcrun ld \
  -bundle \
  -arch arm64 \
  -platform_version macos 14.0 14.0 \
  -syslibroot "$SDK" \
  -o "$BUNDLE/Contents/MacOS/DynPlugin" \
  "$OUT/dyn_plugin.o" \
  -framework Foundation \
  -framework AppKit \
  -lobjc \
  -lSystem

cat > "$BUNDLE/Contents/Info.plist" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>CFBundleExecutable</key>
  <string>DynPlugin</string>
  <key>CFBundleIdentifier</key>
  <string>org.leansilicon.test.dynplugin</string>
  <key>CFBundlePackageType</key>
  <string>BNDL</string>
  <key>NSPrincipalClass</key>
  <string>LSSiliconPlugin</string>
</dict>
</plist>
PLIST

echo "=== [4/4] Executing native Apple Silicon ARM64 ObjC test binary (loading zero-.m DynPlugin.bundle) ==="
LS_DYN_PLUGIN_BUNDLE_PATH="$BUNDLE" "$OUT/objc-demo-test"
echo "=== ALL NATIVE OBJC / HFA / BLOCK / APPKIT TESTS PASSED ==="
