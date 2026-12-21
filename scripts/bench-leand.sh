#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SILICON="$ROOT/.lake/build/bin/lean-silicon"
LEAND="$ROOT/.lake/build/bin/leand"
SYSROOT="$(lean --print-prefix)"
LEAN_LIB="$SYSROOT/lib/lean"

if [ ! -x "$SILICON" ] || [ ! -x "$LEAND" ]; then
  lake build lean-silicon leand
fi

TMPDIR="$(mktemp -d)"
trap 'kill "${DAEMON_PID:-}" 2>/dev/null || true; rm -rf "$TMPDIR"' EXIT

cat > "$TMPDIR/harness_standalone.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

extern uint64_t bench_compute(uint64_t x);

int main(void) {
  printf("%llu\n", (unsigned long long)bench_compute(10));
  return 0;
}
EOF

cc -O2 -mmacosx-version-min=14.0 -c "$TMPDIR/harness_standalone.c" -o "$TMPDIR/harness_standalone.o"

cat > "$TMPDIR/harness.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_object* initialize_BenchMod(uint8_t builtin);
extern uint64_t bench_compute(uint64_t x);

int main(void) {
  lean_initialize_runtime_module();
  lean_object* res = initialize_BenchMod(1);
  if (lean_io_result_is_error(res)) { lean_io_result_show_error(res); return 1; }
  lean_dec_ref(res);
  printf("%llu\n", (unsigned long long)bench_compute(10));
  return 0;
}
EOF

cc -O2 -mmacosx-version-min=14.0 -I"$SYSROOT/include" -c "$TMPDIR/harness.c" -o "$TMPDIR/harness.o"

write_src() {
  local mult="$1"
  cat > "$TMPDIR/BenchMod.lean" <<EOF
def helperA (x : UInt64) : UInt64 :=
  let y : UInt64 := x * 13 + 7
  y ^^^ (x >>> 2)
def helperB (x : UInt64) : UInt64 := helperA x + helperA (x + 1)
def helperC (n : UInt64) (acc : UInt64) : UInt64 :=
  if h : n == 0 then acc else helperC (n - 1) (acc + helperB n)
termination_by n.toNat
decreasing_by
  have hne : n ≠ 0 := by intro heq; simp [heq] at h
  have hpos : 0 < n.toNat := Nat.pos_of_ne_zero (fun hz => hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
  simp [UInt64.toNat_sub, UInt64.toNat_ofNat]; omega

@[export bench_compute]
def benchCompute (x : UInt64) : UInt64 :=
  let m : UInt64 := $mult
  helperC x 0 + x * m
EOF
}

write_src 1

echo "=== [1/4] Verify --target triples ==="
for triple in \
  arm64-apple-darwin \
  arm64-apple-ios16.0 \
  arm64-apple-ios17.0-simulator \
  arm64-apple-ios17.0-macabi \
  x86_64-unknown-none-elf \
  aarch64-unknown-none-elf; do
  "$SILICON" --target "$triple" --mod-name BenchMod --quiet compile-file "$TMPDIR/BenchMod.lean" "$TMPDIR/test_${triple}.o"
done

echo "=== [2/4] Cold baseline: lean -> .c -> clang -O2 vs lean-silicon ==="
python3 - "$TMPDIR" "$SILICON" "$SYSROOT" <<'PY'
import subprocess, time, sys
tmp, silicon, sysroot = sys.argv[1], sys.argv[2], sys.argv[3]

t0 = time.perf_counter()
subprocess.run(["lean", "-R", tmp, "-c", f"{tmp}/BenchMod.c", f"{tmp}/BenchMod.lean"], check=True)
t1 = time.perf_counter()
subprocess.run(["cc", "-O2", f"-I{sysroot}/include", "-c", f"{tmp}/BenchMod.c", "-o", f"{tmp}/BenchMod_c.o"], check=True)
t2 = time.perf_counter()
print(f"  cold lean -c + clang -O2: {(t2-t0)*1000:.1f} ms (lean={(t1-t0)*1000:.1f} ms, clang={(t2-t1)*1000:.1f} ms)")

t3 = time.perf_counter()
subprocess.run([silicon, "--target", "arm64-apple-darwin", "--mod-name", "BenchMod", "--quiet",
                "compile-file", f"{tmp}/BenchMod.lean", f"{tmp}/BenchMod_cold.o"], check=True)
t4 = time.perf_counter()
print(f"  cold lean-silicon:        {(t4-t3)*1000:.1f} ms")
PY

echo "=== [3/4] Warm leand incremental edit-to-.o and edit-to-binary (TCP + stdio) ==="
python3 - "$TMPDIR" "$LEAND" "$LEAN_LIB" <<'PY'
import json, socket, subprocess, time, sys

tmp, leand, lean_lib = sys.argv[1], sys.argv[2], sys.argv[3]
src_path = f"{tmp}/BenchMod.lean"
obj_path = f"{tmp}/BenchMod_warm.o"
bin_path = f"{tmp}/bench_bin"

def write_src(mult):
    with open(src_path, "w") as f:
        f.write(f"""def helperA (x : UInt64) : UInt64 :=
  let y : UInt64 := x * 13 + 7
  y ^^^ (x >>> 2)
def helperB (x : UInt64) : UInt64 := helperA x + helperA (x + 1)
def helperC (n : UInt64) (acc : UInt64) : UInt64 :=
  if h : n == 0 then acc else helperC (n - 1) (acc + helperB n)
termination_by n.toNat
decreasing_by
  have hne : n ≠ 0 := by intro heq; simp [heq] at h
  have hpos : 0 < n.toNat := Nat.pos_of_ne_zero (fun hz => hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
  simp [UInt64.toNat_sub, UInt64.toNat_ofNat]; omega

@[export bench_compute]
def benchCompute (x : UInt64) : UInt64 :=
  let m : UInt64 := {mult}
  helperC x 0 + x * m
""")

# Start warm leand over TCP on ephemeral port 0
proc = subprocess.Popen([leand, "--port", "0"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
ready = proc.stdout.readline().strip()
print(f"  daemon: {ready}")
port = int(ready.rsplit(":", 1)[1])

def rpc(req):
    t0 = time.perf_counter()
    with socket.create_connection(("127.0.0.1", port), timeout=10) as s:
        s.sendall((json.dumps(req) + "\n").encode())
        buf = b""
        while b"\n" not in buf:
            chunk = s.recv(65536)
            if not chunk:
                break
            buf += chunk
    dt = (time.perf_counter() - t0) * 1000.0
    return json.loads(buf.decode()), dt

try:
    write_src(1)
    # Prime warm cache (first request)
    r0, wall0 = rpc({"cmd": "compile-file", "file": src_path, "out": obj_path,
                     "modName": "BenchMod", "target": "arm64-apple-darwin"})
    assert r0["ok"], r0
    print(f"  leand prime (cacheHit={r0['cacheHit']}): wall={wall0:.1f} ms (elab={r0['elabMs']} ir={r0['irMs']} emit={r0['emitMs']})")

    # 5 warm incremental edits -> .o ONLY
    obj_times = []
    for k in range(2, 7):
        write_src(k)
        r, wall = rpc({"cmd": "compile-file", "file": src_path, "out": obj_path,
                       "modName": "BenchMod", "target": "arm64-apple-darwin"})
        assert r["ok"] and r["cacheHit"], r
        obj_times.append(wall)
        print(f"  warm edit #{k-1} -> .o:     wall={wall:.1f} ms (elab={r['elabMs']} ir={r['irMs']} emit={r['emitMs']}, {r['bytes']} B)")

    # 3 warm incremental edits -> .o + link -> execute binary (freestanding/standalone + full Lean runtime)
    import os
    ld_bin = "ld"
    for cand in [
        os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/ld64.lld"),
        os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/ld64.lld"),
        os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/ld64.lld"),
    ]:
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            ld_bin = cand
            break
    sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
    standalone_link = [ld_bin, "-o", bin_path, "-arch", "arm64", "-platform_version", "macos", "14.0", "14.0",
                       "-dead_strip", "-syslibroot", sdk, f"{tmp}/harness_standalone.o", obj_path, "-lSystem"]
    bin_times = []
    base_val = None
    for k in [10, 20, 30, 40]:
        write_src(k)
        r, wall = rpc({"cmd": "compile-file", "file": src_path, "out": obj_path,
                       "modName": "BenchMod", "target": "arm64-apple-darwin",
                       "emitInit": False, "emitMain": False,
                       "linkCmd": standalone_link})
        assert r["ok"] and r["cacheHit"], r
        out_val = int(subprocess.check_output([bin_path], text=True).strip())
        if base_val is None:
            base_val = out_val - 10 * k
        else:
            assert out_val == base_val + 10 * k, f"got {out_val}, expected {base_val + 10 * k}"
        bin_times.append(wall)
        print(f"  warm edit (mult={k}) -> bin: wall={wall:.1f} ms (elab={r['elabMs']} ir={r['irMs']} emit={r['emitMs']} link={r['linkMs']}) -> ran={out_val} OK")

    # Also verify full Lean-runtime link (with initialize_BenchMod + libleanshared.dylib)
    rt_bin = f"{tmp}/bench_rt_bin"
    rt_link = [ld_bin, "-o", rt_bin, "-arch", "arm64", "-platform_version", "macos", "14.0", "14.0",
               "-syslibroot", sdk, f"{tmp}/harness.o", obj_path,
               f"-L{lean_lib}", "-lleanshared", "-lSystem", "-rpath", lean_lib]
    write_src(50)
    r_rt, wall_rt = rpc({"cmd": "compile-file", "file": src_path, "out": obj_path,
                         "modName": "BenchMod", "target": "arm64-apple-darwin",
                         "linkCmd": rt_link})
    assert r_rt["ok"] and r_rt["cacheHit"], r_rt
    out_rt = int(subprocess.check_output([rt_bin], text=True).strip())
    assert out_rt == base_val + 10 * 50, f"got {out_rt}, expected {base_val + 500}"
    print(f"  warm edit (mult=50) -> full-Lean-rt bin: wall={wall_rt:.1f} ms (elab={r_rt['elabMs']} ir={r_rt['irMs']} emit={r_rt['emitMs']} link={r_rt['linkMs']}) -> ran={out_rt} OK")

    med_o = sorted(obj_times)[len(obj_times)//2]
    med_b = sorted(bin_times)[len(bin_times)//2]
    print(f"  SUMMARY ({os.path.basename(ld_bin)}): median warm edit-to-.o = {med_o:.1f} ms | median warm edit-to-binary = {med_b:.1f} ms")
    assert med_o < 100.0, f"FAIL: median edit-to-.o {med_o:.1f} ms >= 100 ms"
    assert med_b < 100.0, f"FAIL: median edit-to-binary {med_b:.1f} ms >= 100 ms"

    ping, _ = rpc({"cmd": "ping"})
    print(f"  ping: {ping}")
    rpc({"cmd": "quit"})
finally:
    try:
        proc.wait(timeout=3)
    except subprocess.TimeoutExpired:
        proc.terminate()
        proc.wait(timeout=3)
PY

echo "=== [4/4] Verify leand --connect CLI client ==="
"$LEAND" --port 18744 > "$TMPDIR/leand2.log" 2>&1 &
DAEMON_PID=$!
sleep 0.3
"$LEAND" --connect 18744 ping
"$LEAND" --connect 18744 --target arm64-apple-darwin --mod-name BenchMod compile-file "$TMPDIR/BenchMod.lean" "$TMPDIR/cli_out.o"
"$LEAND" --connect 18744 quit
wait "$DAEMON_PID" || true
DAEMON_PID=""

echo "=== LEAND <100MS BENCHMARK & --TARGET VERIFICATION PASSED ==="
