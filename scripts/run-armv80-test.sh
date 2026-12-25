#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# `--march armv8.0-a` through every ARM64 entry point: compile-module, compile-file, compile-mini,
# emit-mini-rt and leand (including its cache). Checks that v8.0 objects hold no LSE atomic words
# and do hold LDAXR/STLXR loops, and that the option is rejected where it does not apply.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
LS="$ROOT/.lake/build/bin/lean-silicon"
LEAND="$ROOT/.lake/build/bin/leand"
[[ -x "$LS" && -x "$LEAND" ]] || { echo "run-armv80-test.sh: run lake build first" >&2; exit 2; }
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

cat > "$TMP/atomics.mini.json" <<'EOF'
{"source":"Mini/V80.lean","secret":false,"globals":[],"arrays":[],"others":[],"functions":[{"name":"mini_v80","parameters":["x"],"seen":{"result":"uint64_t","parameters":["uint64_t"]},"body":[{"k":"give","val":{"k":"var","name":"x"}}]}]}
EOF
cat > "$TMP/V80Mod.lean" <<'EOF'
@[export v80_dup]
def dup (xs : List Nat) : List Nat × List Nat := (xs, 0 :: xs)
EOF

lake env python3 - "$LS" "$LEAND" "$TMP" <<'PY'
import json, socket, struct, subprocess, sys
ls, leand, tmp = sys.argv[1:]

def counts(path):
    """(LSE atomic words, load/store-exclusive words) in the executable sections of an ELF64 .o."""
    b = open(path, "rb").read()
    assert b[:4] == b"\x7fELF", path
    shoff, = struct.unpack_from("<Q", b, 40)
    shnum, = struct.unpack_from("<H", b, 60)
    lse = excl = 0
    for i in range(shnum):
        _, typ, flags, _, off, size = struct.unpack_from("<IIQQQQ", b, shoff + 64 * i)
        if typ != 1 or not flags & 4:
            continue
        for (w,) in struct.iter_unpack("<I", b[off:off + size]):
            lse += (w & 0x3B200C00) == 0x38200000 or (w & 0x3FA07C00) == 0x08A07C00
            excl += (w & 0x3FA00000) == 0x08000000 or (w & 0x3FE00000) == 0x08400000
    return lse, excl

base = [ls, "--arch", "arm64", "--format", "elf64", "--quiet"]
v80 = ["--march", "armv8.0-a"]
jobs = {
    "compile-module": (["--no-main"], ["compile-module", "LeanSilicon.Test.BoxedFixtures"], []),
    "compile-file": (["--no-main", "--mod-name", "V80Mod"], ["compile-file", f"{tmp}/V80Mod.lean"], []),
    "compile-mini": ([], ["compile-mini", f"{tmp}/atomics.mini.json"], []),
    "emit-mini-rt": ([], ["emit-mini-rt", "--small-nat"], []),
}
for name, (flags, cmd, _) in jobs.items():
    d, v = f"{tmp}/{name}.lse.o", f"{tmp}/{name}.v80.o"
    subprocess.run(base + flags + cmd + [d], check=True, stdout=subprocess.DEVNULL)
    subprocess.run(base + v80 + flags + cmd + [v], check=True, stdout=subprocess.DEVNULL)
    (dl, de), (vl, ve) = counts(d), counts(v)
    assert de == 0 and vl == 0 and ve == 2 * dl, (name, dl, de, vl, ve)
    if name == "compile-mini":
        assert open(d, "rb").read() == open(v, "rb").read(), "no atomics, so output must match"
    else:
        assert dl > 0, f"{name}: fixture has no atomics, so it tests nothing"
    print(f"  [OK] {name}: {dl} LSE atomics by default, {ve // 2} LDAXR/STLXR loops and 0 LSE with --march armv8.0-a")

def fails(args, what):
    r = subprocess.run(args, capture_output=True, text=True)
    assert r.returncode != 0, what
    print(f"  [OK] rejected: {what}")
fails([ls, "--arch", "x86_64"] + v80 + ["emit-mini-rt", f"{tmp}/x.o"], "--march on x86_64")
fails(base + ["--march", "armv9-z", "emit-mini-rt", f"{tmp}/x.o"], "unknown --march value")

proc = subprocess.Popen([leand, "--port", "0"], stdout=subprocess.PIPE, text=True)
port = int(proc.stdout.readline().strip().rsplit(":", 1)[1])
def rpc(req):
    with socket.create_connection(("127.0.0.1", port), timeout=60) as s:
        s.sendall((json.dumps(req) + "\n").encode())
        buf = b""
        while b"\n" not in buf:
            chunk = s.recv(65536)
            if not chunk: break
            buf += chunk
    return json.loads(buf)
try:
    # Same source each time: a cache key without the level would return the wrong object.
    want = {None: open(f"{tmp}/compile-file.lse.o", "rb").read(),
            "armv8.0-a": open(f"{tmp}/compile-file.v80.o", "rb").read()}
    for march in [None, "armv8.0-a", None, "armv8.0-a"]:
        out = f"{tmp}/leand.o"
        req = {"cmd": "compile-file", "file": f"{tmp}/V80Mod.lean", "out": out, "modName": "V80Mod",
               "target": "aarch64-unknown-linux-gnu", "emitMain": False}
        if march: req["march"] = march
        r = rpc(req)
        assert r["ok"], r
        assert open(out, "rb").read() == want[march], f"leand object differs from the CLI's ({march})"
    bad = rpc({**req, "target": "x86_64-unknown-linux-gnu"})
    assert not bad["ok"], bad
    cli = f"{tmp}/leand_cli.o"
    subprocess.run([leand, "--connect", str(port), "--target", "aarch64-unknown-linux-gnu", *v80, "--no-main",
                    "--mod-name", "V80Mod", "compile-file", f"{tmp}/V80Mod.lean", cli], check=True, stdout=subprocess.DEVNULL)
    assert open(cli, "rb").read() == want["armv8.0-a"]
    print("  [OK] leand: matches the CLI at both levels with alternating requests; x86_64 + march rejected")
    rpc({"cmd": "quit"})
finally:
    try: proc.wait(timeout=5)
    except subprocess.TimeoutExpired: proc.terminate()
PY
echo "=== ARMV8.0-A CLI + LEAND TESTS PASSED ==="
