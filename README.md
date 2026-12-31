# `lean-silicon`

An AGPL-3.0-or-later, upstream-compatible native multi-ISA compiler backend for Lean 4, grounded directly in open formal CPU models (**Anthropic `rattle`** for x86-64 and **Google DeepMind `arm64-semantics`** for ARM64, with `riscv-zkvm` planned in Phase 3).

## Capabilities (x86-64 ELF64 + ARM64 Mach-O / ELF64)
- **Shared `LowIR` & Register Allocator** (`LeanSilicon/LowIR/{AST,Check}.lean`, `LeanSilicon/RegAlloc/LinearScan.lean`): typed SSA block-argument IR with explicit `@[secret]` DOIT enforcement (rejecting secret-dependent branches, secret-indexed memory accesses, and variable-time ops), atomic RC primitives, and exact CFG dataflow liveness parameterized by target ABI.
- **Formal x86-64 backend** (`LeanSilicon/Target/X86/{ABI,Lower,Emit}.lean`, `LeanSilicon/Object/ELF64.lean`): lowers `LowIR` → `X86.Instr`, serializes machine code strictly through Rattle's proved-round-trip `X86.encode` with monotonic branch relaxation, emits zeroed caller-saved registers + local stack wipe on `@[secret]` functions, and writes standalone ELF64 `.o` object files (`.text`, `.rodata`, `.data`, `.bss`, `.rela.text`, `.rela.data`).
- **Formal ARM64 backend** (`LeanSilicon/Target/ARM64/{ABI,Lower,Emit}.lean`, `LeanSilicon/Object/MachO64.lean`, `LeanSilicon/Object/ELF64.lean`): AAPCS64 + Apple Darwin ARM64 ABI (reserves `x18`, maintains 16-byte `sp` and `(x29, x30)` frame chain, LSE `LDADDAL`/`SWPAL` atomics by default, zeroed `x1..x17` + local stack wipe on `@[secret]` functions), serializes every 32-bit word via DeepMind's `Arm64.encode` with `Arm64.decode` round-trip verification, and emits both **Mach-O 64-bit `.o`** (macOS / iOS / iOS Simulator via `LC_BUILD_VERSION`) and **AArch64 ELF64 `.o`** (Linux / Android / bare-metal `silo-el2`). Zero Clang/LLVM in codegen.
  - **ARMv8.0-A mode** (`--march armv8.0-a`, `LeanSilicon/Target/ARM64/March.lean`): for cores without LSE such as Cortex-A53/A72/A73. Atomics become `LDAXR`/`STLXR` retry loops ending in `DMB ISH`, and the compile fails on any instruction not on the v8.0 allowlist. `Verify/Arm64ExclAtomicsProof.lean` proves the loops give the same memory and result as `LDADDAL`/`SWPAL` for every finite `STLXR` failure schedule, on one thread; the model has no exclusive monitor or weak memory, so ordering between cores is not proved. `March.lean` argues it, and `scripts/run-litmus-test.sh` checks it with herd7 for a bounded number of retries.
- **Frontend** (`LeanSilicon/Frontend/{ImpureBridge,LeanCompat}.lean`): whole-module and standalone-file (`compile-file <File.lean>` via in-process `Elab.runFrontend`) direct extraction from Lean 4.38 `LCNF.Decl .impure` / `Environment` (zero patches to `lean4`), supporting both unboxed/`@[secret]` kernels (`--no-init`, `--wipe-hook <sym>`) and **general boxed Lean 4** under the exact 64-bit `lean.h` ABI:
  - Heap & stack-local (`@*`) constructors, `lean_obj_tag` dispatch, exact `lean_object`/`lean_ctor_object` field offsets, `box`/`unbox` (heap-boxed `UInt64`/`USize` + tagged scalars).
  - Full reference counting (`inc`/`dec`/`del`/`isShared`, ST fast path + MT atomic inc + `lean_dec_ref_cold`) and FBIP (`reset`/`reuse`).
  - Closures (`pap`, `lean_apply_1..16`, `lean_apply_m`, `>16`-arg boxed array ABI, partial/exact/over-application).
  - Inline `lean.h` fast paths + `@[extern]` C dispatch for `Nat`, `Array` (including exclusive in-place and shared COW `set`), `ByteArray`, `String`, and `IO` (`RealWorld` void param stripping).
  - Static persistent `SimpleGroundExpr` globals, closed-term `lean_*_once` cells, and whole-module `initialize_<Mod>` generation (`lean-silicon compile-module`).
- **Verification**:
  - **Formal ISA differential simulation (both ISAs!)** (`LeanSilicon/Verify/{X86Sim,BoxedSim,Arm64Sim}.lean`, `LeanSilicon/Test/{Main,SecretFixtures,BoxedFixtures}.lean`): executes emitted bytes directly on **Anthropic Rattle `X86`** AND **Google DeepMind `Arm64.Trusted.ISA`** — verifying `@[secret]` ABI/register/stack-wipe/constant-step properties (including `@[secret]` `@*` stack-allocated `VaultKey` PIN verification: exact 220-step match/mismatch parity, `x1..x17` zeroed, `x18` preserved, 0 bytes stack residue) and full linked 55-function general boxed Lean 4 modules with zero-leak RC tracking (`liveAllocs = 0`).
  - **Mechanized end-to-end proof** (`LeanSilicon/Verify/CtEq4Proof.lean`): kernel-checked theorem (`ctEq4_compiled_bytes_correct`, 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) proving the exact 222-byte `.text` emitted by `compileFunc ctEq4LowIR` computes `LeanSilicon.Test.Fixtures.ctEq4` on Rattle's `X86` model (via `X86.encodeDecodes` and `X86.subsetMonotone`), preserves SysV AMD64 ABI, zeroes all 8 caller-saved registers, and zeroes its local stack frame.
  - **Binary constant-time gate**: audited with `lean-bincheck sail-audit --strict` (clean `@[secret]` functions pass 6/6; leaky control rejected with `secret-branch`).
  - **Real bare-metal ARM64 EL2 hypervisor (`silo-el2`) + iOS static archive** (`scripts/run-silo-el2-test.sh`): compiles `silo-el2/SiloEl2.lean` straight from Lean source to AArch64 ELF64 `.o` (zero C, zero Clang, ~206 ms vs ~263 ms for `lean -c + clang -O2`), links with `el2_boot.o` + `el2_main.o` + EL1 Blob VM (`blob_vm.bin`), boots live at `CurrentEL=2` in `qemu-system-aarch64` passing all 8/8 real EL1/EL2 tests (Stage-2 fault block, SMC trap, Modem/Camera/Vault/Caps/FB/Voice HVCs, and 4 `@[secret]` wipes / 128 bytes zeroed), and packages Apple iOS ARM64 Mach-O objects into `build/ios/libLeanSilicon_ios.a` via `libtool -static` (`LC_BUILD_VERSION` `PLATFORM_IOS = 2`, `minos 16.0`).
  - **Real Apple Silicon macOS execution against `libleanshared.dylib`** (`test-macos/`, `scripts/run-macos-arm64-test.sh`): links emitted zero-Clang ARM64 Mach-O `.o` files directly against the host's real production `libleanshared.dylib` and executes all `@[secret]` and general boxed Lean 4 tests natively on Apple Silicon.
  - **Real x86-64 bare-metal QEMU execution** (`test-qemu/`, `scripts/run-qemu-test.sh`): links both scalar/`@[secret]` (`lean_silicon_demo.o`) and general boxed Lean 4 (`lean_silicon_boxed.o` against freestanding `lean.h`-ABI `test-qemu/lean_rt.c`) with `ld.lld` and executes them on `qemu-system-x86_64`, verifying exact Lean `#eval` agreement and `lean_rt_live_allocs() == 0`.

## Quick Start

```bash
# Build library, CLI, test suite, and kernel-check CtEq4Proof
lake build

# Run Rattle X86 + DeepMind Arm64 formal sims (secret + boxed Lean), proof-lock check, and emit .o files
lake env ./.lake/build/bin/lean-silicon-test

# Compile a declaration, whole boxed Lean module, or standalone .lean file to x86-64 ELF64, ARM64 Mach-O (macOS/iOS), or AArch64 ELF64
lake env ./.lake/build/bin/lean-silicon compile-module LeanSilicon.Test.BoxedFixtures build/boxed_x86.o
lake env ./.lake/build/bin/lean-silicon --arch arm64 --format macho64 --platform macos compile-module LeanSilicon.Test.BoxedFixtures build/boxed_macos.o
lake env ./.lake/build/bin/lean-silicon --arch arm64 --format macho64 --platform ios compile-module LeanSilicon.Test.BoxedFixtures build/boxed_ios.o
lake env ./.lake/build/bin/lean-silicon --arch arm64 --format elf64 --no-init --wipe-hook el2_record_secret_wipe compile-file ../silo-el2/SiloEl2.lean build/SiloEl2.o SiloEl2.stage2Policy SiloEl2.filterSmc SiloEl2.handleHvc

# Compile real silo-el2 hypervisor natively, boot in live qemu-system-aarch64 (8/8 EL1/EL2 tests), and package iOS .a archive
./scripts/run-silo-el2-test.sh

# ARM64 cores without LSE atomics (flag goes before the subcommand; `leand` takes it too)
lake env ./.lake/build/bin/lean-silicon --arch arm64 --format elf64 --march armv8.0-a compile-module LeanSilicon.Test.BoxedFixtures build/boxed_v80.o

# Link emitted ARM64 Mach-O .o files directly against real libleanshared.dylib and run on Apple Silicon macOS
./scripts/run-macos-arm64-test.sh

# Link emitted x86-64 ELF64 .o files and run on real qemu-system-x86_64
./scripts/run-qemu-test.sh
```

Licensed under GNU AGPL-3.0-or-later (see [LICENSE](LICENSE)). Vendored formal ISA models retain their upstream Apache-2.0 licenses and notices (`vendor/x86/LICENSE`, `vendor/x86/NOTICE*`, `vendor/arm64/LICENSE`). AI-assisted contributions are explicitly welcome; see [CONTRIBUTING.md](CONTRIBUTING.md).
