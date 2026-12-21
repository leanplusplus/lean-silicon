/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Memory
public import Arm64.Trusted.ISA.Syntax

/-!
# ARM64 Byte-Addressable Little-Endian Virtual Memory (`Arm64.Mem`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Re-exports ISA-agnostic virtual memory (`Perm`, `VmMeta`, `Mem`,
  accessors, permission predicates, and mapping helpers) from `AsmCore.Memory` under `Arm64`, and
  adds AArch64 width-indexed load/store helpers (`readSized`, `writeSized`, `readSimdSized`,
  `writeSimdSized`) directly on `AsmCore.Mem` plus `SimdMemSize.bytes`.
-/

@[expose] public section

namespace AsmCore.Mem

open Arm64

/-- Read memory of `size` bytes (`B8`, `H16`, `W32`, `X64`), zero-extended or sign-extended to 64 bits. -/
def readSized {V : Type} (m : Mem V) (size : MemWidth) (signed : Bool) (addr : BitVec 64) : BitVec 64 :=
  match size with
  | .B8  =>
    let b := m.read8 addr
    if signed then b.signExtend 64 else b.zeroExtend 64
  | .H16 =>
    let h := m.read16 addr
    if signed then h.signExtend 64 else h.zeroExtend 64
  | .W32 =>
    let w := m.read32 addr
    if signed then w.signExtend 64 else w.zeroExtend 64
  | .X64 =>
    m.read64 addr

/-- Write memory of `size` bytes (`B8`, `H16`, `W32`, `X64`) from a 64-bit value. -/
def writeSized {V : Type} [VmMeta V] (m : Mem V) (size : MemWidth) (addr : BitVec 64) (val : BitVec 64) : Mem V :=
  match size with
  | .B8  => m.write8 addr (val.truncate 8)
  | .H16 => m.write16 addr (val.truncate 16)
  | .W32 => m.write32 addr (val.truncate 32)
  | .X64 => m.write64 addr val

/-- Read memory of `SimdMemSize` (`B8`, `H16`, `S32`, `D64`, `Q128`), zero-extended to 128 bits. -/
def readSimdSized {V : Type} (m : Mem V) (size : SimdMemSize) (addr : BitVec 64) : BitVec 128 :=
  match size with
  | .B8   => (m.read8 addr).zeroExtend 128
  | .H16  => (m.read16 addr).zeroExtend 128
  | .S32  => (m.read32 addr).zeroExtend 128
  | .D64  => (m.read64 addr).zeroExtend 128
  | .Q128 => m.read128 addr

/-- Write memory of `SimdMemSize` (`B8`, `H16`, `S32`, `D64`, `Q128`) from a 128-bit SIMD register value. -/
def writeSimdSized {V : Type} [VmMeta V] (m : Mem V) (size : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) : Mem V :=
  match size with
  | .B8   => m.write8 addr (val.truncate 8)
  | .H16  => m.write16 addr (val.truncate 16)
  | .S32  => m.write32 addr (val.truncate 32)
  | .D64  => m.write64 addr (val.truncate 64)
  | .Q128 => m.write128 addr val

end AsmCore.Mem

namespace Arm64

export AsmCore (Perm VmMeta Mem)

namespace Perm
export AsmCore.Perm (protNone ro rw rx frozen)
end Perm

namespace VmMeta
export AsmCore.VmMeta (defaultMeta readable onWrite)
end VmMeta

namespace Mem
export AsmCore.Mem (
  ext ext_iff
  empty ofFn perm vmMeta metaReadable
  read8 write8 read16 write16 read32 write32 read64 write64 read128 write128
  readSized writeSized readSimdSized writeSimdSized
  readBytes writeBytes
  allPerm allMetaReadable canRead canWrite canExec canMap
  countPerm countRw Frozen KeepsFrozen mapFresh mapZero
)
end Mem

/-- Number of bytes accessed by a SIMD load or store of size `sz`. -/
@[simp, reducible] def SimdMemSize.bytes : SimdMemSize → Nat
  | .B8 => 1 | .H16 => 2 | .S32 => 4 | .D64 => 8 | .Q128 => 16

end Arm64
