/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.BitVecOps

/-!
# ARMv9 SVE / SVE2 Architectural State (`Arm64.Trusted.ISA.SveState`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Architectural ARMv9 SVE/SVE2 register state (`ZHighFile`, `PRegFile`,
  `SveState`) parameterized by vector length `vlLen : BitVec 4` (`ZCR_EL1.LEN[3:0]`, encoding
  `VL = 128 * (vlLen.toNat + 1)` bits in `{128, 256, ..., 2048}` and predicate length
  `PL = VL / 8 = 16 * (vlLen.toNat + 1)` bits).
  - The low 128 bits (`[127:0]`) of scalable vector registers `Z0..Z31` live directly in
    `CpuState.vregs` (`V0..V31`), while upper bits (`[2047:128]`) live in `SveState.zHigh`.
  - Predicate registers `P0..P15` (`pregs`) and the First-Fault Register (`ffr`) are stored as
    `BitVec 256` with active bits `[PL-1:0]` and upper bits `[255:PL]` masked to zero.
  - Pure ARM ASL predicate helpers (`floorPow2`, `decodePredCount`, `activePredElem`,
    `setPredElem`, `predTestPState`, `getZElem`, `setZElem`).
-/

@[expose] public section

namespace Arm64

/-- Upper bits (`[2047:128]`) of scalable vector registers `Z0..Z31`, indexed by `BitVec 5`.
    The low 128 bits (`[127:0]`) of `Z0..Z31` are shared directly with `CpuState.vregs`
    (`V0..V31`). -/
@[ext]
structure ZHighFile where
  regs : BitVec 5 → BitVec 1920

namespace ZHighFile

/-- The default `ZHighFile` holds zero in every register's upper bits. -/
instance : Inhabited ZHighFile := ⟨{ regs := fun _ => 0#1920 }⟩

/-- All-zero upper `Z` register bits. -/
def empty : ZHighFile := { regs := fun _ => 0#1920 }

/-- Read the upper 1920 bits (`[2047:128]`) of `Z[idx]`. -/
def read (zf : ZHighFile) (idx : BitVec 5) : BitVec 1920 :=
  zf.regs idx

/-- Write the upper 1920 bits (`[2047:128]`) of `Z[idx]`. -/
def write (zf : ZHighFile) (idx : BitVec 5) (val : BitVec 1920) : ZHighFile :=
  { regs := fun i => if i = idx then val else zf.regs i }

end ZHighFile

/-- Scalable predicate register file (`P0..P15`, indexed by `BitVec 4`).
    Active bits are `[PL-1:0]` where `PL = VL / 8`; upper bits `[255:PL]` are zero. -/
@[ext]
structure PRegFile where
  regs : BitVec 4 → BitVec 256

namespace PRegFile

/-- The default `PRegFile` holds zero in every predicate register. -/
instance : Inhabited PRegFile := ⟨{ regs := fun _ => 0#256 }⟩

/-- All-zero predicate register file. -/
def empty : PRegFile := { regs := fun _ => 0#256 }

/-- Read predicate register `P[idx]` (256-bit container, masked to `PL` bits by `CpuState.readPReg`). -/
def read (pf : PRegFile) (idx : BitVec 4) : BitVec 256 :=
  pf.regs idx

/-- Write predicate register `P[idx]`. -/
def write (pf : PRegFile) (idx : BitVec 4) (val : BitVec 256) : PRegFile :=
  { regs := fun i => if i = idx then val else pf.regs i }

end PRegFile

/-- Architectural ARMv9 SVE / SVE2 state extension bundled inside `CpuState`.
    - `vlLen : BitVec 4` encodes the active vector length (`ZCR_EL1.LEN[3:0]`):
      `VL = 128 * (vlLen.toNat + 1)` bits (`128..2048` bits in 128-bit increments),
      `VL_bytes = 16 * (vlLen.toNat + 1)` bytes, and `PL = VL / 8 = 16 * (vlLen.toNat + 1)` bits.
      Defaults to `0#4` (`VL = 128` bits = 16 bytes, matching Armv9 Neoverse N2/N3).
    - `zHigh` holds bits `[2047:128]` of `Z0..Z31` (low 128 bits live in `CpuState.vregs`).
    - `pregs` holds `P0..P15` (`BitVec 256`, active bits `[PL-1:0]`).
    - `ffr` holds the First-Fault Register `FFR` (`BitVec 256`, active bits `[PL-1:0]`). -/
@[ext]
structure SveState where
  vlLen : BitVec 4 := 0#4
  zHigh : ZHighFile := ZHighFile.empty
  pregs : PRegFile := PRegFile.empty
  ffr   : BitVec 256 := 0#256

namespace SveState

/-- Default architectural SVE state (`VL = 128` bits, all upper `Z`, `P`, and `FFR` zeroed). -/
instance : Inhabited SveState := ⟨{}⟩

/-- Default all-zero 128-bit SVE state. -/
def empty : SveState := {}

/-- Construct an all-zero SVE state configured for vector length selector `vlLen`
    (`VL = 128 * (vlLen.toNat + 1)` bits). -/
def ofVlLen (vlLen : BitVec 4) : SveState :=
  { vlLen := vlLen }

/-- Active vector length in 128-bit quadwords (`1..16`). -/
@[inline] def vlQuads (sve : SveState) : Nat :=
  sve.vlLen.toNat + 1

/-- Active vector length `VL` in bytes (`16, 32, ..., 256`). -/
@[inline] def vlBytes (sve : SveState) : Nat :=
  16 * sve.vlQuads

/-- Active vector length `VL` in bits (`128, 256, ..., 2048`). -/
@[inline] def vlBits (sve : SveState) : Nat :=
  128 * sve.vlQuads

/-- Active predicate length `PL = VL / 8` in bytes (`2, 4, ..., 32`). -/
@[inline] def plBytes (sve : SveState) : Nat :=
  2 * sve.vlQuads

/-- Active predicate length `PL = VL / 8` in bits (`16, 32, ..., 256`). -/
@[inline] def plBits (sve : SveState) : Nat :=
  16 * sve.vlQuads

/-- Bitmask selecting the active `[VL-1:0]` bits of a 2048-bit `Z` register value. -/
@[inline] def zMask (sve : SveState) : BitVec 2048 :=
  BitVec.allOnes 2048 >>> (2048 - sve.vlBits)

/-- Bitmask selecting the active `[PL-1:0]` bits of a 256-bit `P`/`FFR` register value. -/
@[inline] def pMask (sve : SveState) : BitVec 256 :=
  BitVec.allOnes 256 >>> (256 - sve.plBits)

/-- Zero the upper bits (`[2047:128]`) of `Z[idx]` upon a 128-bit or narrower NEON/FP write,
    matching ARM ASL `accessor_V_2` (`_Z[[n]] = ZeroExtend{MAX_VL}(value)`). -/
def clearZHigh (sve : SveState) (idx : BitVec 5) : SveState :=
  { sve with zHigh := sve.zHigh.write idx 0#1920 }

/-- Read predicate register `P[idx]` masked to active `[PL-1:0]` bits. -/
def readPReg (sve : SveState) (idx : BitVec 4) : BitVec 256 :=
  sve.pregs.read idx &&& sve.pMask

/-- Write predicate register `P[idx]`, zeroing bits `[255:PL]`. -/
def writePReg (sve : SveState) (idx : BitVec 4) (val : BitVec 256) : SveState :=
  { sve with pregs := sve.pregs.write idx (val &&& sve.pMask) }

/-- Read `FFR` masked to active `[PL-1:0]` bits. -/
def readFfr (sve : SveState) : BitVec 256 :=
  sve.ffr &&& sve.pMask

/-- Write `FFR`, zeroing bits `[255:PL]`. -/
def writeFfr (sve : SveState) (val : BitVec 256) : SveState :=
  { sve with ffr := val &&& sve.pMask }

end SveState

/-! ## Pure ARM ASL SVE Predicate & Element Helpers -/

namespace Sve

/-- Largest power of two `≤ n` (returns `0` when `n = 0`), matching ARM ASL `FloorPow2`. -/
def floorPow2 (n : Nat) : Nat :=
  if n >= 256 then 256
  else if n >= 128 then 128
  else if n >= 64 then 64
  else if n >= 32 then 32
  else if n >= 16 then 16
  else if n >= 8 then 8
  else if n >= 4 then 4
  else if n >= 2 then 2
  else if n >= 1 then 1
  else 0

/-- Decode a 5-bit SVE predicate pattern (`POW2`, `VL1`..`VL256`, `MUL4`, `MUL3`, `ALL`) into
    an element count for `elements = VL / esize`, matching ARM ASL `DecodePredCount`. -/
def decodePredCount (pat : BitVec 5) (elements : Nat) : Nat :=
  match pat.toNat with
  | 0  => floorPow2 elements
  | 1  => if elements >= 1 then 1 else 0
  | 2  => if elements >= 2 then 2 else 0
  | 3  => if elements >= 3 then 3 else 0
  | 4  => if elements >= 4 then 4 else 0
  | 5  => if elements >= 5 then 5 else 0
  | 6  => if elements >= 6 then 6 else 0
  | 7  => if elements >= 7 then 7 else 0
  | 8  => if elements >= 8 then 8 else 0
  | 9  => if elements >= 16 then 16 else 0
  | 10 => if elements >= 32 then 32 else 0
  | 11 => if elements >= 64 then 64 else 0
  | 12 => if elements >= 128 then 128 else 0
  | 13 => if elements >= 256 then 256 else 0
  | 29 => elements - (elements % 4)
  | 30 => elements - (elements % 3)
  | 31 => elements
  | _  => 0

/-- Read the governing predicate bit for lane `e` at element byte width `eBytes` (`1, 2, 4, 8`),
    matching ARM ASL `ActivePredicateElement` (`pred[e * eBytes]`). -/
@[inline] def activePredElem (pred : BitVec 256) (e eBytes : Nat) : Bool :=
  pred.getLsbD (e * eBytes)

/-- Set the predicate bit at lane `e` (element byte width `eBytes`, clearing the remaining
    `eBytes - 1` bits of that element's predicate slot, matching ARM ASL `ElemP[p, e, esize]`). -/
@[inline] def setPredElem (pred : BitVec 256) (e eBytes : Nat) (b : Bool) : BitVec 256 :=
  let bitPos := e * eBytes
  let slotMask : BitVec 256 := ((BitVec.allOnes 256 >>> (256 - eBytes)) <<< bitPos)
  let cleared := pred &&& ~~~slotMask
  if b then cleared ||| (1#256 <<< bitPos) else cleared

/-- Compute `PState` flags (`N = FirstActive`, `Z = NoneActive`, `C = !LastActive`, `V = false`)
    from governing predicate `mask` and result predicate `res` at element byte width `eBytes`
    across `elements = plBits / eBytes`, matching ARM ASL `PredTest`. -/
def predTestPState (mask res : BitVec 256) (elements eBytes : Nat) : AsmCore.PState :=
  let rec go (rem e : Nat) (foundFirst nVal anyAct lastVal : Bool) : AsmCore.PState :=
    match rem with
    | 0 => { n := nVal, z := !anyAct, c := !lastVal, v := false }
    | k + 1 =>
      let m := activePredElem mask e eBytes
      let r := activePredElem res e eBytes
      if m then
        let nVal' := if foundFirst then nVal else r
        let anyAct' := anyAct || r
        go k (e + 1) true nVal' anyAct' r
      else
        go k (e + 1) foundFirst nVal anyAct lastVal
  go elements 0 false false false false

/-- Extract lane `e` of width `w` bits from a 2048-bit `Z` register value. -/
@[inline] def getZElem (z : BitVec 2048) (e w : Nat) : BitVec w :=
  z.extractLsb' (e * w) w

/-- Write lane `e` of width `w` bits into a 2048-bit `Z` register value. -/
@[inline] def setZElem (z : BitVec 2048) (e w : Nat) (v : BitVec w) : BitVec 2048 :=
  let lo := e * w
  let mask : BitVec 2048 := (BitVec.allOnes 2048 >>> (2048 - w)) <<< lo
  (z &&& ~~~mask) ||| ((v.zeroExtend 2048) <<< lo)

/-- Extract a 64-bit zero-extended lane `e` of bit-width `esize` (`8, 16, 32, 64`) from `z`. -/
@[inline] def getZLane64 (z : BitVec 2048) (e esize : Nat) : BitVec 64 :=
  (z.extractLsb' (e * esize) 64) &&& (BitVec.allOnes 64 >>> (64 - esize))

/-- Write the low `esize` bits (`8, 16, 32, 64`) of `v : BitVec 64` into lane `e` of `z`. -/
@[inline] def setZLane64 (z : BitVec 2048) (e esize : Nat) (v : BitVec 64) : BitVec 2048 :=
  let lo := e * esize
  let laneMask64 : BitVec 64 := BitVec.allOnes 64 >>> (64 - esize)
  let mask2048 : BitVec 2048 := (laneMask64.zeroExtend 2048) <<< lo
  (z &&& ~~~mask2048) ||| (((v &&& laneMask64).zeroExtend 2048) <<< lo)

end Sve

end Arm64
