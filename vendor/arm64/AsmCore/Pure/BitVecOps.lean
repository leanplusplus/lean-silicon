/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Trusted Pure Bit-Vector, Flag, and Bitfield Operations (`AsmCore.Pure.BitVecOps`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems).
- **Purpose & Key Exports**: Architecture-neutral pure `BitVec` width/flag/bit-manipulation
  primitives (`RegWidth`, `Width`, `MemWidth`, `MemWidth.isAligned`, `CondCode`, `PState`,
  `BitfieldOp`, `AtomicOp`, `AddWithCarry32`, `AddWithCarry64`, `ConditionHolds`, `evalBitfield`,
  `countLeadingZeros`, `countLeadingSigns`, `reverseBits`, `rev16_64`, `rev32_64`, `rev64`,
  `evalAtomicOp`) shared by ISA semantics and ISA-generic `ProofLib` / `VDec` layers.
-/

@[expose] public section

namespace AsmCore

/-! ## Register widths, memory access sizes, condition codes, bitfield & atomic ops -/

/-- General-purpose register width (`W32` for 32-bit, `W64` for 64-bit). -/
inductive RegWidth where
  | W32
  | W64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace RegWidth

/-- Convert `RegWidth` to its `sf` bit (`false` for `W32`, `true` for `W64`). -/
@[inline] def toBool : RegWidth → Bool
  | .W32 => false
  | .W64 => true

/-- Decode the `sf` bit into a `RegWidth` (`false ↦ W32`, `true ↦ W64`). -/
@[inline] def ofBool (sf : Bool) : RegWidth :=
  if sf then .W64 else .W32

/-- Bit width (`32` or `64`). -/
@[inline] def bits : RegWidth → Nat
  | .W32 => 32
  | .W64 => 64

end RegWidth

/-- Alias for `RegWidth`. -/
abbrev Width := RegWidth

/-- General-purpose memory access width: 1, 2, 4, or 8 bytes. -/
inductive MemWidth where
  | B8
  | H16
  | W32
  | X64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace MemWidth

abbrev W8  : MemWidth := .B8
abbrev W16 : MemWidth := .H16
abbrev W64 : MemWidth := .X64

/-- Byte width (`1`, `2`, `4`, or `8`) of a `MemWidth`. -/
@[simp, reducible] def bytes : MemWidth → Nat
  | .B8  => 1
  | .H16 => 2
  | .W32 => 4
  | .X64 => 8

/-- Decode a 2-bit `size` field (`00 ↦ B8`, `01 ↦ H16`, `10 ↦ W32`, `11 ↦ X64`). -/
@[inline] def ofBits (b : BitVec 2) : MemWidth :=
  match b.toNat with
  | 0 => .B8
  | 1 => .H16
  | 2 => .W32
  | _ => .X64

/-- Architectural natural-alignment check for `MemWidth` (`IsAligned(address, size)`). -/
@[inline] def isAligned (sz : MemWidth) (ea : BitVec 64) : Bool :=
  match sz with
  | .B8  => true
  | .H16 => (ea &&& 0b1#64) == 0#64
  | .W32 => (ea &&& 0b11#64) == 0#64
  | .X64 => (ea &&& 0b111#64) == 0#64

end MemWidth

instance : Coe RegWidth MemWidth where
  coe
    | .W32 => .W32
    | .W64 => .X64

/-- 4-bit condition code (`NZCV` condition predicates). -/
inductive CondCode where
  | EQ | NE | CS | CC
  | MI | PL | VS | VC
  | HI | LS | GE | LT
  | GT | LE | AL | NV
  deriving DecidableEq, Repr, Inhabited, BEq

namespace CondCode

/-- Decode a 4-bit condition code field into `CondCode`. -/
def ofBits (b : BitVec 4) : CondCode :=
  match b.toNat with
  | 0x0 => .EQ | 0x1 => .NE | 0x2 => .CS | 0x3 => .CC
  | 0x4 => .MI | 0x5 => .PL | 0x6 => .VS | 0x7 => .VC
  | 0x8 => .HI | 0x9 => .LS | 0xa => .GE | 0xb => .LT
  | 0xc => .GT | 0xd => .LE | 0xe => .AL | _   => .NV

end CondCode

/-- Bitfield move operation (`opc` `bits[30:29]`: `00 ↦ SBFM`, `01 ↦ BFM`, `10 ↦ UBFM`). -/
inductive BitfieldOp where
  | SBFM
  | BFM
  | UBFM
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Atomic read-modify-write and swap operations (`ADD`, `CLR`, `EOR`, `SET`, `SMAX`, `SMIN`,
    `UMAX`, `UMIN`, `SWP`). -/
inductive AtomicOp where
  | ADD
  | CLR
  | EOR
  | SET
  | SMAX
  | SMIN
  | UMAX
  | UMIN
  | SWP
  deriving DecidableEq, Repr, Inhabited, BEq

namespace AtomicOp

/-- Decode a 3-bit opcode field into `AtomicOp`. -/
def ofBits (b : BitVec 3) : AtomicOp :=
  match b.toNat with
  | 0 => .ADD
  | 1 => .CLR
  | 2 => .EOR
  | 3 => .SET
  | 4 => .SMAX
  | 5 => .SMIN
  | 6 => .UMAX
  | _ => .UMIN

end AtomicOp

/-! ## Condition Flags (`PState`) and Arithmetic / Flag Evaluators -/

/-- Processor condition flags (`N`, `Z`, `C`, `V`). -/
@[ext]
structure PState where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace PState

/-- All condition flags clear (`NZCV = 0b0000`). -/
def zero : PState := { n := false, z := false, c := false, v := false }

/-- Construct `PState` from a 4-bit `nzcv` immediate (`N=bit 3, Z=bit 2, C=bit 1, V=bit 0`). -/
def ofBits4 (b : BitVec 4) : PState :=
  { n := b.getLsbD 3
    z := b.getLsbD 2
    c := b.getLsbD 1
    v := b.getLsbD 0 }

end PState

/-- 32-bit `AddWithCarry`: returns `(result, PState)` with exact architectural `NZCV` flags. -/
def AddWithCarry32 (x y : BitVec 32) (carryIn : Bool) : BitVec 32 × PState :=
  let cin : BitVec 33 := if carryIn then 1#33 else 0#33
  let usum : BitVec 33 := cin + (y.zeroExtend 33 + x.zeroExtend 33)
  let ssum : BitVec 33 := cin + (y.signExtend 33 + x.signExtend 33)
  let res : BitVec 32 := usum.truncate 32
  let n := res.msb
  let z := res == 0#32
  let c := usum.msb
  let v := ssum.msb != res.msb
  (res, { n, z, c, v })

/-- 64-bit `AddWithCarry`: returns `(result, PState)` with exact architectural `NZCV` flags. -/
def AddWithCarry64 (x y : BitVec 64) (carryIn : Bool) : BitVec 64 × PState :=
  let cin : BitVec 65 := if carryIn then 1#65 else 0#65
  let usum : BitVec 65 := cin + (y.zeroExtend 65 + x.zeroExtend 65)
  let ssum : BitVec 65 := cin + (y.signExtend 65 + x.signExtend 65)
  let res : BitVec 64 := usum.truncate 64
  let n := res.msb
  let z := res == 0#64
  let c := usum.msb
  let v := ssum.msb != res.msb
  (res, { n, z, c, v })

/-- Evaluate whether a condition code `cond` holds in processor state `ps`. -/
def ConditionHolds (cond : CondCode) (ps : PState) : Bool :=
  match cond with
  | .EQ => ps.z
  | .NE => !ps.z
  | .CS => ps.c
  | .CC => !ps.c
  | .MI => ps.n
  | .PL => !ps.n
  | .VS => ps.v
  | .VC => !ps.v
  | .HI => ps.c && !ps.z
  | .LS => !(ps.c && !ps.z)
  | .GE => ps.n == ps.v
  | .LT => ps.n != ps.v
  | .GT => !ps.z && (ps.n == ps.v)
  | .LE => !(!ps.z && (ps.n == ps.v))
  | .AL => true
  | .NV => true

/-! ## Pure Bitfield, Bit-Manipulation, and Atomic Evaluators -/

/-- Evaluate `SBFM`, `BFM`, `UBFM` bitfield move instruction at width `w`. -/
def evalBitfield (w : Width) (op : BitfieldOp) (dst src : BitVec 64) (immr imms : Nat) : BitVec 64 :=
  let N : Nat := match w with | .W32 => 32 | .W64 => 64
  let srcW : BitVec 64 := match w with | .W32 => (src.truncate 32).zeroExtend 64 | .W64 => src
  let dstW : BitVec 64 := match w with | .W32 => (dst.truncate 32).zeroExtend 64 | .W64 => dst
  let immr := immr % N
  let imms := imms % N
  -- Fast path for standard LSR, ASR, LSL encodings so symbolic execution stays compact
  if op == .UBFM && imms + 1 == N then
    let res := srcW >>> immr
    match w with | .W32 => (res.truncate 32).zeroExtend 64 | .W64 => res
  else if op == .SBFM && imms + 1 == N then
    let res := match w with
      | .W32 => ((src.truncate 32).sshiftRight immr).zeroExtend 64
      | .W64 => src.sshiftRight immr
    res
  else if op == .UBFM && immr > imms && imms + 1 == immr then
    let shift := N - immr
    let res := srcW <<< shift
    match w with | .W32 => (res.truncate 32).zeroExtend 64 | .W64 => res
  else
    let res64 : BitVec 64 :=
      if imms >= immr then
        let len := imms - immr + 1
        let fieldMask : BitVec 64 := BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)
        let extracted := (srcW >>> immr) &&& fieldMask
        match op with
        | .UBFM => extracted
        | .SBFM =>
          let signFill : BitVec 64 := if srcW.getLsbD imms then 0xffffffffffffffff#64 else 0#64
          extracted ||| (signFill &&& ~~~fieldMask)
        | .BFM  => (dstW &&& ~~~fieldMask) ||| extracted
      else
        let len := imms + 1
        let pos := N - immr
        let lowMask : BitVec 64 := BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)
        let fieldMask : BitVec 64 := lowMask <<< pos
        let positioned := (srcW &&& lowMask) <<< pos
        match op with
        | .UBFM => positioned
        | .SBFM =>
          let signFill : BitVec 64 := if srcW.getLsbD imms then 0xffffffffffffffff#64 else 0#64
          let topMask : BitVec 64 := if pos + len >= 64 then 0#64 else ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 (pos + len) - 1))
          positioned ||| (signFill &&& topMask)
        | .BFM  => (dstW &&& ~~~fieldMask) ||| positioned
    match w with
    | .W32 => (res64.truncate 32).zeroExtend 64
    | .W64 => res64

/-- Count leading zeros in an `n`-bit bitvector. -/
def countLeadingZeros {n : Nat} (bv : BitVec n) : Nat :=
  let rec loop (k : Nat) : Nat :=
    match k with
    | 0 => n
    | k' + 1 =>
      if bv.getLsbD k' then n - 1 - k'
      else loop k'
  loop n

/-- Count leading sign bits (number of bits following MSB that equal MSB) in an `n`-bit bitvector. -/
def countLeadingSigns {n : Nat} (bv : BitVec n) : Nat :=
  if n <= 1 then 0
  else
    let sign := bv.msb
    let rec loop (k : Nat) : Nat :=
      match k with
      | 0 => n - 1
      | k' + 1 =>
        if bv.getLsbD k' != sign then (n - 1) - 1 - k'
        else loop k'
    loop (n - 1)

/-- Reverse all bits in an `n`-bit bitvector. -/
def reverseBits {n : Nat} (bv : BitVec n) : BitVec n :=
  Id.run do
    let mut acc : BitVec n := 0
    for i in [0:n] do
      if bv.getLsbD i then
        acc := acc ||| (BitVec.ofNat n 1 <<< (n - 1 - i))
    return acc

/-- Reverse bytes within each 16-bit halfword of a 64-bit value (`REV16`). -/
def rev16_64 (v : BitVec 64) : BitVec 64 :=
  let b0 := v.extractLsb' 0 8
  let b1 := v.extractLsb' 8 8
  let b2 := v.extractLsb' 16 8
  let b3 := v.extractLsb' 24 8
  let b4 := v.extractLsb' 32 8
  let b5 := v.extractLsb' 40 8
  let b6 := v.extractLsb' 48 8
  let b7 := v.extractLsb' 56 8
  b6 ++ b7 ++ b4 ++ b5 ++ b2 ++ b3 ++ b0 ++ b1

/-- Reverse bytes within each 32-bit word of a 64-bit value (`REV32`). -/
def rev32_64 (v : BitVec 64) : BitVec 64 :=
  let b0 := v.extractLsb' 0 8
  let b1 := v.extractLsb' 8 8
  let b2 := v.extractLsb' 16 8
  let b3 := v.extractLsb' 24 8
  let b4 := v.extractLsb' 32 8
  let b5 := v.extractLsb' 40 8
  let b6 := v.extractLsb' 48 8
  let b7 := v.extractLsb' 56 8
  b4 ++ b5 ++ b6 ++ b7 ++ b0 ++ b1 ++ b2 ++ b3

/-- Reverse all 8 bytes of a 64-bit value (`REV` / `REV64`). -/
def rev64 (v : BitVec 64) : BitVec 64 :=
  let b0 := v.extractLsb' 0 8
  let b1 := v.extractLsb' 8 8
  let b2 := v.extractLsb' 16 8
  let b3 := v.extractLsb' 24 8
  let b4 := v.extractLsb' 32 8
  let b5 := v.extractLsb' 40 8
  let b6 := v.extractLsb' 48 8
  let b7 := v.extractLsb' 56 8
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-- Atomic `new := op(old, rs)` at access width `sz` (inputs/result masked to `sz`; signed
    min/max compare the `sz`-bit two's-complement values). -/
def evalAtomicOp (op : AtomicOp) (sz : MemWidth) (old rs : BitVec 64) : BitVec 64 :=
  let bits := sz.bytes * 8
  let mask : BitVec 64 := if bits ≥ 64 then BitVec.allOnes 64 else (1#64 <<< bits) - 1#64
  let a := old &&& mask
  let b := rs &&& mask
  let signBit : BitVec 64 := 1#64 <<< (bits - 1)
  let sLt (x y : BitVec 64) : Bool := BitVec.ult (x ^^^ signBit) (y ^^^ signBit)
  let res : BitVec 64 :=
    match op with
    | .ADD  => a + b
    | .CLR  => a &&& ~~~b
    | .EOR  => a ^^^ b
    | .SET  => a ||| b
    | .SMAX => if sLt a b then b else a
    | .SMIN => if sLt b a then b else a
    | .UMAX => if BitVec.ult a b then b else a
    | .UMIN => if BitVec.ult b a then b else a
    | .SWP  => b
  res &&& mask

end AsmCore
