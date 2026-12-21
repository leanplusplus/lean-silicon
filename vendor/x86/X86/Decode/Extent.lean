-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.DecodeM

/-! How many bytes a processor fetches before it finds that the bytes are invalid. The length
follows from the mode, the vendor, the prefixes, the opcode, ModRM and SIB. -/

@[expose] public section
namespace X86.Decode
open Insn
namespace Extent
open DecodeM

def among (c : Nat) (ranges : List (Nat × Nat)) : Bool := ranges.any fun r => r.1 ≤ᵇ c && c ≤ᵇ r.2

def skip (n : Nat) : DecodeM Unit := parse ((Parser.bytes n).bind fun _ => .ret ())

/-- A constant has at most four bytes. -/
def skipConstant (size : Size16Up) : DecodeM Unit := skip (min 4 (size.bits / 8))

/-- F6 and F7 are TEST, B8 to BF load a full-width constant, A0 to A3 take an address, E8 and E9
an offset, and 9A and EA a far pointer. -/
def oneByteConstant (c : Nat) : DecodeM Unit := do
  let tests ← if among c [(0xF6, 0xF7)] then do pure ((← modrm).field 4 2 == 0) else pure false
  let accumulator := c <ᵇ 0x40 && among (c % 8) [(4, 5)]
  let sized := tests || accumulator || among c [(0x80, 0x81), (0xA8, 0xA9), (0xC6, 0xC7)]
  let oneMore := among c [(0x6A, 0x6B), (0x70, 0x7F), (0x82, 0x83), (0xB0, 0xB7), (0xC0, 0xC1),
    (0xCD, 0xCD), (0xD4, 0xD5), (0xE0, 0xE7), (0xEB, 0xEB)]
  if oneMore || (sized && c % 2 == 0) then skip 1
  else if sized || among c [(0x68, 0x69)] then do skipConstant (← opSize)
  else if among c [(0xB8, 0xBF)] then do skip ((← opSize).size.bits / 8)
  else if among c [(0xA0, 0xA3)] then do skip ((← addressSize).size.bits / 8)
  else if among c [(0xE8, 0xE9)] then do skipConstant (← branchOpSize)
  else if c == 0x9A || c == 0xEA then do
    skipConstant (← opSize)
    skip 2
  else skip (([(0xC2, 2), (0xC8, 3), (0xCA, 2)].lookup c).getD 0)

/-- What follows 8F and the byte that names the map. Zen counts a constant only in map 10. -/
def xop : DecodeM Unit := do
  let map := (← modrm).field 0 5
  changeHead fun h => { h with modrm := none }
  skip 2
  skipOperand
  skip (if map == 10 then 4 else 0)

def oneByte (c : Nat) : DecodeM Unit := do
  let operand := (c <ᵇ 0x40 && c % 8 <ᵇ 4) || among c [(0x62, 0x63), (0x69, 0x69), (0x6B, 0x6B),
    (0x80, 0x8F), (0xC0, 0xC1), (0xC4, 0xC7), (0xD0, 0xD3), (0xD8, 0xDF), (0xF6, 0xF7),
    (0xFE, 0xFF)]
  let isXop ← if c == 0x8F then do pure (regOf (← modrm) != 0) else pure false
  if isXop && (← amd) && !(← head).rex then xop else if operand then skipOperand else pure ()
  oneByteConstant c

def branchOffset : DecodeM Unit := do
  if (← head).encoding == .legacy then do skipConstant (← branchOpSize)
  else do skip (if (← dialect).mode.codeSize == .b16 && !(← amd) then 2 else 4)

/-- 20 to 23 move control and debug registers, 70 to 73 shuffle and shift, and 80 to 8F branch. -/
def twoByte (c : Nat) : DecodeM Unit := do
  let sse4a := (← amd) && (← head).encoding != .evex
  let unused := if ← amd then [0xA6, 0xA7, 0xB9, 0xFF].contains c else c == 0x0F
  let bare := among c [(0x04, 0x0C), (0x0E, 0x0E), (0x24, 0x27), (0x30, 0x3F), (0x77, 0x77),
    (0xA0, 0xA2), (0xA8, 0xAA), (0xC8, 0xCF)]
  let oneMore := among c [(0x70, 0x73), (0xC4, 0xC6)] || [0x0F, 0xA4, 0xAC, 0xBA, 0xC2].contains c
  if bare || unused || (sse4a && among c [(0x7A, 0x7B)]) then pure ()
  else if among c [(0x20, 0x23)] then skip 1
  else if among c [(0x80, 0x8F)] then branchOffset
  else do
    skipOperand
    skip (if sse4a && c == 0x78 then 2 else if oneMore then 1 else 0)

/-- The opcode of map 1, 2 or 3 and what follows it. -/
def inMap (map : Nat) : DecodeM Unit := do
  let c ← parse Parser.byte
  if map == 1 then twoByte c.toNat else do
    skipOperand
    skip (map - 2)

def escaped : DecodeM Unit := do
  let c ← parse Parser.byte
  let third := c == 0x38#8 || c == 0x3A#8 || (c.field 3 5 == 7 && !(← amd))
  if third then inMap (2 + c.field 1 1) else twoByte c.toNat

/-- The map after C4, C5 or 62 and the byte `p`, or 0 if they are read as LES, LDS or BOUND.
AMD reads an unknown map like map 2. The bytes of VEX and EVEX count also in the 8086 modes,
where `Head.vector` rejects them. -/
def vectorMap (c : Nat) (p : Byte) : DecodeM Nat := do
  let named := if c == 0xC5 then 1 else p.field 0 2
  let legacy := (!(← in64BitMode) && modOf p != 3) || ((← amd) && (← head).rex)
  let unknown := (← amd) && (named == 0 || (c == 0xC4 && p.field 2 3 != 0))
  pure (if legacy then 0 else if unknown then 2 else named)

/-- EVEX without AVX-512 is covered only with `asBound`, which reads 62 as BOUND. -/
def escapedVector (asBound : Bool) (c : Nat) : DecodeM Unit := do
  let map ← vectorMap c (← modrm)
  if map == 0 || (c == 0x62 && asBound) then oneByte c
  else if c == 0x62 && !(← has .avx512f) then unmodelled else do
    changeHead fun h => { h with encoding := if c == 0x62 then .evex else .vex, modrm := none }
    skip (([(0xC4, 1), (0x62, 2)].lookup c).getD 0)
    inMap map

def prefixed (asBound : Bool) : (left : Nat) → DecodeM Unit
  | .zero => parse .tooLong
  | .succ left => do
    let c ← parse Parser.byte
    match Head.withPrefix (← dialect) (← head) c with
    | some h => do
      changeHead fun _ => h
      prefixed asBound left
    | none =>
      if [0x62, 0xC4, 0xC5].contains c.toNat then escapedVector asBound c.toNat
      else if c == 0x0F#8 then escaped else oneByte c.toNat

end Extent

/-- Reads exactly the bytes of one instruction, valid or not. It gives `unmodelled` for EVEX without
AVX-512 unless `asBound`. -/
def invalidLength (d : Dialect) (asBound : Bool) : Parser Unit :=
  ((Extent.prefixed asBound maxLength ⟨d, .empty, .unscaled, none, []⟩).bind
    fun _ => .ret ()).upTo maxLength

/-- Give the parser a byte, if it wants one. -/
def Parser.step : Parser Unit → Byte → Parser Unit
  | .next k, b => k b
  | p, _ => p

end X86.Decode
