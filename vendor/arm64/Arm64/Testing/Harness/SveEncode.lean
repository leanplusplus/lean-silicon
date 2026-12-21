/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.SveSyntax
public import Arm64.Trusted.ISA.SveDecode

/-!
# ARMv9 SVE / SVE2 32-Bit Instruction Encoder (`Arm64.Testing.Harness.SveEncode`)

- **Layer / Role**: Untrusted `Arm64/Testing/Harness/` ISA validation suite (`Role::Test`,
  definitions only). Not part of the `Arm64/` Trusted Computing Base.
- **Purpose & Key Exports**:
  - `Arm64.Sve.encode`: partial encoder `SveInstr → Option (BitVec 32)` inverting the trusted
    `Arm64.Sve.decode` across all 112 `SveInstr` constructors with exact bit-level round-trip
    fidelity (`Arm64.Sve.decode w = some op → Arm64.Sve.encode op = some w`, and
    `Arm64.Sve.encode op = some w → Arm64.Sve.decode w = some op`).
-/

@[expose] public section

namespace Arm64
namespace Sve

/-! ## Bit-Field Packing & Shared Inverse Helpers -/

/-- Place an `n`-bit field at bit offset `shift` in a 32-bit instruction word. -/
@[inline] def put {n : Nat} (v : BitVec n) (shift : Nat) : BitVec 32 :=
  v.zeroExtend 32 <<< shift

/-- Place a single `Bool` bit at bit offset `shift` in a 32-bit instruction word. -/
@[inline] def putBit (b : Bool) (shift : Nat) : BitVec 32 :=
  if b then 1#32 <<< shift else 0#32

/-- Encode `(containerEs, memSize, signed)` into the 4-bit SVE load `dtype` field
    (inverse of `decodeLoadDtype`). -/
def encodeLoadDtype (es msz : SveElemSize) (signed : Bool) : Option (BitVec 4) :=
  match es, msz, signed with
  | .B8,  .B8,  false => some 0#4
  | .H16, .B8,  false => some 1#4
  | .S32, .B8,  false => some 2#4
  | .D64, .B8,  false => some 3#4
  | .D64, .S32, true  => some 4#4
  | .H16, .H16, false => some 5#4
  | .S32, .H16, false => some 6#4
  | .D64, .H16, false => some 7#4
  | .D64, .H16, true  => some 8#4
  | .S32, .H16, true  => some 9#4
  | .S32, .S32, false => some 10#4
  | .D64, .S32, false => some 11#4
  | .D64, .B8,  true  => some 12#4
  | .S32, .B8,  true  => some 13#4
  | .H16, .B8,  true  => some 14#4
  | .D64, .D64, false => some 15#4
  | _,    _,    _     => none

/-- Encode `(es, shift)` into `(tsize4, imm3)` for 4-bit `tsize = tszh::tszl` immediate shifts
    and rotates (`isLeft = true` for `0 ≤ shift < es.bits`; `isLeft = false` for
    `1 ≤ shift ≤ es.bits`). -/
def encodeTsize4Shift (es : SveElemSize) (isLeft : Bool) (shift : Nat) :
    Option (BitVec 4 × BitVec 3) :=
  let bits := es.bits
  if isLeft then
    if shift < bits then
      let imm7 := BitVec.ofNat 7 (bits + shift)
      some (imm7.extractLsb' 3 4, imm7.extractLsb' 0 3)
    else none
  else
    if 1 ≤ shift && shift ≤ bits then
      let imm7 := BitVec.ofNat 7 (2 * bits - shift)
      some (imm7.extractLsb' 3 4, imm7.extractLsb' 0 3)
    else none

/-- Encode `(es, shift)` into `(tsize3, imm3)` for 3-bit `tsize` narrow shifts (`B8`/`H16`/`S32`
    only; `isLeft = true` for `SSHLLB/T`/`USHLLB/T`, `isLeft = false` for `SHRNB/T`..`UQRSHRNT`). -/
def encodeTsize3Shift (es : SveElemSize) (isLeft : Bool) (shift : Nat) :
    Option (BitVec 3 × BitVec 3) :=
  if es == .D64 then none
  else
    let bits := es.bits
    if isLeft then
      if shift < bits then
        let imm6 := BitVec.ofNat 6 (bits + shift)
        some (imm6.extractLsb' 3 3, imm6.extractLsb' 0 3)
      else none
    else
      if 1 ≤ shift && shift ≤ bits then
        let imm6 := BitVec.ofNat 6 (2 * bits - shift)
        some (imm6.extractLsb' 3 3, imm6.extractLsb' 0 3)
      else none

/-- Encode `(es, zm, idx)` into bits `[23:22]` and `[20:16]` for same-width H/S/D indexed
    instructions (inverse of `decodeIndexedHSD`). -/
def encodeIndexedHSD (es : SveElemSize) (zm : BitVec 5) (idx : Nat) : Option (BitVec 32) :=
  match es with
  | .B8 => none
  | .H16 =>
    if zm.toNat < 8 && idx < 8 then
      let i3 := BitVec.ofNat 3 idx
      some (putBit false 23 ||| putBit (i3.getLsbD 2) 22
            ||| put (i3.extractLsb' 0 2) 19 ||| put (zm.extractLsb' 0 3) 16)
    else none
  | .S32 =>
    if zm.toNat < 8 && idx < 4 then
      let i2 := BitVec.ofNat 2 idx
      some (putBit true 23 ||| putBit false 22
            ||| put i2 19 ||| put (zm.extractLsb' 0 3) 16)
    else none
  | .D64 =>
    if zm.toNat < 16 && idx < 2 then
      some (putBit true 23 ||| putBit true 22
            ||| putBit (idx == 1) 20 ||| put (zm.extractLsb' 0 4) 16)
    else none

/-- Encode `(es, zm, idx)` into bits `[23:22]`, `[20:16]`, and `bit 11` for widening S/D indexed
    instructions (inverse of `decodeIndexedWideSD`). -/
def encodeIndexedWideSD (es : SveElemSize) (zm : BitVec 5) (idx : Nat) : Option (BitVec 32) :=
  match es with
  | .S32 =>
    if zm.toNat < 8 && idx < 8 then
      let i3 := BitVec.ofNat 3 idx
      some (putBit true 23 ||| putBit false 22
            ||| put (i3.extractLsb' 1 2) 19 ||| put (zm.extractLsb' 0 3) 16
            ||| putBit (i3.getLsbD 0) 11)
    else none
  | .D64 =>
    if zm.toNat < 16 && idx < 4 then
      let i2 := BitVec.ofNat 2 idx
      some (putBit true 23 ||| putBit true 22
            ||| putBit (i2.getLsbD 1) 20 ||| put (zm.extractLsb' 0 4) 16
            ||| putBit (i2.getLsbD 0) 11)
    else none
  | _ => none

/-- Encode `SvePermuteOp` into its 3-bit `opc` field (`bits[12:10]`). -/
def encodePermuteOp : SvePermuteOp → BitVec 3
  | .zip1 => 0#3
  | .zip2 => 1#3
  | .uzp1 => 2#3
  | .uzp2 => 3#3
  | .trn1 => 4#3
  | .trn2 => 5#3

/-- Check whether `w` is a valid SVE prefetch (`PRF*`) instruction word accepted by
    `decode84_85` or `decodeC4_C5`. -/
def isValidPrf (w : BitVec 32) : Bool :=
  (w &&& 0xffc08010#32) == 0x85c00000#32
  || (w &&& 0xffa08010#32) == 0x84200000#32
  || (w &&& 0xfe60e010#32) == 0x8400e000#32
  || ((w &&& 0xfe60e010#32) == 0x8400c000#32 && w.extractLsb' 16 5 != 31#5)
  || (w &&& 0xffa08010#32) == 0xc4200000#32
  || (w &&& 0xffe08010#32) == 0xc4608000#32
  || (w &&& 0xfe60e010#32) == 0xc400e000#32

/-! ## Top-Level SVE / SVE2 Encoder (`Arm64.Sve.encode`) -/

/-- Encode an `SveInstr` AST value into its exact 32-bit A64 machine word, returning `none` if
    the AST operands violate architectural encoding constraints. -/
def encode (op : SveInstr) : Option (BitVec 32) :=
  match op with
  -- Group A: VL, Element-Count, Predicates, While, FFR
  | .rdvl rd imm6 =>
    some (0x04bf5000#32 ||| put imm6 5 ||| put rd 0)

  | .addvl rd rn imm6 =>
    some (0x04205000#32 ||| put rn 16 ||| put imm6 5 ||| put rd 0)

  | .addpl rd rn imm6 =>
    some (0x04605000#32 ||| put rn 16 ||| put imm6 5 ||| put rd 0)

  | .cntElem es rd pat imm4 =>
    some (0x0420e000#32 ||| put es.toBits 22 ||| put imm4 16 ||| put pat 5 ||| put rd 0)

  | .incDecScalar es mode isDec is32 rdn pat imm4 =>
    match mode with
    | .wrap =>
      if is32 then none
      else
        let op6 : BitVec 6 := if isDec then 0x39#6 else 0x38#6
        some (0x04300000#32 ||| put es.toBits 22 ||| put imm4 16
              ||| put op6 10 ||| put pat 5 ||| put rdn 0)
    | .sq =>
      let op6 : BitVec 6 := if isDec then 0x3e#6 else 0x3c#6
      some (0x04200000#32 ||| put es.toBits 22 ||| putBit (!is32) 20 ||| put imm4 16
            ||| put op6 10 ||| put pat 5 ||| put rdn 0)
    | .uq =>
      let op6 : BitVec 6 := if isDec then 0x3f#6 else 0x3d#6
      some (0x04200000#32 ||| put es.toBits 22 ||| putBit (!is32) 20 ||| put imm4 16
            ||| put op6 10 ||| put pat 5 ||| put rdn 0)

  | .incDecVec es mode isDec zdn pat imm4 =>
    if es == .B8 then none
    else
      let (b20, op6) : Bool × BitVec 6 :=
        match mode, isDec with
        | .wrap, false => (true,  0x30#6)
        | .wrap, true  => (true,  0x31#6)
        | .sq,   false => (false, 0x30#6)
        | .uq,   false => (false, 0x31#6)
        | .sq,   true  => (false, 0x32#6)
        | .uq,   true  => (false, 0x33#6)
      some (0x04200000#32 ||| put es.toBits 22 ||| putBit b20 20 ||| put imm4 16
            ||| put op6 10 ||| put pat 5 ||| put zdn 0)

  | .cntp es pg pn rd =>
    some (0x25208000#32 ||| put es.toBits 22 ||| put pg 10 ||| put pn 5 ||| put rd 0)

  | .incDecPScalar es mode isDec is32 pm rdn =>
    match mode with
    | .wrap =>
      if is32 then none
      else
        let op4 : BitVec 4 := if isDec then 13#4 else 12#4
        some (0x25208800#32 ||| put es.toBits 22 ||| put op4 16 ||| put pm 5 ||| put rdn 0)
    | .sq =>
      let op4 : BitVec 4 := if isDec then 10#4 else 8#4
      some (0x25208800#32 ||| put es.toBits 22 ||| put op4 16
            ||| putBit (!is32) 10 ||| put pm 5 ||| put rdn 0)
    | .uq =>
      let op4 : BitVec 4 := if isDec then 11#4 else 9#4
      some (0x25208800#32 ||| put es.toBits 22 ||| put op4 16
            ||| putBit (!is32) 10 ||| put pm 5 ||| put rdn 0)

  | .incDecPVec es mode isDec pm zdn =>
    if es == .B8 then none
    else
      let op4 : BitVec 4 :=
        match mode, isDec with
        | .sq,   false => 8#4
        | .uq,   false => 9#4
        | .sq,   true  => 10#4
        | .uq,   true  => 11#4
        | .wrap, false => 12#4
        | .wrap, true  => 13#4
      some (0x25208000#32 ||| put es.toBits 22 ||| put op4 16 ||| put pm 5 ||| put zdn 0)

  | .ptrue es setFlags pat pd =>
    some (0x2518e000#32 ||| put es.toBits 22 ||| putBit setFlags 16 ||| put pat 5 ||| put pd 0)

  | .pfalse pd =>
    some (0x2518e400#32 ||| put pd 0)

  | .ptest pg pn =>
    some (0x2550c000#32 ||| put pg 10 ||| put pn 5)

  | .whileCmp es op is64 rn rm pd =>
    let (u, lt, eq) : Bool × Bool × Bool :=
      match op with
      | .ge => (false, false, false)
      | .gt => (false, false, true)
      | .lt => (false, true,  false)
      | .le => (false, true,  true)
      | .hs => (true,  false, false)
      | .hi => (true,  false, true)
      | .lo => (true,  true,  false)
      | .ls => (true,  true,  true)
    some (0x25200000#32 ||| put es.toBits 22 ||| put rm 16 ||| putBit is64 12
          ||| putBit u 11 ||| putBit lt 10 ||| put rn 5 ||| putBit eq 4 ||| put pd 0)

  | .cterm is64 isNe rn rm =>
    some (0x25a02000#32 ||| putBit is64 22 ||| put rm 16 ||| put rn 5 ||| putBit isNe 4)

  | .predLogic op setFlags zeroing pg pn pm pd =>
    if !zeroing then none
    else
      let (opBit, o2, o3) : Bool × Bool × Bool :=
        match op with
        | .and  => (false, false, false)
        | .bic  => (false, false, true)
        | .eor  => (false, true,  false)
        | .orr  => (true,  false, false)
        | .orn  => (true,  false, true)
        | .nor  => (true,  true,  false)
        | .nand => (true,  true,  true)
      some (0x25004000#32 ||| putBit opBit 23 ||| putBit setFlags 22 ||| put pm 16
            ||| put pg 10 ||| putBit o2 9 ||| put pn 5 ||| putBit o3 4 ||| put pd 0)

  | .predSel pg pn pm pd =>
    some (0x25004210#32 ||| put pm 16 ||| put pg 10 ||| put pn 5 ||| put pd 0)

  | .predUnpk high pn pd =>
    some (0x05304000#32 ||| putBit high 16 ||| put pn 5 ||| put pd 0)

  | .predRev es pn pd =>
    some (0x05344000#32 ||| put es.toBits 22 ||| put pn 5 ||| put pd 0)

  | .predPermute es op pn pm pd =>
    some (0x05204000#32 ||| put es.toBits 22 ||| put pm 16
          ||| put (encodePermuteOp op) 10 ||| put pn 5 ||| put pd 0)

  | .pfirst pg pdn =>
    some (0x2558c000#32 ||| put pg 5 ||| put pdn 0)

  | .pnext es pg pdn =>
    some (0x2519c400#32 ||| put es.toBits 22 ||| put pg 5 ||| put pdn 0)

  | .predBrk before setFlags merging pg pn pd =>
    if setFlags && merging then none
    else some (0x25104000#32 ||| putBit before 23 ||| putBit setFlags 22
               ||| put pg 10 ||| put pn 5 ||| putBit merging 4 ||| put pd 0)

  | .predBrkp before setFlags pg pn pm pd =>
    some (0x2500c000#32 ||| putBit setFlags 22 ||| put pm 16
          ||| put pg 10 ||| put pn 5 ||| putBit before 4 ||| put pd 0)

  | .predBrkn setFlags pg pn pdm =>
    some (0x25184000#32 ||| putBit setFlags 22 ||| put pg 10 ||| put pn 5 ||| put pdm 0)

  | .setffr =>
    some 0x252c9000#32

  | .wrffr pn =>
    some (0x25289000#32 ||| put pn 5)

  | .rdffr pred setFlags pd =>
    match pred with
    | some pn =>
      some (0x2518f000#32 ||| putBit setFlags 22 ||| put pn 5 ||| put pd 0)
    | none =>
      if setFlags then none
      else some (0x2519f000#32 ||| put pd 0)

  -- Group B: Memory (Spill/Fill, Contiguous, Broadcast, Multi-Structure, Gather/Scatter, Prefetch)
  | .ldrZ zt rn imm9 =>
    some (0x85804000#32 ||| put (imm9.extractLsb' 3 6) 16 ||| put (imm9.extractLsb' 0 3) 10
          ||| put rn 5 ||| put zt 0)

  | .strZ zt rn imm9 =>
    some (0xe5804000#32 ||| put (imm9.extractLsb' 3 6) 16 ||| put (imm9.extractLsb' 0 3) 10
          ||| put rn 5 ||| put zt 0)

  | .ldrP pt rn imm9 =>
    some (0x85800000#32 ||| put (imm9.extractLsb' 3 6) 16 ||| put (imm9.extractLsb' 0 3) 10
          ||| put rn 5 ||| put pt 0)

  | .strP pt rn imm9 =>
    some (0xe5800000#32 ||| put (imm9.extractLsb' 3 6) 16 ||| put (imm9.extractLsb' 0 3) 10
          ||| put rn 5 ||| put pt 0)

  | .ld1Imm kind es msz signed pg rn zt imm4 =>
    match kind with
    | .normal =>
      (encodeLoadDtype es msz signed).map fun dtype =>
        0xa400a000#32 ||| put dtype 21 ||| put imm4 16 ||| put pg 10 ||| put rn 5 ||| put zt 0
    | .nonFault =>
      (encodeLoadDtype es msz signed).map fun dtype =>
        0xa410a000#32 ||| put dtype 21 ||| put imm4 16 ||| put pg 10 ||| put rn 5 ||| put zt 0
    | .nonTemporal =>
      if es == msz && !signed then
        some (0xa400e000#32 ||| put msz.toBits 23 ||| put imm4 16
              ||| put pg 10 ||| put rn 5 ||| put zt 0)
      else none
    | .firstFault => none

  | .ld1Reg kind es msz signed pg rn rm zt =>
    match kind with
    | .normal =>
      if rm == 31#5 then none
      else
        (encodeLoadDtype es msz signed).map fun dtype =>
          0xa4004000#32 ||| put dtype 21 ||| put rm 16 ||| put pg 10 ||| put rn 5 ||| put zt 0
    | .firstFault =>
      (encodeLoadDtype es msz signed).map fun dtype =>
        0xa4006000#32 ||| put dtype 21 ||| put rm 16 ||| put pg 10 ||| put rn 5 ||| put zt 0
    | .nonTemporal =>
      if rm == 31#5 || es != msz || signed then none
      else
        some (0xa400c000#32 ||| put msz.toBits 23 ||| put rm 16
              ||| put pg 10 ||| put rn 5 ||| put zt 0)
    | .nonFault => none

  | .st1Imm nonTemporal es msz pg rn zt imm4 =>
    if !nonTemporal then
      if es.toBits.toNat < msz.toBits.toNat then none
      else
        some (0xe400e000#32 ||| put msz.toBits 23 ||| put es.toBits 21 ||| put imm4 16
              ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else
      if es != msz then none
      else
        some (0xe410e000#32 ||| put msz.toBits 23 ||| put imm4 16
              ||| put pg 10 ||| put rn 5 ||| put zt 0)

  | .st1Reg nonTemporal es msz pg rn rm zt =>
    if rm == 31#5 then none
    else if !nonTemporal then
      if es.toBits.toNat < msz.toBits.toNat then none
      else
        some (0xe4004000#32 ||| put msz.toBits 23 ||| put es.toBits 21 ||| put rm 16
              ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else
      if es != msz then none
      else
        some (0xe4006000#32 ||| put msz.toBits 23 ||| put rm 16
              ||| put pg 10 ||| put rn 5 ||| put zt 0)

  | .ld1r es msz signed pg rn zt imm6 =>
    (encodeLoadDtype es msz signed).map fun dtype =>
      0x84408000#32 ||| put (dtype.extractLsb' 2 2) 23 ||| put imm6 16
      ||| put (dtype.extractLsb' 0 2) 13 ||| put pg 10 ||| put rn 5 ||| put zt 0

  | .ld1rqImm es pg rn zt imm4 =>
    some (0xa4002000#32 ||| put es.toBits 23 ||| put imm4 16
          ||| put pg 10 ||| put rn 5 ||| put zt 0)

  | .ld1rqReg es pg rn rm zt =>
    if rm == 31#5 then none
    else
      some (0xa4000000#32 ||| put es.toBits 23 ||| put rm 16
            ||| put pg 10 ||| put rn 5 ||| put zt 0)

  | .ldNImm nreg es pg rn zt imm4 =>
    if nreg == 2 || nreg == 3 || nreg == 4 then
      let opc2 := BitVec.ofNat 2 (nreg - 1)
      some (0xa400e000#32 ||| put es.toBits 23 ||| put opc2 21 ||| put imm4 16
            ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else none

  | .ldNReg nreg es pg rn rm zt =>
    if rm != 31#5 && (nreg == 2 || nreg == 3 || nreg == 4) then
      let opc2 := BitVec.ofNat 2 (nreg - 1)
      some (0xa400c000#32 ||| put es.toBits 23 ||| put opc2 21 ||| put rm 16
            ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else none

  | .stNImm nreg es pg rn zt imm4 =>
    if nreg == 2 || nreg == 3 || nreg == 4 then
      let opc2 := BitVec.ofNat 2 (nreg - 1)
      some (0xe410e000#32 ||| put es.toBits 23 ||| put opc2 21 ||| put imm4 16
            ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else none

  | .stNReg nreg es pg rn rm zt =>
    if rm != 31#5 && (nreg == 2 || nreg == 3 || nreg == 4) then
      let opc2 := BitVec.ofNat 2 (nreg - 1)
      some (0xe4006000#32 ||| put es.toBits 23 ||| put opc2 21 ||| put rm 16
            ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else none

  | .ld1GatherScalarVec is64 msz signed firstFault scaled offSigned offIs64 pg rn zm zt =>
    if msz == .B8 && scaled then none
    else if !is64 then
      if offIs64 || msz == .D64 || (msz == .S32 && signed) then none
      else
        some (0x84000000#32 ||| put msz.toBits 23 ||| putBit offSigned 22 ||| putBit scaled 21
              ||| put zm 16 ||| putBit (!signed) 14 ||| putBit firstFault 13
              ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else
      if msz == .D64 && signed then none
      else if !offIs64 then
        some (0xc4000000#32 ||| put msz.toBits 23 ||| putBit offSigned 22 ||| putBit scaled 21
              ||| put zm 16 ||| putBit (!signed) 14 ||| putBit firstFault 13
              ||| put pg 10 ||| put rn 5 ||| put zt 0)
      else
        if offSigned then none
        else
          some (0xc4408000#32 ||| put msz.toBits 23 ||| putBit scaled 21 ||| put zm 16
                ||| putBit (!signed) 14 ||| putBit firstFault 13
                ||| put pg 10 ||| put rn 5 ||| put zt 0)

  | .ld1GatherVecImm is64 msz signed firstFault pg zn zt imm5 =>
    if !is64 then
      if msz == .D64 || (msz == .S32 && signed) then none
      else
        some (0x84208000#32 ||| put msz.toBits 23 ||| put imm5 16
              ||| putBit (!signed) 14 ||| putBit firstFault 13
              ||| put pg 10 ||| put zn 5 ||| put zt 0)
    else
      if msz == .D64 && signed then none
      else
        some (0xc4208000#32 ||| put msz.toBits 23 ||| put imm5 16
              ||| putBit (!signed) 14 ||| putBit firstFault 13
              ||| put pg 10 ||| put zn 5 ||| put zt 0)

  | .st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
    if msz == .B8 && scaled then none
    else if !offIs64 then
      if !is64 && msz == .D64 then none
      else
        some (0xe4008000#32 ||| put msz.toBits 23 ||| putBit (!is64) 22 ||| putBit scaled 21
              ||| put zm 16 ||| putBit offSigned 14 ||| put pg 10 ||| put rn 5 ||| put zt 0)
    else
      if !is64 || offSigned then none
      else
        some (0xe400a000#32 ||| put msz.toBits 23 ||| putBit scaled 21
              ||| put zm 16 ||| put pg 10 ||| put rn 5 ||| put zt 0)

  | .st1ScatterVecImm is64 msz pg zn zt imm5 =>
    if !is64 && msz == .D64 then none
    else
      some (0xe440a000#32 ||| put msz.toBits 23 ||| putBit (!is64) 21 ||| put imm5 16
            ||| put pg 10 ||| put zn 5 ||| put zt 0)

  | .prf w =>
    if isValidPrf w then some w else none

  -- Group C: Integer ALU, Bitwise, Shifts, MLA, Dot
  | .intBinUnpred es op zn zm zd =>
    let op6 : BitVec 6 :=
      match op with
      | .add   => 0x00#6
      | .sub   => 0x01#6
      | .sqadd => 0x04#6
      | .uqadd => 0x05#6
      | .sqsub => 0x06#6
      | .uqsub => 0x07#6
    some (0x04200000#32 ||| put es.toBits 22 ||| put zm 16
          ||| put op6 10 ||| put zn 5 ||| put zd 0)

  | .intBinImm es op zdn imm8 sh =>
    let op5? : Option (BitVec 5) :=
      match op with
      | .add   => if es == .B8 && sh then none else some 0x00#5
      | .sub   => if es == .B8 && sh then none else some 0x01#5
      | .subr  => if es == .B8 && sh then none else some 0x03#5
      | .sqadd => if es == .B8 && sh then none else some 0x04#5
      | .uqadd => if es == .B8 && sh then none else some 0x05#5
      | .sqsub => if es == .B8 && sh then none else some 0x06#5
      | .uqsub => if es == .B8 && sh then none else some 0x07#5
      | .smax  => if sh then none else some 0x08#5
      | .umax  => if sh then none else some 0x09#5
      | .smin  => if sh then none else some 0x0a#5
      | .umin  => if sh then none else some 0x0b#5
      | .mul   => if sh then none else some 0x10#5
    op5?.map fun op5 =>
      0x2520c000#32 ||| put es.toBits 22 ||| put op5 16 ||| putBit sh 13
      ||| put imm8 5 ||| put zdn 0

  | .bitBinUnpred op zn zm zd =>
    let sz : BitVec 2 :=
      match op with
      | .and => 0#2
      | .orr => 1#2
      | .eor => 2#2
      | .bic => 3#2
    some (0x04203000#32 ||| put sz 22 ||| put zm 16 ||| put zn 5 ||| put zd 0)

  | .bitBinImm op zdn imm13 mask =>
    if sveDecodeBitMasks imm13 != some mask then none
    else
      let opc? : Option (BitVec 2) :=
        match op with
        | .orr => some 0#2
        | .eor => some 1#2
        | .and => some 2#2
        | .bic => none
      opc?.map fun opc =>
        0x05000000#32 ||| put opc 22 ||| put imm13 5 ||| put zdn 0

  | .intBinPred es op pg zm zdn =>
    let is32Or64 := es == .S32 || es == .D64
    let enc? : Option (BitVec 32 × Bool × BitVec 4 × BitVec 3) :=
      match op with
      -- Top byte 0x04, op15_13 = 0, b20 = false
      | .add    => some (0x04000000#32, false, 0#4,  0#3)
      | .sub    => some (0x04000000#32, false, 1#4,  0#3)
      | .subr   => some (0x04000000#32, false, 3#4,  0#3)
      | .smax   => some (0x04000000#32, false, 8#4,  0#3)
      | .umax   => some (0x04000000#32, false, 9#4,  0#3)
      | .smin   => some (0x04000000#32, false, 10#4, 0#3)
      | .umin   => some (0x04000000#32, false, 11#4, 0#3)
      | .sabd   => some (0x04000000#32, false, 12#4, 0#3)
      | .uabd   => some (0x04000000#32, false, 13#4, 0#3)
      -- Top byte 0x04, op15_13 = 0, b20 = true
      | .mul    => some (0x04000000#32, true,  0#4,  0#3)
      | .smulh  => some (0x04000000#32, true,  2#4,  0#3)
      | .umulh  => some (0x04000000#32, true,  3#4,  0#3)
      | .sdiv   => if is32Or64 then some (0x04000000#32, true, 4#4, 0#3) else none
      | .udiv   => if is32Or64 then some (0x04000000#32, true, 5#4, 0#3) else none
      | .sdivr  => if is32Or64 then some (0x04000000#32, true, 6#4, 0#3) else none
      | .udivr  => if is32Or64 then some (0x04000000#32, true, 7#4, 0#3) else none
      | .orr    => some (0x04000000#32, true,  8#4,  0#3)
      | .eor    => some (0x04000000#32, true,  9#4,  0#3)
      | .and    => some (0x04000000#32, true,  10#4, 0#3)
      | .bic    => some (0x04000000#32, true,  11#4, 0#3)
      -- Top byte 0x44, op15_13 = 4, b20 = true (SVE2 halving & saturating)
      | .shadd  => some (0x44000000#32, true,  0#4,  4#3)
      | .uhadd  => some (0x44000000#32, true,  1#4,  4#3)
      | .shsub  => some (0x44000000#32, true,  2#4,  4#3)
      | .uhsub  => some (0x44000000#32, true,  3#4,  4#3)
      | .srhadd => some (0x44000000#32, true,  4#4,  4#3)
      | .urhadd => some (0x44000000#32, true,  5#4,  4#3)
      | .shsubr => some (0x44000000#32, true,  6#4,  4#3)
      | .uhsubr => some (0x44000000#32, true,  7#4,  4#3)
      | .sqadd  => some (0x44000000#32, true,  8#4,  4#3)
      | .uqadd  => some (0x44000000#32, true,  9#4,  4#3)
      | .sqsub  => some (0x44000000#32, true,  10#4, 4#3)
      | .uqsub  => some (0x44000000#32, true,  11#4, 4#3)
      | .suqadd => some (0x44000000#32, true,  12#4, 4#3)
      | .usqadd => some (0x44000000#32, true,  13#4, 4#3)
      | .sqsubr => some (0x44000000#32, true,  14#4, 4#3)
      | .uqsubr => some (0x44000000#32, true,  15#4, 4#3)
      -- Top byte 0x44, op15_13 = 5, b20 = true (SVE2 integer pairwise)
      | .addp   => some (0x44000000#32, true,  1#4,  5#3)
      | .smaxp  => some (0x44000000#32, true,  4#4,  5#3)
      | .umaxp  => some (0x44000000#32, true,  5#4,  5#3)
      | .sminp  => some (0x44000000#32, true,  6#4,  5#3)
      | .uminp  => some (0x44000000#32, true,  7#4,  5#3)
    enc?.map fun (base, b20, op4, op3) =>
      base ||| put es.toBits 22 ||| putBit b20 20 ||| put op4 16
      ||| put op3 13 ||| put pg 10 ||| put zm 5 ||| put zdn 0

  | .intUnaryPred es op zeroing pg zn zd =>
    let is32Or64 := es == .S32 || es == .D64
    let enc? : Option (BitVec 32 × Bool × BitVec 4 × BitVec 3) :=
      match op with
      -- Top byte 0x04, b21 = 0, b20 = !zeroing, op15_13 = 5
      | .sxtb  => if es != .B8 then some (0x04000000#32, !zeroing, 0#4,  5#3) else none
      | .uxtb  => if es != .B8 then some (0x04000000#32, !zeroing, 1#4,  5#3) else none
      | .sxth  => if is32Or64  then some (0x04000000#32, !zeroing, 2#4,  5#3) else none
      | .uxth  => if is32Or64  then some (0x04000000#32, !zeroing, 3#4,  5#3) else none
      | .sxtw  => if es == .D64 then some (0x04000000#32, !zeroing, 4#4, 5#3) else none
      | .uxtw  => if es == .D64 then some (0x04000000#32, !zeroing, 5#4, 5#3) else none
      | .abs   => some (0x04000000#32, !zeroing, 6#4,  5#3)
      | .neg   => some (0x04000000#32, !zeroing, 7#4,  5#3)
      | .cls   => some (0x04000000#32, !zeroing, 8#4,  5#3)
      | .clz   => some (0x04000000#32, !zeroing, 9#4,  5#3)
      | .cnt   => some (0x04000000#32, !zeroing, 10#4, 5#3)
      | .cnot  => some (0x04000000#32, !zeroing, 11#4, 5#3)
      | .not   => some (0x04000000#32, !zeroing, 14#4, 5#3)
      -- Top byte 0x05, b21 = 1, b20 = false, op15_13 = 4 (merging) / 5 (zeroing)
      | .revb  => if es != .B8 then some (0x05200000#32, false, 4#4, if zeroing then 5#3 else 4#3) else none
      | .revh  => if is32Or64  then some (0x05200000#32, false, 5#4, if zeroing then 5#3 else 4#3) else none
      | .revw  => if es == .D64 then some (0x05200000#32, false, 6#4, if zeroing then 5#3 else 4#3) else none
      | .rbit  => some (0x05200000#32, false, 7#4, if zeroing then 5#3 else 4#3)
      -- Top byte 0x44, b21 = 0, b20 = false, op15_13 = 5
      | .sqabs => some (0x44000000#32, false, if zeroing then 10#4 else 8#4, 5#3)
      | .sqneg => some (0x44000000#32, false, if zeroing then 11#4 else 9#4, 5#3)
    enc?.map fun (base, b20, op4, op3) =>
      base ||| put es.toBits 22 ||| putBit b20 20 ||| put op4 16
      ||| put op3 13 ||| put pg 10 ||| put zn 5 ||| put zd 0

  | .intMlaPred es op pg zn zm zda =>
    let op3 : BitVec 3 :=
      match op with
      | .mla => 2#3
      | .mls => 3#3
      | .mad => 6#3
      | .msb => 7#3
    some (0x04000000#32 ||| put es.toBits 22 ||| put zm 16 ||| put op3 13
          ||| put pg 10 ||| put zn 5 ||| put zda 0)

  | .intDotVec is64 unsigned zn zm zda =>
    let sz : BitVec 2 := if is64 then 3#2 else 2#2
    some (0x44000000#32 ||| put sz 22 ||| put zm 16 ||| putBit unsigned 10
          ||| put zn 5 ||| put zda 0)

  | .intDotIdx is64 unsigned zn zm zda idx =>
    let sz : BitVec 2 := if is64 then 3#2 else 2#2
    if is64 then
      if zm.toNat < 16 && idx < 2 then
        some (0x44200000#32 ||| put sz 22 ||| putBit (idx == 1) 20
              ||| put (zm.extractLsb' 0 4) 16 ||| putBit unsigned 10
              ||| put zn 5 ||| put zda 0)
      else none
    else
      if zm.toNat < 8 && idx < 4 then
        some (0x44200000#32 ||| put sz 22 ||| put (BitVec.ofNat 2 idx) 19
              ||| put (zm.extractLsb' 0 3) 16 ||| putBit unsigned 10
              ||| put zn 5 ||| put zda 0)
      else none

  | .shiftImmPred es op pg zdn shift =>
    let (isLeft, op4) : Bool × BitVec 4 :=
      match op with
      | .asr    => (false, 0#4)
      | .lsr    => (false, 1#4)
      | .lsl    => (true,  3#4)
      | .asrd   => (false, 4#4)
      | .sqshl  => (true,  6#4)
      | .uqshl  => (true,  7#4)
      | .srshr  => (false, 12#4)
      | .urshr  => (false, 13#4)
      | .sqshlu => (true,  15#4)
    (encodeTsize4Shift es isLeft shift).map fun (tsize, imm3) =>
      0x04008000#32 ||| put (tsize.extractLsb' 2 2) 22 ||| put op4 16
      ||| put pg 10 ||| put (tsize.extractLsb' 0 2) 8 ||| put imm3 5 ||| put zdn 0

  | .shiftImmUnpred es dir zn zd shift =>
    let (isLeft, op6) : Bool × BitVec 6 :=
      match dir with
      | .asr => (false, 0x24#6)
      | .lsr => (false, 0x25#6)
      | .lsl => (true,  0x27#6)
    (encodeTsize4Shift es isLeft shift).map fun (tsize, imm3) =>
      0x04200000#32 ||| put (tsize.extractLsb' 2 2) 22 ||| put (tsize.extractLsb' 0 2) 19
      ||| put imm3 16 ||| put op6 10 ||| put zn 5 ||| put zd 0

  | .shiftVecPred es op pg zm zdn =>
    let (base, op4) : BitVec 32 × BitVec 4 :=
      match op with
      -- Top byte 0x04, b21 = 0, b20 = 1, op15_13 = 4
      | .asr     => (0x04108000#32, 0#4)
      | .lsr     => (0x04108000#32, 1#4)
      | .lsl     => (0x04108000#32, 3#4)
      | .asrr    => (0x04108000#32, 4#4)
      | .lsrr    => (0x04108000#32, 5#4)
      | .lslr    => (0x04108000#32, 7#4)
      -- Top byte 0x44, b21 = 0, b20 = 0, op15_13 = 4
      | .srshl   => (0x44008000#32, 2#4)
      | .urshl   => (0x44008000#32, 3#4)
      | .srshlr  => (0x44008000#32, 6#4)
      | .urshlr  => (0x44008000#32, 7#4)
      | .sqshl   => (0x44008000#32, 8#4)
      | .uqshl   => (0x44008000#32, 9#4)
      | .sqrshl  => (0x44008000#32, 10#4)
      | .uqrshl  => (0x44008000#32, 11#4)
      | .sqshlr  => (0x44008000#32, 12#4)
      | .uqshlr  => (0x44008000#32, 13#4)
      | .sqrshlr => (0x44008000#32, 14#4)
      | .uqrshlr => (0x44008000#32, 15#4)
    some (base ||| put es.toBits 22 ||| put op4 16 ||| put pg 10 ||| put zm 5 ||| put zdn 0)

  | .shiftWide es dir pg zn zm zd =>
    if es == .D64 then none
    else
      match pg with
      | some p =>
        if zn != zd then none
        else
          let op4 : BitVec 4 :=
            match dir with
            | .asr => 8#4
            | .lsr => 9#4
            | .lsl => 11#4
          some (0x04108000#32 ||| put es.toBits 22 ||| put op4 16
                ||| put p 10 ||| put zm 5 ||| put zd 0)
      | none =>
        let op6 : BitVec 6 :=
          match dir with
          | .asr => 0x20#6
          | .lsr => 0x21#6
          | .lsl => 0x23#6
        some (0x04200000#32 ||| put es.toBits 22 ||| put zm 16
              ||| put op6 10 ||| put zn 5 ||| put zd 0)

  | .sraImm es op zn zd shift =>
    match op with
    | .sshllb | .sshllt | .ushllb | .ushllt =>
      let op6 : BitVec 6 :=
        match op with
        | .sshllb => 0x28#6
        | .sshllt => 0x29#6
        | .ushllb => 0x2a#6
        | _       => 0x2b#6
      (encodeTsize3Shift es true shift).map fun (tsize3, imm3) =>
        0x45000000#32 ||| putBit (tsize3.getLsbD 2) 22 ||| put (tsize3.extractLsb' 0 2) 19
        ||| put imm3 16 ||| put op6 10 ||| put zn 5 ||| put zd 0
    | _ =>
      let (isLeft, op6) : Bool × BitVec 6 :=
        match op with
        | .ssra  => (false, 0x38#6)
        | .usra  => (false, 0x39#6)
        | .srsra => (false, 0x3a#6)
        | .ursra => (false, 0x3b#6)
        | .sri   => (false, 0x3c#6)
        | _      => (true,  0x3d#6)
      (encodeTsize4Shift es isLeft shift).map fun (tsize, imm3) =>
        0x45000000#32 ||| put (tsize.extractLsb' 2 2) 22 ||| put (tsize.extractLsb' 0 2) 19
        ||| put imm3 16 ||| put op6 10 ||| put zn 5 ||| put zd 0

  -- Group D: Compares, Moves, Broadcasts, Permutes, Reductions
  | .intCmpVec es op pg zn zm pd =>
    let enc? : Option (BitVec 3 × Bool) :=
      match op with
      | .hs => some (0#3, false)
      | .hi => some (0#3, true)
      | .ge => some (4#3, false)
      | .gt => some (4#3, true)
      | .eq => some (5#3, false)
      | .ne => some (5#3, true)
      | _   => none
    enc?.map fun (op3, ne) =>
      0x24000000#32 ||| put es.toBits 22 ||| put zm 16 ||| put op3 13
      ||| put pg 10 ||| put zn 5 ||| putBit ne 4 ||| put pd 0

  | .intCmpImm es op pg zn imm7 pd =>
    match op with
    | .hs | .hi | .lo | .ls =>
      let (lt, ne) : Bool × Bool :=
        match op with
        | .hs => (false, false)
        | .hi => (false, true)
        | .lo => (true,  false)
        | _   => (true,  true)
      some (0x24200000#32 ||| put es.toBits 22 ||| put imm7 14 ||| putBit lt 13
            ||| put pg 10 ||| put zn 5 ||| putBit ne 4 ||| put pd 0)
    | .ge | .gt | .lt | .le | .eq | .ne =>
      let imm5 := imm7.extractLsb' 0 5
      if imm5.signExtend 7 != imm7 then none
      else
        let (op3, ne) : BitVec 3 × Bool :=
          match op with
          | .ge => (0#3, false)
          | .gt => (0#3, true)
          | .lt => (1#3, false)
          | .le => (1#3, true)
          | .eq => (4#3, false)
          | _   => (4#3, true)
        some (0x25000000#32 ||| put es.toBits 22 ||| put imm5 16 ||| put op3 13
              ||| put pg 10 ||| put zn 5 ||| putBit ne 4 ||| put pd 0)

  | .intCmpWide es op pg zn zm pd =>
    if es == .D64 then none
    else
      let (op3, ne) : BitVec 3 × Bool :=
        match op with
        | .eq => (1#3, false)
        | .ne => (1#3, true)
        | .ge => (2#3, false)
        | .gt => (2#3, true)
        | .lt => (3#3, false)
        | .le => (3#3, true)
        | .hs => (6#3, false)
        | .hi => (6#3, true)
        | .lo => (7#3, false)
        | .ls => (7#3, true)
      some (0x24000000#32 ||| put es.toBits 22 ||| put zm 16 ||| put op3 13
            ||| put pg 10 ||| put zn 5 ||| putBit ne 4 ||| put pd 0)

  | .dupImm es zd imm8 sh =>
    if es == .B8 && sh then none
    else
      some (0x2538c000#32 ||| put es.toBits 22 ||| putBit sh 13 ||| put imm8 5 ||| put zd 0)

  | .dupm zd imm13 mask =>
    if sveDecodeBitMasks imm13 != some mask then none
    else some (0x05c00000#32 ||| put imm13 5 ||| put zd 0)

  | .dupGpr es rn zd =>
    some (0x05203800#32 ||| put es.toBits 22 ||| put rn 5 ||| put zd 0)

  | .dupElem es zn zd idx =>
    let imm7? : Option (BitVec 7) :=
      match es with
      | .B8  => if idx < 64 then some (BitVec.ofNat 7 ((idx <<< 1) ||| 1)) else none
      | .H16 => if idx < 32 then some (BitVec.ofNat 7 ((idx <<< 2) ||| 2)) else none
      | .S32 => if idx < 16 then some (BitVec.ofNat 7 ((idx <<< 3) ||| 4)) else none
      | .D64 => if idx < 8  then some (BitVec.ofNat 7 ((idx <<< 4) ||| 8)) else none
    imm7?.map fun imm7 =>
      0x05202000#32 ||| put (imm7.extractLsb' 5 2) 22 ||| put (imm7.extractLsb' 0 5) 16
      ||| put zn 5 ||| put zd 0

  | .index es startIsReg stepIsReg startVal stepVal zd =>
    let op6 : BitVec 6 :=
      match startIsReg, stepIsReg with
      | false, false => 0x10#6
      | true,  false => 0x11#6
      | false, true  => 0x12#6
      | true,  true  => 0x13#6
    some (0x04200000#32 ||| put es.toBits 22 ||| put stepVal 16
          ||| put op6 10 ||| put startVal 5 ||| put zd 0)

  | .cpyImm es zeroing pg zd imm8 sh =>
    if es == .B8 && sh then none
    else
      some (0x05100000#32 ||| put es.toBits 22 ||| put pg 16
            ||| putBit (!zeroing) 14 ||| putBit sh 13 ||| put imm8 5 ||| put zd 0)

  | .cpyGpr es pg rn zd =>
    some (0x0528a000#32 ||| put es.toBits 22 ||| put pg 10 ||| put rn 5 ||| put zd 0)

  | .cpySimd es pg vn zd =>
    some (0x05208000#32 ||| put es.toBits 22 ||| put pg 10 ||| put vn 5 ||| put zd 0)

  | .movprfxUnpred zn zd =>
    some (0x0420bc00#32 ||| put zn 5 ||| put zd 0)

  | .movprfxPred es zeroing pg zn zd =>
    some (0x04102000#32 ||| put es.toBits 22 ||| putBit (!zeroing) 16
          ||| put pg 10 ||| put zn 5 ||| put zd 0)

  | .selVec es pg zn zm zd =>
    some (0x0520c000#32 ||| put es.toBits 22 ||| put zm 16
          ||| put pg 10 ||| put zn 5 ||| put zd 0)

  | .permuteVec es op zn zm zd =>
    some (0x05206000#32 ||| put es.toBits 22 ||| put zm 16
          ||| put (encodePermuteOp op) 10 ||| put zn 5 ||| put zd 0)

  | .extDes zdn zm imm8 =>
    some (0x05200000#32 ||| put (imm8.extractLsb' 3 5) 16
          ||| put (imm8.extractLsb' 0 3) 10 ||| put zm 5 ||| put zdn 0)

  | .extCon zn zd imm8 =>
    some (0x05600000#32 ||| put (imm8.extractLsb' 3 5) 16
          ||| put (imm8.extractLsb' 0 3) 10 ||| put zn 5 ||| put zd 0)

  | .tbl1 es zn zm zd =>
    some (0x05203000#32 ||| put es.toBits 22 ||| put zm 16 ||| put zn 5 ||| put zd 0)

  | .tbl2 es zn zm zd =>
    some (0x05202800#32 ||| put es.toBits 22 ||| put zm 16 ||| put zn 5 ||| put zd 0)

  | .tbx es zn zm zd =>
    some (0x05202c00#32 ||| put es.toBits 22 ||| put zm 16 ||| put zn 5 ||| put zd 0)

  | .splice es constructive pg zn zm zd =>
    if !constructive then
      if zn != zd then none
      else
        some (0x052c8000#32 ||| put es.toBits 22 ||| put pg 10 ||| put zm 5 ||| put zd 0)
    else
      if zm != zn + 1#5 then none
      else
        some (0x052d8000#32 ||| put es.toBits 22 ||| put pg 10 ||| put zn 5 ||| put zd 0)

  | .revVec es zn zd =>
    some (0x05383800#32 ||| put es.toBits 22 ||| put zn 5 ||| put zd 0)

  | .unpkVec es op zn zd =>
    if es == .B8 then none
    else
      let zm : BitVec 5 :=
        match op with
        | .sunpklo => 0x10#5
        | .sunpkhi => 0x11#5
        | .uunpklo => 0x12#5
        | .uunpkhi => 0x13#5
      some (0x05203800#32 ||| put es.toBits 22 ||| put zm 16 ||| put zn 5 ||| put zd 0)

  | .compact is64 pg zn zd =>
    let sz : BitVec 2 := if is64 then 3#2 else 2#2
    some (0x05218000#32 ||| put sz 22 ||| put pg 10 ||| put zn 5 ||| put zd 0)

  | .insrGpr es rm zdn =>
    some (0x05243800#32 ||| put es.toBits 22 ||| put rm 5 ||| put zdn 0)

  | .insrSimd es vm zdn =>
    some (0x05343800#32 ||| put es.toBits 22 ||| put vm 5 ||| put zdn 0)

  | .lastGpr es isAfter pg zn rd =>
    some (0x0520a000#32 ||| put es.toBits 22 ||| putBit (!isAfter) 16
          ||| put pg 10 ||| put zn 5 ||| put rd 0)

  | .lastSimd es isAfter pg zn vd =>
    let op4 : BitVec 4 := if isAfter then 2#4 else 3#4
    some (0x05208000#32 ||| put es.toBits 22 ||| put op4 16
          ||| put pg 10 ||| put zn 5 ||| put vd 0)

  | .clastVec es isAfter pg zm zdn =>
    let op4 : BitVec 4 := if isAfter then 8#4 else 9#4
    some (0x05208000#32 ||| put es.toBits 22 ||| put op4 16
          ||| put pg 10 ||| put zm 5 ||| put zdn 0)

  | .clastGpr es isAfter pg zm rdn =>
    some (0x0530a000#32 ||| put es.toBits 22 ||| putBit (!isAfter) 16
          ||| put pg 10 ||| put zm 5 ||| put rdn 0)

  | .clastSimd es isAfter pg zm vdn =>
    let op4 : BitVec 4 := if isAfter then 10#4 else 11#4
    some (0x05208000#32 ||| put es.toBits 22 ||| put op4 16
          ||| put pg 10 ||| put zm 5 ||| put vdn 0)

  | .intReduce es op pg zn vd =>
    let enc? : Option (Bool × BitVec 4) :=
      match op with
      | .saddv => if es == .D64 then none else some (false, 0#4)
      | .uaddv => some (false, 1#4)
      | .smaxv => some (false, 8#4)
      | .umaxv => some (false, 9#4)
      | .sminv => some (false, 10#4)
      | .uminv => some (false, 11#4)
      | .orv   => some (true,  8#4)
      | .eorv  => some (true,  9#4)
      | .andv  => some (true,  10#4)
    enc?.map fun (b20, op4) =>
      0x04002000#32 ||| put es.toBits 22 ||| putBit b20 20 ||| put op4 16
      ||| put pg 10 ||| put zn 5 ||| put vd 0

  | .adr is64 isSigned isUnpacked shift zn zm zd =>
    if shift ≥ 4 then none
    else
      let sz? : Option (BitVec 2) :=
        match is64, isSigned, isUnpacked with
        | true,  true,  true  => some 0#2
        | true,  false, true  => some 1#2
        | false, false, false => some 2#2
        | true,  false, false => some 3#2
        | _,     _,     _     => none
      sz?.map fun sz =>
        0x0420a000#32 ||| put sz 22 ||| put zm 16
        ||| put (BitVec.ofNat 2 shift) 10 ||| put zn 5 ||| put zd 0

  -- Group E: SVE2 Widening, Narrowing, DSP, Ternary
  | .sve2WideBin es op zn zm zd =>
    let isHD := es == .H16 || es == .D64
    let op6? : Option (BitVec 6) :=
      match op with
      | .saddlb   => if es != .B8 then some 0x00#6 else none
      | .saddlt   => if es != .B8 then some 0x01#6 else none
      | .uaddlb   => if es != .B8 then some 0x02#6 else none
      | .uaddlt   => if es != .B8 then some 0x03#6 else none
      | .ssublb   => if es != .B8 then some 0x04#6 else none
      | .ssublt   => if es != .B8 then some 0x05#6 else none
      | .usublb   => if es != .B8 then some 0x06#6 else none
      | .usublt   => if es != .B8 then some 0x07#6 else none
      | .sabdlb   => if es != .B8 then some 0x0c#6 else none
      | .sabdlt   => if es != .B8 then some 0x0d#6 else none
      | .uabdlb   => if es != .B8 then some 0x0e#6 else none
      | .uabdlt   => if es != .B8 then some 0x0f#6 else none
      | .saddwb   => if es != .B8 then some 0x10#6 else none
      | .saddwt   => if es != .B8 then some 0x11#6 else none
      | .uaddwb   => if es != .B8 then some 0x12#6 else none
      | .uaddwt   => if es != .B8 then some 0x13#6 else none
      | .ssubwb   => if es != .B8 then some 0x14#6 else none
      | .ssubwt   => if es != .B8 then some 0x15#6 else none
      | .usubwb   => if es != .B8 then some 0x16#6 else none
      | .usubwt   => if es != .B8 then some 0x17#6 else none
      | .sqdmullb => if es != .B8 then some 0x18#6 else none
      | .sqdmullt => if es != .B8 then some 0x19#6 else none
      | .pmullb   => if isHD      then some 0x1a#6 else none
      | .pmullt   => if isHD      then some 0x1b#6 else none
      | .smullb   => if es != .B8 then some 0x1c#6 else none
      | .smullt   => if es != .B8 then some 0x1d#6 else none
      | .umullb   => if es != .B8 then some 0x1e#6 else none
      | .umullt   => if es != .B8 then some 0x1f#6 else none
      | .saddlbt  => if es != .B8 then some 0x20#6 else none
      | .ssublbt  => if es != .B8 then some 0x22#6 else none
      | .ssubltb  => if es != .B8 then some 0x23#6 else none
      | .eorbt    => some 0x24#6
      | .eortb    => some 0x25#6
    op6?.map fun op6 =>
      0x45000000#32 ||| put es.toBits 22 ||| put zm 16
      ||| put op6 10 ||| put zn 5 ||| put zd 0

  | .sve2WideMla es op zn zm zda =>
    let enc? : Option (BitVec 32 × BitVec 6) :=
      match op with
      | .sqdmlalbt => if es != .B8 then some (0x44000000#32, 0x02#6) else none
      | .sqdmlslbt => if es != .B8 then some (0x44000000#32, 0x03#6) else none
      | .smlalb    => if es != .B8 then some (0x44000000#32, 0x10#6) else none
      | .smlalt    => if es != .B8 then some (0x44000000#32, 0x11#6) else none
      | .umlalb    => if es != .B8 then some (0x44000000#32, 0x12#6) else none
      | .umlalt    => if es != .B8 then some (0x44000000#32, 0x13#6) else none
      | .smlslb    => if es != .B8 then some (0x44000000#32, 0x14#6) else none
      | .smlslt    => if es != .B8 then some (0x44000000#32, 0x15#6) else none
      | .umlslb    => if es != .B8 then some (0x44000000#32, 0x16#6) else none
      | .umlslt    => if es != .B8 then some (0x44000000#32, 0x17#6) else none
      | .sqdmlalb  => if es != .B8 then some (0x44000000#32, 0x18#6) else none
      | .sqdmlalt  => if es != .B8 then some (0x44000000#32, 0x19#6) else none
      | .sqdmlslb  => if es != .B8 then some (0x44000000#32, 0x1a#6) else none
      | .sqdmlslt  => if es != .B8 then some (0x44000000#32, 0x1b#6) else none
      | .sqrdmlah  => some (0x44000000#32, 0x1c#6)
      | .sqrdmlsh  => some (0x44000000#32, 0x1d#6)
      | .sabalb    => if es != .B8 then some (0x45000000#32, 0x30#6) else none
      | .sabalt    => if es != .B8 then some (0x45000000#32, 0x31#6) else none
      | .uabalb    => if es != .B8 then some (0x45000000#32, 0x32#6) else none
      | .uabalt    => if es != .B8 then some (0x45000000#32, 0x33#6) else none
      | .saba      => some (0x45000000#32, 0x3e#6)
      | .uaba      => some (0x45000000#32, 0x3f#6)
    enc?.map fun (base, op6) =>
      base ||| put es.toBits 22 ||| put zm 16 ||| put op6 10 ||| put zn 5 ||| put zda 0

  | .sve2Adalp es unsigned pg zn zda =>
    if es == .B8 then none
    else
      let op4 : BitVec 4 := if unsigned then 5#4 else 4#4
      some (0x4400a000#32 ||| put es.toBits 22 ||| put op4 16
            ||| put pg 10 ||| put zn 5 ||| put zda 0)

  | .sve2MulUnpred es op zn zm zd =>
    let op6? : Option (BitVec 6) :=
      match op with
      | .mul      => some 0x18#6
      | .pmul     => if es == .B8 then some 0x19#6 else none
      | .smulh    => some 0x1a#6
      | .umulh    => some 0x1b#6
      | .sqdmulh  => some 0x1c#6
      | .sqrdmulh => some 0x1d#6
    op6?.map fun op6 =>
      0x04200000#32 ||| put es.toBits 22 ||| put zm 16
      ||| put op6 10 ||| put zn 5 ||| put zd 0

  | .sve2Indexed es op zn zm zd idx =>
    match op with
    | .mla | .mls | .sqrdmlah | .sqrdmlsh | .sqdmulh | .sqrdmulh | .mul =>
      let op6 : BitVec 6 :=
        match op with
        | .mla      => 0x02#6
        | .mls      => 0x03#6
        | .sqrdmlah => 0x04#6
        | .sqrdmlsh => 0x05#6
        | .sqdmulh  => 0x3c#6
        | .sqrdmulh => 0x3d#6
        | _         => 0x3e#6
      (encodeIndexedHSD es zm idx).map fun hsdBits =>
        0x44200000#32 ||| hsdBits ||| put op6 10 ||| put zn 5 ||| put zd 0
    | _ =>
      let (op4, isTop) : BitVec 4 × Bool :=
        match op with
        | .sqdmlalb => (0x2#4, false)
        | .sqdmlalt => (0x2#4, true)
        | .sqdmlslb => (0x3#4, false)
        | .sqdmlslt => (0x3#4, true)
        | .smlalb   => (0x8#4, false)
        | .smlalt   => (0x8#4, true)
        | .umlalb   => (0x9#4, false)
        | .umlalt   => (0x9#4, true)
        | .smlslb   => (0xa#4, false)
        | .smlslt   => (0xa#4, true)
        | .umlslb   => (0xb#4, false)
        | .umlslt   => (0xb#4, true)
        | .smullb   => (0xc#4, false)
        | .smullt   => (0xc#4, true)
        | .umullb   => (0xd#4, false)
        | .umullt   => (0xd#4, true)
        | .sqdmullb => (0xe#4, false)
        | _         => (0xe#4, true)
      (encodeIndexedWideSD es zm idx).map fun wideBits =>
        0x44200000#32 ||| wideBits ||| put op4 12 ||| putBit isTop 10
        ||| put zn 5 ||| put zd 0

  | .sve2ShiftNarrow es op zn zd shift =>
    let op6 : BitVec 6 :=
      match op with
      | .sqshrunb  => 0x00#6
      | .sqshrunt  => 0x01#6
      | .sqrshrunb => 0x02#6
      | .sqrshrunt => 0x03#6
      | .shrnb     => 0x04#6
      | .shrnt     => 0x05#6
      | .rshrnb    => 0x06#6
      | .rshrnt    => 0x07#6
      | .sqshrnb   => 0x08#6
      | .sqshrnt   => 0x09#6
      | .sqrshrnb  => 0x0a#6
      | .sqrshrnt  => 0x0b#6
      | .uqshrnb   => 0x0c#6
      | .uqshrnt   => 0x0d#6
      | .uqrshrnb  => 0x0e#6
      | .uqrshrnt  => 0x0f#6
    (encodeTsize3Shift es false shift).map fun (tsize3, imm3) =>
      0x45200000#32 ||| putBit (tsize3.getLsbD 2) 22 ||| put (tsize3.extractLsb' 0 2) 19
      ||| put imm3 16 ||| put op6 10 ||| put zn 5 ||| put zd 0

  | .sve2AddSubNarrow es op zn zm zd =>
    if es == .B8 then none
    else
      let op6 : BitVec 6 :=
        match op with
        | .addhnb  => 0x18#6
        | .addhnt  => 0x19#6
        | .raddhnb => 0x1a#6
        | .raddhnt => 0x1b#6
        | .subhnb  => 0x1c#6
        | .subhnt  => 0x1d#6
        | .rsubhnb => 0x1e#6
        | .rsubhnt => 0x1f#6
      some (0x45200000#32 ||| put es.toBits 22 ||| put zm 16
            ||| put op6 10 ||| put zn 5 ||| put zd 0)

  | .sve2ExtractNarrow es op zn zd =>
    let tsize3? : Option (BitVec 3) :=
      match es with
      | .H16 => some 1#3
      | .S32 => some 2#3
      | .D64 => some 4#3
      | .B8  => none
    let op6 : BitVec 6 :=
      match op with
      | .sqxtnb  => 0x10#6
      | .sqxtnt  => 0x11#6
      | .uqxtnb  => 0x12#6
      | .uqxtnt  => 0x13#6
      | .sqxtunb => 0x14#6
      | .sqxtunt => 0x15#6
    tsize3?.map fun tsize3 =>
      0x45200000#32 ||| putBit (tsize3.getLsbD 2) 22 ||| put (tsize3.extractLsb' 0 2) 19
      ||| put op6 10 ||| put zn 5 ||| put zd 0

  | .sve2BitTernary op zn zm zda =>
    let (sz, op6) : BitVec 2 × BitVec 6 :=
      match op with
      | .eor3  => (0#2, 0x0e#6)
      | .bcax  => (1#2, 0x0e#6)
      | .bsl   => (0#2, 0x0f#6)
      | .bsl1n => (1#2, 0x0f#6)
      | .bsl2n => (2#2, 0x0f#6)
      | .nbsl  => (3#2, 0x0f#6)
    some (0x04200000#32 ||| put sz 22 ||| put zm 16 ||| put op6 10 ||| put zn 5 ||| put zda 0)

  | .sve2Xar es zm zdn rot =>
    (encodeTsize4Shift es false rot).map fun (tsize, imm3) =>
      0x04203400#32 ||| put (tsize.extractLsb' 2 2) 22 ||| put (tsize.extractLsb' 0 2) 19
      ||| put imm3 16 ||| put zm 5 ||| put zdn 0

  -- Group F: SVE Floating-Point
  | .fpBinUnpred es op zn zm zd =>
    if es == .B8 then none
    else
      let op3 : BitVec 3 :=
        match op with
        | .fadd => 0#3
        | .fsub => 1#3
        | .fmul => 2#3
      some (0x65000000#32 ||| put es.toBits 22 ||| put zm 16
            ||| put op3 10 ||| put zn 5 ||| put zd 0)

  | .fpBinPred es op pg zm zdn =>
    if es == .B8 then none
    else
      let op4 : BitVec 4 :=
        match op with
        | .fadd   => 0#4
        | .fsub   => 1#4
        | .fmul   => 2#4
        | .fsubr  => 3#4
        | .fmaxnm => 4#4
        | .fminnm => 5#4
        | .fmax   => 6#4
        | .fmin   => 7#4
        | .fabd   => 8#4
        | .fdivr  => 12#4
        | .fdiv   => 13#4
      some (0x65008000#32 ||| put es.toBits 22 ||| put op4 16
            ||| put pg 10 ||| put zm 5 ||| put zdn 0)

  | .fpBinImmPred es op pg zdn i1 =>
    if es == .B8 then none
    else
      let op3 : BitVec 3 :=
        match op with
        | .fadd   => 0#3
        | .fsub   => 1#3
        | .fmul   => 2#3
        | .fsubr  => 3#3
        | .fmaxnm => 4#3
        | .fminnm => 5#3
        | .fmax   => 6#3
        | .fmin   => 7#3
      some (0x65188000#32 ||| put es.toBits 22 ||| put op3 16
            ||| put pg 10 ||| putBit i1 5 ||| put zdn 0)

  | .fpUnaryPred es op pg zn zd =>
    match op with
    | .fabs =>
      if es == .B8 then none
      else some (0x041ca000#32 ||| put es.toBits 22 ||| put pg 10 ||| put zn 5 ||| put zd 0)
    | .fneg =>
      if es == .B8 then none
      else some (0x041da000#32 ||| put es.toBits 22 ||| put pg 10 ||| put zn 5 ||| put zd 0)
    | .fsqrt =>
      if es == .B8 then none
      else some (0x650da000#32 ||| put es.toBits 22 ||| put pg 10 ||| put zn 5 ||| put zd 0)
    | .fcvt srcSz dstSz =>
      let enc? : Option (BitVec 2 × BitVec 2) :=
        match es, srcSz, dstSz with
        | .S32, .S32, .H16 => some (2#2, 0#2)
        | .S32, .H16, .S32 => some (2#2, 1#2)
        | .D64, .D64, .H16 => some (3#2, 0#2)
        | .D64, .H16, .D64 => some (3#2, 1#2)
        | .D64, .D64, .S32 => some (3#2, 2#2)
        | .D64, .S32, .D64 => some (3#2, 3#2)
        | _,    _,    _    => none
      enc?.map fun (sz, opc2) =>
        0x6508a000#32 ||| put sz 22 ||| put opc2 16 ||| put pg 10 ||| put zn 5 ||| put zd 0
    | .intToFp u intSz fpSz =>
      let enc? : Option (BitVec 2 × BitVec 2) :=
        match es, intSz, fpSz with
        | .H16, .H16, .H16 => some (1#2, 1#2)
        | .S32, .S32, .H16 => some (1#2, 2#2)
        | .D64, .D64, .H16 => some (1#2, 3#2)
        | .S32, .S32, .S32 => some (2#2, 2#2)
        | .D64, .S32, .D64 => some (3#2, 0#2)
        | .D64, .D64, .S32 => some (3#2, 2#2)
        | .D64, .D64, .D64 => some (3#2, 3#2)
        | _,    _,    _    => none
      enc?.map fun (sz, opc2) =>
        0x6510a000#32 ||| put sz 22 ||| put opc2 17 ||| putBit u 16
        ||| put pg 10 ||| put zn 5 ||| put zd 0
    | .fpToInt u fpSz intSz =>
      let enc? : Option (BitVec 2 × BitVec 2) :=
        match es, fpSz, intSz with
        | .H16, .H16, .H16 => some (1#2, 1#2)
        | .S32, .H16, .S32 => some (1#2, 2#2)
        | .D64, .H16, .D64 => some (1#2, 3#2)
        | .S32, .S32, .S32 => some (2#2, 2#2)
        | .D64, .D64, .S32 => some (3#2, 0#2)
        | .D64, .S32, .D64 => some (3#2, 2#2)
        | .D64, .D64, .D64 => some (3#2, 3#2)
        | _,    _,    _    => none
      enc?.map fun (sz, opc2) =>
        0x6518a000#32 ||| put sz 22 ||| put opc2 17 ||| putBit u 16
        ||| put pg 10 ||| put zn 5 ||| put zd 0

  | .fpMlaPred es op pg zn zm zda =>
    if es == .B8 then none
    else
      let (op3, r20, r5) : BitVec 3 × BitVec 5 × BitVec 5 :=
        match op with
        | .fmla  => (0#3, zm, zn)
        | .fmls  => (1#3, zm, zn)
        | .fnmla => (2#3, zm, zn)
        | .fnmls => (3#3, zm, zn)
        | .fmad  => (4#3, zn, zm)
        | .fmsb  => (5#3, zn, zm)
        | .fnmad => (6#3, zn, zm)
        | .fnmsb => (7#3, zn, zm)
      some (0x65200000#32 ||| put es.toBits 22 ||| put r20 16 ||| put op3 13
            ||| put pg 10 ||| put r5 5 ||| put zda 0)

  | .fpMlaIdx es op zn zm zd idx =>
    let op6 : BitVec 6 :=
      match op with
      | .fmla => 0x00#6
      | .fmls => 0x01#6
      | .fmul => 0x08#6
    (encodeIndexedHSD es zm idx).map fun hsdBits =>
      0x64200000#32 ||| hsdBits ||| put op6 10 ||| put zn 5 ||| put zd 0

  | .fpCmpVec es op pg zn zm pd =>
    if es == .B8 then none
    else
      let enc? : Option (BitVec 3 × Bool) :=
        match op with
        | .ge => some (2#3, false)
        | .gt => some (2#3, true)
        | .eq => some (3#3, false)
        | .ne => some (3#3, true)
        | .uo => some (6#3, false)
        | _   => none
      enc?.map fun (op3, o3) =>
        0x65000000#32 ||| put es.toBits 22 ||| put zm 16 ||| put op3 13
        ||| put pg 10 ||| put zn 5 ||| putBit o3 4 ||| put pd 0

  | .fpCmpZero es op pg zn pd =>
    if es == .B8 then none
    else
      let enc? : Option (BitVec 4 × Bool) :=
        match op with
        | .ge => some (0#4, false)
        | .gt => some (0#4, true)
        | .lt => some (1#4, false)
        | .le => some (1#4, true)
        | .eq => some (2#4, false)
        | .ne => some (3#4, false)
        | .uo => none
      enc?.map fun (op4, ne) =>
        0x65102000#32 ||| put es.toBits 22 ||| put op4 16
        ||| put pg 10 ||| put zn 5 ||| putBit ne 4 ||| put pd 0

  | .fpDupImm es zd imm8 =>
    if es == .B8 then none
    else
      some (0x2539c000#32 ||| put es.toBits 22 ||| put imm8 5 ||| put zd 0)

  | .fpCpyImm es pg zd imm8 =>
    if es == .B8 then none
    else
      some (0x0510c000#32 ||| put es.toBits 22 ||| put pg 16 ||| put imm8 5 ||| put zd 0)

  | .fpReduce es op pg zn vd =>
    if es == .B8 then none
    else
      let op4 : BitVec 4 :=
        match op with
        | .faddv   => 0#4
        | .fmaxnmv => 4#4
        | .fminnmv => 5#4
        | .fmaxv   => 6#4
        | .fminv   => 7#4
      some (0x65002000#32 ||| put es.toBits 22 ||| put op4 16
            ||| put pg 10 ||| put zn 5 ||| put vd 0)

end Sve
end Arm64
