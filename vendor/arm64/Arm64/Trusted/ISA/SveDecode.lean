/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.SveSyntax

/-!
# ARMv9 SVE / SVE2 32-Bit Instruction Decoder (`Arm64.Trusted.ISA.SveDecode`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**:
  - `Arm64.Sve.decode`: fail-closed partial decoder `BitVec 32 → Option SveInstr` for the A64 SVE
    and SVE2 encoding space (`bits[28:25] == 0b0010`), covering VL/predicate/FFR control,
    contiguous/broadcast/interleaved/gather/scatter memory ops, SVE/SVE2 integer/DSP/ternary ALU,
    and SVE floating-point. Returns `none` for non-SVE words, reserved or architecturally
    `UNDEFINED` encodings, and unmodeled extensions (SVE2.1 128-bit elements, SVE2.2 zeroing FP
    unary `/Z` in `0x64`, complex/crypto/histogram instructions).
  - `Arm64.Sve.sveDecodeBitMasks`: 13-bit SVE logical/dupm bitmask decoder (`imm13 = N:immr:imms`).
  - Per-top-byte sub-decoders `decode04`, `decode05`, `decode24`, `decode25`, `decode44`,
    `decode45`, `decode64`, `decode65`, `decode84_85`, `decodeA4_A5`, `decodeC4_C5`, `decodeE4_E5`.
- **AST Representation Conventions**:
  - `intMlaPred` (`MLA`/`MLS`/`MAD`/`MSB`) and `fpMlaPred` (`FMLA`/`FMLS`/`FNMLA`/`FNMLS`/
    `FMAD`/`FMSB`/`FNMAD`/`FNMSB`) both normalize destructive multiply-add (`*AD`/`*SB`) operands
    to `(zn := Za, zm := Zm, zda := Zdn)`, compensating for the hardware field swap between `MAD`
    (`Zm[20:16], Za[9:5]`) and `FMAD` (`Za[20:16], Zm[9:5]`).
  - `intCmpImm` stores unsigned 7-bit immediates directly (`HI`/`HS`/`LO`/`LS`) and sign-extends
    signed 5-bit immediates to 7 bits (`EQ`/`NE`/`GE`/`GT`/`LE`/`LT`).
  - `splice` normalizes both destructive (`zn := zdn, zm := zm, zd := zdn`) and constructive
    (`zn := zn, zm := zn + 1#5, zd := zd`) forms to `(s1, s2, dst)`.
  - `sraImm` (`SSHLLB/T`, `USHLLB/T`) and `sve2ShiftNarrow` (`SHRNB/T`..`UQRSHRNT`) record the
    narrow element size `es = 8 << HighestSetBitNZ(tsize3)` (`B8`/`H16`/`S32`), matching ARM ASL;
    `sve2ExtractNarrow`, `sve2AddSubNarrow`, `sve2WideBin`, `sve2WideMla`, and widening
    `sve2Indexed` record the wide element size (`H16`/`S32`/`D64`).
-/

@[expose] public section

namespace Arm64
namespace Sve

/-! ## Shared Bitmask, Shift, Size, & Memory Sub-Decoders -/

/-- Compute `levels = esize - 1` (`1`, `3`, `7`, `15`, `31`, or `63`) from `(immN, imms)` for
    ARM's `DecodeBitMasks`, returning `0#6` when `immN::NOT(imms) == 000000x` (`UNDEFINED`). -/
def sveBitMasksLevels (immN : Bool) (imms : BitVec 6) : BitVec 6 :=
  if immN then 63#6
  else if !(imms.getLsbD 5) then 31#6
  else if !(imms.getLsbD 4) then 15#6
  else if !(imms.getLsbD 3) then 7#6
  else if !(imms.getLsbD 2) then 3#6
  else if !(imms.getLsbD 1) then 1#6
  else 0#6

/-- Decode a 13-bit SVE logical/dupm bitmask immediate (`imm13 = N[12] : immr[11:6] : imms[5:0]`)
    into its replicated 64-bit mask per ARM `DecodeBitMasks{64}(N, imms, immr, TRUE)`, or `none`
    if `UNDEFINED` (`levels == 0` or `(imms &&& levels) == levels`). -/
def sveDecodeBitMasks (imm13 : BitVec 13) : Option (BitVec 64) :=
  let immN := imm13.getLsbD 12
  let immr := imm13.extractLsb' 6 6
  let imms := imm13.extractLsb' 0 6
  let levels := sveBitMasksLevels immN imms
  let s : BitVec 6 := imms &&& levels
  if levels == 0#6 || s == levels then none
  else
    let r : BitVec 6 := immr &&& levels
    let elemOnes : BitVec 64 := (2#64 <<< s.zeroExtend 64) - 1#64
    let elemMask : BitVec 64 := (2#64 <<< levels.zeroExtend 64) - 1#64
    let elemRotated : BitVec 64 :=
      if r == 0#6 then elemOnes
      else
        let shlAmt : BitVec 6 := (levels - r) + 1#6
        ((elemOnes >>> r.zeroExtend 64) ||| (elemOnes <<< shlAmt.zeroExtend 64)) &&& elemMask
    let r2  := if levels.ule 1#6  then elemRotated ||| (elemRotated <<< 2#64)  else elemRotated
    let r4  := if levels.ule 3#6  then r2  ||| (r2  <<< 4#64)  else r2
    let r8  := if levels.ule 7#6  then r4  ||| (r4  <<< 8#64)  else r4
    let r16 := if levels.ule 15#6 then r8  ||| (r8  <<< 16#64) else r8
    some (if levels.ule 31#6 then r16 ||| (r16 <<< 32#64) else r16)

/-- Decode a 4-bit `tsize = tszh::tszl` into `SveElemSize` via `8 << HighestSetBitNZ(tsize)`,
    returning `none` when `tsize == 0000` (`UNDEFINED`). -/
def decodeTsize4 (tsize : BitVec 4) : Option SveElemSize :=
  if tsize.getLsbD 3 then some .D64
  else if tsize.getLsbD 2 then some .S32
  else if tsize.getLsbD 1 then some .H16
  else if tsize.getLsbD 0 then some .B8
  else none

/-- Decode a 3-bit `tsize = tszh::tszl` into narrow `SveElemSize` (`B8`/`H16`/`S32`) via
    `8 << HighestSetBitNZ(tsize)`, returning `none` when `tsize == 000` (`UNDEFINED`). -/
def decodeTsize3 (tsize : BitVec 3) : Option SveElemSize :=
  if tsize.getLsbD 2 then some .S32
  else if tsize.getLsbD 1 then some .H16
  else if tsize.getLsbD 0 then some .B8
  else none

/-- Decode the 4-bit SVE load `dtype` table shared by `LD1`/`LDFF1`/`LDNF1` (`bits[24:21]`) and
    `LD1R` (`bits[24:23] ++ bits[14:13]`) into `(containerEs, memSize, signed)`. -/
def decodeLoadDtype (dtype : BitVec 4) : SveElemSize × SveElemSize × Bool :=
  match dtype.toNat with
  | 0  => (.B8,  .B8,  false)
  | 1  => (.H16, .B8,  false)
  | 2  => (.S32, .B8,  false)
  | 3  => (.D64, .B8,  false)
  | 4  => (.D64, .S32, true)
  | 5  => (.H16, .H16, false)
  | 6  => (.S32, .H16, false)
  | 7  => (.D64, .H16, false)
  | 8  => (.D64, .H16, true)
  | 9  => (.S32, .H16, true)
  | 10 => (.S32, .S32, false)
  | 11 => (.D64, .S32, false)
  | 12 => (.D64, .B8,  true)
  | 13 => (.S32, .B8,  true)
  | 14 => (.H16, .B8,  true)
  | _  => (.D64, .D64, false)

/-- Decode the container element size `es` for `ST1B/H/W/D` from `(mszBits[24:23], szBits[22:21])`.
    Rejects `sz < msz` (architecturally `UNDEFINED` or SVE2.1 128-bit elements). -/
def decodeSt1Es (mszBits szBits : BitVec 2) : Option SveElemSize :=
  if szBits.toNat < mszBits.toNat then none
  else some (SveElemSize.ofBits szBits)

/-- Decode `(es, zm, idx)` for same-width H/S/D indexed instructions (`MUL`/`MLA`/`MLS`/
    `SQDMULH`/`SQRDMULH`/`SQRDMLAH`/`SQRDMLSH`/`FMUL`/`FMLA`/`FMLS`). -/
def decodeIndexedHSD (w : BitVec 32) : SveElemSize × BitVec 5 × Nat :=
  if !(w.getLsbD 23) then
    let idx := (BitVec.ofBool (w.getLsbD 22) ++ w.extractLsb' 19 2).toNat
    (.H16, (w.extractLsb' 16 3).zeroExtend 5, idx)
  else if !(w.getLsbD 22) then
    (.S32, (w.extractLsb' 16 3).zeroExtend 5, (w.extractLsb' 19 2).toNat)
  else
    (.D64, (w.extractLsb' 16 4).zeroExtend 5, (w.extractLsb' 20 1).toNat)

/-- Decode `(es, zm, idx)` for widening S/D indexed instructions (`SMULLB/T`, `UMULLB/T`,
    `SQDMULLB/T`, `SMLALB/T`, `UMLALB/T`, `SMLSLB/T`, `UMLSLB/T`, `SQDMLALB/T`, `SQDMLSLB/T`),
    where `bit 11` supplies the LSB of the element index. -/
def decodeIndexedWideSD (w : BitVec 32) : Option (SveElemSize × BitVec 5 × Nat) :=
  if !(w.getLsbD 23) then none
  else if !(w.getLsbD 22) then
    let idx := (w.extractLsb' 19 2 ++ BitVec.ofBool (w.getLsbD 11)).toNat
    some (.S32, (w.extractLsb' 16 3).zeroExtend 5, idx)
  else
    let idx := (BitVec.ofBool (w.getLsbD 20) ++ BitVec.ofBool (w.getLsbD 11)).toNat
    some (.D64, (w.extractLsb' 16 4).zeroExtend 5, idx)

/-! ## Per-Top-Byte Decoders (`0x04` .. `0xe5`) -/

/-- Decode top byte `0x04` (`0000_0100`): integer ALU, bitwise, shifts, MLA, unary, reductions,
    VL/element-count arithmetic, ADR, SVE2 unpredicated multiplies, bitwise ternary, and XAR. -/
def decode04 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let b21 := w.getLsbD 21
  let b20 := w.getLsbD 20
  let rn := w.extractLsb' 5 5
  let rd := w.extractLsb' 0 5
  if !b21 then
    let pg := w.extractLsb' 10 3
    let op15_13 := (w.extractLsb' 13 3).toNat
    let op19_16 := (w.extractLsb' 16 4).toNat
    match op15_13 with
    | 0 =>
      -- Predicated integer binary arithmetic, mul, div, bitwise
      if !b20 then
        let op? : Option SveIntBinPredOp :=
          match op19_16 with
          | 0  => some .add
          | 1  => some .sub
          | 3  => some .subr
          | 8  => some .smax
          | 9  => some .umax
          | 10 => some .smin
          | 11 => some .umin
          | 12 => some .sabd
          | 13 => some .uabd
          | _  => none
        op?.map fun op => .intBinPred es op pg rn rd
      else
        match op19_16 with
        | 0  => some (.intBinPred es .mul pg rn rd)
        | 2  => some (.intBinPred es .smulh pg rn rd)
        | 3  => some (.intBinPred es .umulh pg rn rd)
        | 4  => if sizeBits.getLsbD 1 then some (.intBinPred es .sdiv pg rn rd) else none
        | 5  => if sizeBits.getLsbD 1 then some (.intBinPred es .udiv pg rn rd) else none
        | 6  => if sizeBits.getLsbD 1 then some (.intBinPred es .sdivr pg rn rd) else none
        | 7  => if sizeBits.getLsbD 1 then some (.intBinPred es .udivr pg rn rd) else none
        | 8  => some (.intBinPred es .orr pg rn rd)
        | 9  => some (.intBinPred es .eor pg rn rd)
        | 10 => some (.intBinPred es .and pg rn rd)
        | 11 => some (.intBinPred es .bic pg rn rd)
        | _  => none
    | 1 =>
      -- Integer/bitwise horizontal reductions and predicated MOVPRFX
      if !b20 then
        match op19_16 with
        | 0  => if sizeBits != 3#2 then some (.intReduce es .saddv pg rn rd) else none
        | 1  => some (.intReduce es .uaddv pg rn rd)
        | 8  => some (.intReduce es .smaxv pg rn rd)
        | 9  => some (.intReduce es .umaxv pg rn rd)
        | 10 => some (.intReduce es .sminv pg rn rd)
        | 11 => some (.intReduce es .uminv pg rn rd)
        | _  => none
      else
        match op19_16 with
        | 0  => some (.movprfxPred es true pg rn rd)
        | 1  => some (.movprfxPred es false pg rn rd)
        | 8  => some (.intReduce es .orv pg rn rd)
        | 9  => some (.intReduce es .eorv pg rn rd)
        | 10 => some (.intReduce es .andv pg rn rd)
        | _  => none
    | 2 => some (.intMlaPred es .mla pg rn (w.extractLsb' 16 5) rd)
    | 3 => some (.intMlaPred es .mls pg rn (w.extractLsb' 16 5) rd)
    | 4 =>
      -- Predicated immediate shifts, vector shifts, and wide shifts
      if !b20 then
        let tsize := sizeBits ++ w.extractLsb' 8 2
        let imm3 := w.extractLsb' 5 3
        match decodeTsize4 tsize with
        | none => none
        | some ses =>
          let imm := (tsize ++ imm3).toNat
          let rsh := 2 * ses.bits - imm
          let lsh := imm - ses.bits
          match op19_16 with
          | 0  => some (.shiftImmPred ses .asr pg rd rsh)
          | 1  => some (.shiftImmPred ses .lsr pg rd rsh)
          | 3  => some (.shiftImmPred ses .lsl pg rd lsh)
          | 4  => some (.shiftImmPred ses .asrd pg rd rsh)
          | 6  => some (.shiftImmPred ses .sqshl pg rd lsh)
          | 7  => some (.shiftImmPred ses .uqshl pg rd lsh)
          | 12 => some (.shiftImmPred ses .srshr pg rd rsh)
          | 13 => some (.shiftImmPred ses .urshr pg rd rsh)
          | 15 => some (.shiftImmPred ses .sqshlu pg rd lsh)
          | _  => none
      else
        match op19_16 with
        | 0  => some (.shiftVecPred es .asr pg rn rd)
        | 1  => some (.shiftVecPred es .lsr pg rn rd)
        | 3  => some (.shiftVecPred es .lsl pg rn rd)
        | 4  => some (.shiftVecPred es .asrr pg rn rd)
        | 5  => some (.shiftVecPred es .lsrr pg rn rd)
        | 7  => some (.shiftVecPred es .lslr pg rn rd)
        | 8  => if sizeBits != 3#2 then some (.shiftWide es .asr (some pg) rd rn rd) else none
        | 9  => if sizeBits != 3#2 then some (.shiftWide es .lsr (some pg) rd rn rd) else none
        | 11 => if sizeBits != 3#2 then some (.shiftWide es .lsl (some pg) rd rn rd) else none
        | _  => none
    | 5 =>
      -- Predicated unary (integer, extend, FABS/FNEG merging-only)
      let zeroing := !b20
      match op19_16 with
      | 0  => if sizeBits != 0#2 then some (.intUnaryPred es .sxtb zeroing pg rn rd) else none
      | 1  => if sizeBits != 0#2 then some (.intUnaryPred es .uxtb zeroing pg rn rd) else none
      | 2  => if sizeBits.getLsbD 1 then some (.intUnaryPred es .sxth zeroing pg rn rd) else none
      | 3  => if sizeBits.getLsbD 1 then some (.intUnaryPred es .uxth zeroing pg rn rd) else none
      | 4  => if sizeBits == 3#2 then some (.intUnaryPred es .sxtw zeroing pg rn rd) else none
      | 5  => if sizeBits == 3#2 then some (.intUnaryPred es .uxtw zeroing pg rn rd) else none
      | 6  => some (.intUnaryPred es .abs zeroing pg rn rd)
      | 7  => some (.intUnaryPred es .neg zeroing pg rn rd)
      | 8  => some (.intUnaryPred es .cls zeroing pg rn rd)
      | 9  => some (.intUnaryPred es .clz zeroing pg rn rd)
      | 10 => some (.intUnaryPred es .cnt zeroing pg rn rd)
      | 11 => some (.intUnaryPred es .cnot zeroing pg rn rd)
      | 12 => if sizeBits != 0#2 && !zeroing then some (.fpUnaryPred es .fabs pg rn rd) else none
      | 13 => if sizeBits != 0#2 && !zeroing then some (.fpUnaryPred es .fneg pg rn rd) else none
      | 14 => some (.intUnaryPred es .not zeroing pg rn rd)
      | _  => none
    | 6 => some (.intMlaPred es .mad pg rn (w.extractLsb' 16 5) rd)
    | _ => some (.intMlaPred es .msb pg rn (w.extractLsb' 16 5) rd)
  else
    -- bit 21 == 1: unpredicated integer/bitwise/shift/mul/ternary, INDEX, ADR, ADDVL/PL/RDVL, CNT/INC/DEC
    let zm := w.extractLsb' 16 5
    let op15_10 := (w.extractLsb' 10 6).toNat
    match op15_10 with
    | 0x00 => some (.intBinUnpred es .add rn zm rd)
    | 0x01 => some (.intBinUnpred es .sub rn zm rd)
    | 0x04 => some (.intBinUnpred es .sqadd rn zm rd)
    | 0x05 => some (.intBinUnpred es .uqadd rn zm rd)
    | 0x06 => some (.intBinUnpred es .sqsub rn zm rd)
    | 0x07 => some (.intBinUnpred es .uqsub rn zm rd)
    | 0x0c =>
      let op : SveBitOp :=
        match sizeBits.toNat with
        | 0 => .and
        | 1 => .orr
        | 2 => .eor
        | _ => .bic
      some (.bitBinUnpred op rn zm rd)
    | 0x0d =>
      -- XAR (SVE2)
      let tsize := sizeBits ++ w.extractLsb' 19 2
      let imm3 := w.extractLsb' 16 3
      match decodeTsize4 tsize with
      | none => none
      | some ses =>
        let rot := 2 * ses.bits - (tsize ++ imm3).toNat
        some (.sve2Xar ses rn rd rot)
    | 0x0e =>
      -- EOR3 / BCAX (SVE2): Zk[9:5], Zm[20:16], Zdn[4:0]
      match sizeBits.toNat with
      | 0 => some (.sve2BitTernary .eor3 rn zm rd)
      | 1 => some (.sve2BitTernary .bcax rn zm rd)
      | _ => none
    | 0x0f =>
      -- BSL / BSL1N / BSL2N / NBSL (SVE2): Zk[9:5], Zm[20:16], Zdn[4:0]
      let op : Sve2BitTernaryOp :=
        match sizeBits.toNat with
        | 0 => .bsl
        | 1 => .bsl1n
        | 2 => .bsl2n
        | _ => .nbsl
      some (.sve2BitTernary op rn zm rd)
    | 0x10 => some (.index es false false rn zm rd)
    | 0x11 => some (.index es true  false rn zm rd)
    | 0x12 => some (.index es false true  rn zm rd)
    | 0x13 => some (.index es true  true  rn zm rd)
    | 0x14 | 0x15 =>
      -- ADDVL / ADDPL / RDVL (`imm6[10:5]` uses bit 10)
      let imm6 := w.extractLsb' 5 6
      match sizeBits.toNat with
      | 0 => some (.addvl rd zm imm6)
      | 1 => some (.addpl rd zm imm6)
      | 2 => if zm == 31#5 then some (.rdvl rd imm6) else none
      | _ => none
    | 0x18 => some (.sve2MulUnpred es .mul rn zm rd)
    | 0x19 => if sizeBits == 0#2 then some (.sve2MulUnpred .B8 .pmul rn zm rd) else none
    | 0x1a => some (.sve2MulUnpred es .smulh rn zm rd)
    | 0x1b => some (.sve2MulUnpred es .umulh rn zm rd)
    | 0x1c => some (.sve2MulUnpred es .sqdmulh rn zm rd)
    | 0x1d => some (.sve2MulUnpred es .sqrdmulh rn zm rd)
    | 0x20 => if sizeBits != 3#2 then some (.shiftWide es .asr none rn zm rd) else none
    | 0x21 => if sizeBits != 3#2 then some (.shiftWide es .lsr none rn zm rd) else none
    | 0x23 => if sizeBits != 3#2 then some (.shiftWide es .lsl none rn zm rd) else none
    | 0x24 | 0x25 | 0x27 =>
      let tsize := sizeBits ++ w.extractLsb' 19 2
      let imm3 := w.extractLsb' 16 3
      match decodeTsize4 tsize with
      | none => none
      | some ses =>
        let imm := (tsize ++ imm3).toNat
        match op15_10 with
        | 0x24 => some (.shiftImmUnpred ses .asr rn rd (2 * ses.bits - imm))
        | 0x25 => some (.shiftImmUnpred ses .lsr rn rd (2 * ses.bits - imm))
        | _    => some (.shiftImmUnpred ses .lsl rn rd (imm - ses.bits))
    | 0x28 | 0x29 | 0x2a | 0x2b =>
      -- ADR (`msz[11:10]`)
      let shift := (w.extractLsb' 10 2).toNat
      match sizeBits.toNat with
      | 0 => some (.adr true  true  true  shift rn zm rd)
      | 1 => some (.adr true  false true  shift rn zm rd)
      | 2 => some (.adr false false false shift rn zm rd)
      | _ => some (.adr true  false false shift rn zm rd)
    | 0x2f =>
      if sizeBits == 0#2 && zm == 0#5 then some (.movprfxUnpred rn rd) else none
    | 0x30 | 0x31 | 0x32 | 0x33 =>
      -- Vector INC/DEC (H/W/D only; B8 is UNALLOCATED)
      if sizeBits == 0#2 then none
      else
        let imm4 := w.extractLsb' 16 4
        if b20 then
          match op15_10 with
          | 0x30 => some (.incDecVec es .wrap false rd rn imm4)
          | 0x31 => some (.incDecVec es .wrap true  rd rn imm4)
          | _    => none
        else
          match op15_10 with
          | 0x30 => some (.incDecVec es .sq false rd rn imm4)
          | 0x31 => some (.incDecVec es .uq false rd rn imm4)
          | 0x32 => some (.incDecVec es .sq true  rd rn imm4)
          | _    => some (.incDecVec es .uq true  rd rn imm4)
    | 0x38 | 0x39 =>
      let imm4 := w.extractLsb' 16 4
      if !b20 then
        if op15_10 == 0x38 then some (.cntElem es rd rn imm4) else none
      else
        some (.incDecScalar es .wrap (op15_10 == 0x39) false rd rn imm4)
    | 0x3c | 0x3d | 0x3e | 0x3f =>
      let imm4 := w.extractLsb' 16 4
      let is32 := !b20
      match op15_10 with
      | 0x3c => some (.incDecScalar es .sq false is32 rd rn imm4)
      | 0x3d => some (.incDecScalar es .uq false is32 rd rn imm4)
      | 0x3e => some (.incDecScalar es .sq true  is32 rd rn imm4)
      | _    => some (.incDecScalar es .uq true  is32 rd rn imm4)
    | _ => none

/-- Decode top byte `0x05` (`0000_0101`): logical/dupm immediates, predicated CPY/FCPY,
    DUP/INSR/LAST/CLAST/SPLICE/COMPACT/EXT/TBL/TBX/SEL/REV/UNPK, and vector/predicate permutes. -/
def decode05 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let b21 := w.getLsbD 21
  let b20 := w.getLsbD 20
  let rn := w.extractLsb' 5 5
  let rd := w.extractLsb' 0 5
  if !b21 then
    if !b20 then
      -- Logical immediate (ORR/EOR/AND) and DUPM: bits[19:18] == 00
      if w.extractLsb' 18 2 != 0#2 then none
      else
        let imm13 := w.extractLsb' 5 13
        match sveDecodeBitMasks imm13 with
        | none => none
        | some mask =>
          match sizeBits.toNat with
          | 0 => some (.bitBinImm .orr rd imm13 mask)
          | 1 => some (.bitBinImm .eor rd imm13 mask)
          | 2 => some (.bitBinImm .and rd imm13 mask)
          | _ => some (.dupm rd imm13 mask)
    else
      -- Predicated CPY (imm) and FCPY (imm)
      let pg4 := w.extractLsb' 16 4
      let imm8 := w.extractLsb' 5 8
      if !(w.getLsbD 15) then
        let zeroing := !(w.getLsbD 14)
        let sh := w.getLsbD 13
        if sizeBits == 0#2 && sh then none
        else some (.cpyImm es zeroing pg4 rd imm8 sh)
      else if w.extractLsb' 13 3 == 6#3 then
        if sizeBits == 0#2 then none
        else some (.fpCpyImm es pg4 rd imm8)
      else none
  else
    let zm := w.extractLsb' 16 5
    let pg := w.extractLsb' 10 3
    let op15_13 := (w.extractLsb' 13 3).toNat
    let op12_10 := (w.extractLsb' 10 3).toNat
    let op19_16 := (w.extractLsb' 16 4).toNat
    match op15_13 with
    | 0 =>
      -- EXT (destructive: sizeBits=00, constructive: sizeBits=01)
      let imm8 := w.extractLsb' 16 5 ++ w.extractLsb' 10 3
      match sizeBits.toNat with
      | 0 => some (.extDes rd rn imm8)
      | 1 => some (.extCon rn rd imm8)
      | _ => none
    | 1 =>
      match op12_10 with
      | 0 =>
        -- DUP (indexed element): tsz == 00000 is UNDEF; tsz == 10000 (Q128) is unmodeled
        let tsz := zm
        let imm7 := (sizeBits ++ tsz).toNat
        if tsz.getLsbD 0 then some (.dupElem .B8  rn rd (imm7 >>> 1))
        else if tsz.getLsbD 1 then some (.dupElem .H16 rn rd (imm7 >>> 2))
        else if tsz.getLsbD 2 then some (.dupElem .S32 rn rd (imm7 >>> 3))
        else if tsz.getLsbD 3 then some (.dupElem .D64 rn rd (imm7 >>> 4))
        else none
      | 2 => some (.tbl2 es rn zm rd)
      | 3 => some (.tbx es rn zm rd)
      | 4 => some (.tbl1 es rn zm rd)
      | 6 =>
        match zm.toNat with
        | 0x00 => some (.dupGpr es rn rd)
        | 0x04 => some (.insrGpr es rn rd)
        | 0x10 => if sizeBits != 0#2 then some (.unpkVec es .sunpklo rn rd) else none
        | 0x11 => if sizeBits != 0#2 then some (.unpkVec es .sunpkhi rn rd) else none
        | 0x12 => if sizeBits != 0#2 then some (.unpkVec es .uunpklo rn rd) else none
        | 0x13 => if sizeBits != 0#2 then some (.unpkVec es .uunpkhi rn rd) else none
        | 0x14 => some (.insrSimd es rn rd)
        | 0x18 => some (.revVec es rn rd)
        | _    => none
      | _ => none
    | 2 =>
      -- Predicate permute, predicate REV, PUNPKLO/HI (require bit 9 == 0 and bit 4 == 0)
      if w.getLsbD 9 || w.getLsbD 4 then none
      else
        let pn4 := w.extractLsb' 5 4
        let pd4 := w.extractLsb' 0 4
        if !b20 then
          let pm4 := w.extractLsb' 16 4
          let op? : Option SvePermuteOp :=
            match op12_10 with
            | 0 => some .zip1
            | 1 => some .zip2
            | 2 => some .uzp1
            | 3 => some .uzp2
            | 4 => some .trn1
            | 5 => some .trn2
            | _ => none
          op?.map fun op => .predPermute es op pn4 pm4 pd4
        else if op12_10 != 0 then none
        else
          match op19_16 with
          | 0 => if sizeBits == 0#2 then some (.predUnpk false pn4 pd4) else none
          | 1 => if sizeBits == 0#2 then some (.predUnpk true  pn4 pd4) else none
          | 4 => some (.predRev es pn4 pd4)
          | _ => none
    | 3 =>
      -- Vector permute (ZIP1/2, UZP1/2, TRN1/2)
      let op? : Option SvePermuteOp :=
        match op12_10 with
        | 0 => some .zip1
        | 1 => some .zip2
        | 2 => some .uzp1
        | 3 => some .uzp2
        | 4 => some .trn1
        | 5 => some .trn2
        | _ => none
      op?.map fun op => .permuteVec es op rn zm rd
    | 4 =>
      if b20 then none
      else
        match op19_16 with
        | 0  => some (.cpySimd es pg rn rd)
        | 1  => if sizeBits.getLsbD 1 then some (.compact (sizeBits.getLsbD 0) pg rn rd) else none
        | 2  => some (.lastSimd es true  pg rn rd)
        | 3  => some (.lastSimd es false pg rn rd)
        | 4  => if sizeBits != 0#2 then some (.intUnaryPred es .revb false pg rn rd) else none
        | 5  => if sizeBits.getLsbD 1 then some (.intUnaryPred es .revh false pg rn rd) else none
        | 6  => if sizeBits == 3#2 then some (.intUnaryPred es .revw false pg rn rd) else none
        | 7  => some (.intUnaryPred es .rbit false pg rn rd)
        | 8  => some (.clastVec es true  pg rn rd)
        | 9  => some (.clastVec es false pg rn rd)
        | 10 => some (.clastSimd es true  pg rn rd)
        | 11 => some (.clastSimd es false pg rn rd)
        | 12 => some (.splice es false pg rd rn rd)
        | 13 => some (.splice es true  pg rn (rn + 1#5) rd)
        | _  => none
    | 5 =>
      if !b20 then
        match op19_16 with
        | 0 => some (.lastGpr es true  pg rn rd)
        | 1 => some (.lastGpr es false pg rn rd)
        | 4 => if sizeBits != 0#2 then some (.intUnaryPred es .revb true pg rn rd) else none
        | 5 => if sizeBits.getLsbD 1 then some (.intUnaryPred es .revh true pg rn rd) else none
        | 6 => if sizeBits == 3#2 then some (.intUnaryPred es .revw true pg rn rd) else none
        | 7 => some (.intUnaryPred es .rbit true pg rn rd)
        | 8 => some (.cpyGpr es pg rn rd)
        | _ => none
      else
        match op19_16 with
        | 0 => some (.clastGpr es true  pg rn rd)
        | 1 => some (.clastGpr es false pg rn rd)
        | _ => none
    | _ =>
      -- bits[15:14] == 11: SEL (vector)
      some (.selVec es (w.extractLsb' 10 4) rn zm rd)

/-- Decode top byte `0x24` (`0010_0100`): integer vector, wide-element, and unsigned immediate
    comparisons. -/
def decode24 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let pg := w.extractLsb' 10 3
  let zn := w.extractLsb' 5 5
  let ne := w.getLsbD 4
  let pd := w.extractLsb' 0 4
  if !(w.getLsbD 21) then
    let zm := w.extractLsb' 16 5
    match (w.extractLsb' 13 3).toNat with
    | 0 => some (.intCmpVec es (if ne then .hi else .hs) pg zn zm pd)
    | 4 => some (.intCmpVec es (if ne then .gt else .ge) pg zn zm pd)
    | 5 => some (.intCmpVec es (if ne then .ne else .eq) pg zn zm pd)
    | 1 => if sizeBits != 3#2 then some (.intCmpWide es (if ne then .ne else .eq) pg zn zm pd) else none
    | 2 => if sizeBits != 3#2 then some (.intCmpWide es (if ne then .gt else .ge) pg zn zm pd) else none
    | 3 => if sizeBits != 3#2 then some (.intCmpWide es (if ne then .le else .lt) pg zn zm pd) else none
    | 6 => if sizeBits != 3#2 then some (.intCmpWide es (if ne then .hi else .hs) pg zn zm pd) else none
    | _ => if sizeBits != 3#2 then some (.intCmpWide es (if ne then .ls else .lo) pg zn zm pd) else none
  else
    let imm7 := w.extractLsb' 14 7
    let lt := w.getLsbD 13
    let op : SveIntCmpOp :=
      match lt, ne with
      | false, false => .hs
      | false, true  => .hi
      | true,  false => .lo
      | true,  true  => .ls
    some (.intCmpImm es op pg zn imm7 pd)

/-- Decode top byte `0x25` (`0010_0101`): signed immediate compares, predicate logic/SEL/control,
    FFR ops, WHILE*, CTERM*, CNTP/INCP/DECP, integer immediate ALU, DUP/FDUP (imm). -/
def decode25 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let b21 := w.getLsbD 21
  let b20 := w.getLsbD 20
  if !b21 then
    let op15_13 := (w.extractLsb' 13 3).toNat
    if op15_13 == 0 || op15_13 == 1 || op15_13 == 4 then
      -- Signed immediate compares (`imm5[20:16]` sign-extended to 7 bits)
      let imm7 := (w.extractLsb' 16 5).signExtend 7
      let pg := w.extractLsb' 10 3
      let zn := w.extractLsb' 5 5
      let ne := w.getLsbD 4
      let pd := w.extractLsb' 0 4
      let op : SveIntCmpOp :=
        match op15_13, ne with
        | 0, false => .ge
        | 0, true  => .gt
        | 1, false => .lt
        | 1, true  => .le
        | _, false => .eq
        | _, true  => .ne
      some (.intCmpImm es op pg zn imm7 pd)
    else if !b20 && (w.extractLsb' 14 2 == 1#2) then
      -- Predicate binary logic (zeroing) and predicate SEL
      let opBit := w.getLsbD 23
      let setFlags := w.getLsbD 22
      let pm := w.extractLsb' 16 4
      let pg := w.extractLsb' 10 4
      let o2 := w.getLsbD 9
      let pn := w.extractLsb' 5 4
      let o3 := w.getLsbD 4
      let pd := w.extractLsb' 0 4
      match opBit, o2, o3 with
      | false, false, false => some (.predLogic .and  setFlags true pg pn pm pd)
      | false, false, true  => some (.predLogic .bic  setFlags true pg pn pm pd)
      | false, true,  false => some (.predLogic .eor  setFlags true pg pn pm pd)
      | false, true,  true  => if !setFlags then some (.predSel pg pn pm pd) else none
      | true,  false, false => some (.predLogic .orr  setFlags true pg pn pm pd)
      | true,  false, true  => some (.predLogic .orn  setFlags true pg pn pm pd)
      | true,  true,  false => some (.predLogic .nor  setFlags true pg pn pm pd)
      | true,  true,  true  => some (.predLogic .nand setFlags true pg pn pm pd)
    else if !b20 && (w.extractLsb' 14 2 == 3#2) then
      -- BRKPA / BRKPB / BRKPAS / BRKPBS (`0x2500c000`..`0x254fc01f`)
      if (w &&& 0xffb0c200#32) == 0x2500c000#32 then
        some (.predBrkp (w.getLsbD 4) (w.getLsbD 22)
                (w.extractLsb' 10 4) (w.extractLsb' 5 4) (w.extractLsb' 16 4) (w.extractLsb' 0 4))
      else none
    else if b20 && (w.extractLsb' 14 2 == 1#2) then
      -- BRKA / BRKB / BRKAS / BRKBS and BRKN / BRKNS
      if (w &&& 0xff3fc200#32) == 0x25104000#32 then
        let before := w.getLsbD 23
        let setFlags := w.getLsbD 22
        let merging := w.getLsbD 4
        if setFlags && merging then none
        else some (.predBrk before setFlags merging (w.extractLsb' 10 4) (w.extractLsb' 5 4) (w.extractLsb' 0 4))
      else if (w &&& 0xffbfc210#32) == 0x25184000#32 then
        some (.predBrkn (w.getLsbD 22) (w.extractLsb' 10 4) (w.extractLsb' 5 4) (w.extractLsb' 0 4))
      else none
    else if b20 && (w.extractLsb' 14 2 == 3#2) then
      -- PTEST, PFIRST, PNEXT, PTRUE/S, PFALSE, RDFFR/S
      let pn4 := w.extractLsb' 5 4
      let pd4 := w.extractLsb' 0 4
      if (w &&& 0xffffc21f#32) == 0x2550c000#32 then
        some (.ptest (w.extractLsb' 10 4) pn4)
      else if (w &&& 0xfffffe10#32) == 0x2558c000#32 then
        some (.pfirst pn4 pd4)
      else if (w &&& 0xff3ffe10#32) == 0x2519c400#32 then
        some (.pnext es pn4 pd4)
      else if (w &&& 0xff3efc10#32) == 0x2518e000#32 then
        some (.ptrue es (w.getLsbD 16) (w.extractLsb' 5 5) pd4)
      else if (w &&& 0xfffffff0#32) == 0x2518e400#32 then
        some (.pfalse pd4)
      else if (w &&& 0xffbffe10#32) == 0x2518f000#32 then
        some (.rdffr (some pn4) (w.getLsbD 22) pd4)
      else if (w &&& 0xfffffff0#32) == 0x2519f000#32 then
        some (.rdffr none false pd4)
      else none
    else none
  else
    let op15_14 := (w.extractLsb' 14 2).toNat
    match op15_14 with
    | 0 =>
      -- WHILE* (`bit 13 == 0`) and CTERM* (`bits[15:10] == 0010_00`)
      let rm := w.extractLsb' 16 5
      let rn := w.extractLsb' 5 5
      if !(w.getLsbD 13) then
        let is64 := w.getLsbD 12
        let u := w.getLsbD 11
        let lt := w.getLsbD 10
        let eq := w.getLsbD 4
        let pd := w.extractLsb' 0 4
        let op : SveWhileOp :=
          match u, lt, eq with
          | false, false, false => .ge
          | false, false, true  => .gt
          | false, true,  false => .lt
          | false, true,  true  => .le
          | true,  false, false => .hs
          | true,  false, true  => .hi
          | true,  true,  false => .lo
          | true,  true,  true  => .ls
        some (.whileCmp es op is64 rn rm pd)
      else if w.extractLsb' 10 4 == 8#4 && w.getLsbD 23 && w.extractLsb' 0 4 == 0#4 then
        some (.cterm (w.getLsbD 22) (w.getLsbD 4) rn rm)
      else none
    | 2 =>
      -- CNTP, SETFFR, WRFFR, INCP/DECP/SQINCP/SQDECP/UQINCP/UQDECP
      if b20 then none
      else if w == 0x252c9000#32 then
        some .setffr
      else if (w &&& 0xfffffe1f#32) == 0x25289000#32 then
        some (.wrffr (w.extractLsb' 5 4))
      else if (w &&& 0xff3fc200#32) == 0x25208000#32 then
        some (.cntp es (w.extractLsb' 10 4) (w.extractLsb' 5 4) (w.extractLsb' 0 5))
      else if w.extractLsb' 12 4 == 8#4 && !(w.getLsbD 9) then
        let op19_16 := (w.extractLsb' 16 4).toNat
        let isScalar := w.getLsbD 11
        let sf := w.getLsbD 10
        let pm := w.extractLsb' 5 4
        let rdn := w.extractLsb' 0 5
        if isScalar then
          match op19_16 with
          | 8  => some (.incDecPScalar es .sq false (!sf) pm rdn)
          | 9  => some (.incDecPScalar es .uq false (!sf) pm rdn)
          | 10 => some (.incDecPScalar es .sq true  (!sf) pm rdn)
          | 11 => some (.incDecPScalar es .uq true  (!sf) pm rdn)
          | 12 => if !sf then some (.incDecPScalar es .wrap false false pm rdn) else none
          | 13 => if !sf then some (.incDecPScalar es .wrap true  false pm rdn) else none
          | _  => none
        else if sf || sizeBits == 0#2 then none
        else
          match op19_16 with
          | 8  => some (.incDecPVec es .sq false pm rdn)
          | 9  => some (.incDecPVec es .uq false pm rdn)
          | 10 => some (.incDecPVec es .sq true  pm rdn)
          | 11 => some (.incDecPVec es .uq true  pm rdn)
          | 12 => some (.incDecPVec es .wrap false pm rdn)
          | 13 => some (.incDecPVec es .wrap true  pm rdn)
          | _  => none
      else none
    | 3 =>
      -- Unpredicated integer immediate ALU, DUP (imm), FDUP (imm)
      let sh := w.getLsbD 13
      let imm8 := w.extractLsb' 5 8
      let zdn := w.extractLsb' 0 5
      let op20_16 := (w.extractLsb' 16 5).toNat
      match op20_16 with
      | 0x00 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .add zdn imm8 sh)
      | 0x01 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .sub zdn imm8 sh)
      | 0x03 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .subr zdn imm8 sh)
      | 0x04 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .sqadd zdn imm8 sh)
      | 0x05 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .uqadd zdn imm8 sh)
      | 0x06 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .sqsub zdn imm8 sh)
      | 0x07 => if sizeBits == 0#2 && sh then none else some (.intBinImm es .uqsub zdn imm8 sh)
      | 0x08 => if !sh then some (.intBinImm es .smax zdn imm8 false) else none
      | 0x09 => if !sh then some (.intBinImm es .umax zdn imm8 false) else none
      | 0x0a => if !sh then some (.intBinImm es .smin zdn imm8 false) else none
      | 0x0b => if !sh then some (.intBinImm es .umin zdn imm8 false) else none
      | 0x10 => if !sh then some (.intBinImm es .mul  zdn imm8 false) else none
      | 0x18 => if sizeBits == 0#2 && sh then none else some (.dupImm es zdn imm8 sh)
      | 0x19 => if !sh && sizeBits != 0#2 then some (.fpDupImm es zdn imm8) else none
      | _    => none
    | _ => none

/-- Decode top byte `0x44` (`0100_0100`): integer dot products (vector & indexed), SVE2
    widening MLA, SVE2 predicated shifts/halving/saturating/pairwise/ADALP/SQABS/SQNEG,
    and SVE2 indexed multiply/MLA/widening multiply-accumulate. -/
def decode44 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let b21 := w.getLsbD 21
  let zn := w.extractLsb' 5 5
  let zd := w.extractLsb' 0 5
  if !b21 then
    if !(w.getLsbD 15) then
      let zm := w.extractLsb' 16 5
      match (w.extractLsb' 10 6).toNat with
      | 0x00 => if sizeBits.getLsbD 1 then some (.intDotVec (sizeBits.getLsbD 0) false zn zm zd) else none
      | 0x01 => if sizeBits.getLsbD 1 then some (.intDotVec (sizeBits.getLsbD 0) true  zn zm zd) else none
      | 0x02 => if sizeBits != 0#2 then some (.sve2WideMla es .sqdmlalbt zn zm zd) else none
      | 0x03 => if sizeBits != 0#2 then some (.sve2WideMla es .sqdmlslbt zn zm zd) else none
      | 0x10 => if sizeBits != 0#2 then some (.sve2WideMla es .smlalb zn zm zd) else none
      | 0x11 => if sizeBits != 0#2 then some (.sve2WideMla es .smlalt zn zm zd) else none
      | 0x12 => if sizeBits != 0#2 then some (.sve2WideMla es .umlalb zn zm zd) else none
      | 0x13 => if sizeBits != 0#2 then some (.sve2WideMla es .umlalt zn zm zd) else none
      | 0x14 => if sizeBits != 0#2 then some (.sve2WideMla es .smlslb zn zm zd) else none
      | 0x15 => if sizeBits != 0#2 then some (.sve2WideMla es .smlslt zn zm zd) else none
      | 0x16 => if sizeBits != 0#2 then some (.sve2WideMla es .umlslb zn zm zd) else none
      | 0x17 => if sizeBits != 0#2 then some (.sve2WideMla es .umlslt zn zm zd) else none
      | 0x18 => if sizeBits != 0#2 then some (.sve2WideMla es .sqdmlalb zn zm zd) else none
      | 0x19 => if sizeBits != 0#2 then some (.sve2WideMla es .sqdmlalt zn zm zd) else none
      | 0x1a => if sizeBits != 0#2 then some (.sve2WideMla es .sqdmlslb zn zm zd) else none
      | 0x1b => if sizeBits != 0#2 then some (.sve2WideMla es .sqdmlslt zn zm zd) else none
      | 0x1c => some (.sve2WideMla es .sqrdmlah zn zm zd)
      | 0x1d => some (.sve2WideMla es .sqrdmlsh zn zm zd)
      | _    => none
    else
      let pg := w.extractLsb' 10 3
      let b20 := w.getLsbD 20
      let op15_13 := (w.extractLsb' 13 3).toNat
      let op19_16 := (w.extractLsb' 16 4).toNat
      match op15_13 with
      | 4 =>
        if !b20 then
          let op? : Option SveShiftVecPredOp :=
            match op19_16 with
            | 2  => some .srshl
            | 3  => some .urshl
            | 6  => some .srshlr
            | 7  => some .urshlr
            | 8  => some .sqshl
            | 9  => some .uqshl
            | 10 => some .sqrshl
            | 11 => some .uqrshl
            | 12 => some .sqshlr
            | 13 => some .uqshlr
            | 14 => some .sqrshlr
            | 15 => some .uqrshlr
            | _  => none
          op?.map fun op => .shiftVecPred es op pg zn zd
        else
          let op : SveIntBinPredOp :=
            match op19_16 with
            | 0  => .shadd
            | 1  => .uhadd
            | 2  => .shsub
            | 3  => .uhsub
            | 4  => .srhadd
            | 5  => .urhadd
            | 6  => .shsubr
            | 7  => .uhsubr
            | 8  => .sqadd
            | 9  => .uqadd
            | 10 => .sqsub
            | 11 => .uqsub
            | 12 => .suqadd
            | 13 => .usqadd
            | 14 => .sqsubr
            | _  => .uqsubr
          some (.intBinPred es op pg zn zd)
      | 5 =>
        if !b20 then
          match op19_16 with
          | 4  => if sizeBits != 0#2 then some (.sve2Adalp es false pg zn zd) else none
          | 5  => if sizeBits != 0#2 then some (.sve2Adalp es true  pg zn zd) else none
          | 8  => some (.intUnaryPred es .sqabs false pg zn zd)
          | 9  => some (.intUnaryPred es .sqneg false pg zn zd)
          | 10 => some (.intUnaryPred es .sqabs true  pg zn zd)
          | 11 => some (.intUnaryPred es .sqneg true  pg zn zd)
          | _  => none
        else
          match op19_16 with
          | 1 => some (.intBinPred es .addp  pg zn zd)
          | 4 => some (.intBinPred es .smaxp pg zn zd)
          | 5 => some (.intBinPred es .umaxp pg zn zd)
          | 6 => some (.intBinPred es .sminp pg zn zd)
          | 7 => some (.intBinPred es .uminp pg zn zd)
          | _ => none
      | _ => none
  else
    -- bit 21 == 1: indexed dot products and SVE2 indexed multiply/MLA/widening ops
    let op15_10 := (w.extractLsb' 10 6).toNat
    match op15_10 with
    | 0x00 | 0x01 =>
      if !(sizeBits.getLsbD 1) then none
      else
        let is64 := sizeBits.getLsbD 0
        let unsigned := op15_10 == 0x01
        let (zm, idx) :=
          if is64 then ((w.extractLsb' 16 4).zeroExtend 5, (w.extractLsb' 20 1).toNat)
          else ((w.extractLsb' 16 3).zeroExtend 5, (w.extractLsb' 19 2).toNat)
        some (.intDotIdx is64 unsigned zn zm zd idx)
    | 0x02 | 0x03 | 0x04 | 0x05 | 0x3c | 0x3d | 0x3e =>
      let (ies, zm, idx) := decodeIndexedHSD w
      let op : Sve2IndexedOp :=
        match op15_10 with
        | 0x02 => .mla
        | 0x03 => .mls
        | 0x04 => .sqrdmlah
        | 0x05 => .sqrdmlsh
        | 0x3c => .sqdmulh
        | 0x3d => .sqrdmulh
        | _    => .mul
      some (.sve2Indexed ies op zn zm zd idx)
    | _ =>
      -- Widening indexed ops: bit 11 is part of the index (`i3l`/`i2l`), bit 10 is `T` (B/T)
      let op15_12 := (w.extractLsb' 12 4).toNat
      let isTop := w.getLsbD 10
      let op? : Option Sve2IndexedOp :=
        match op15_12, isTop with
        | 0x2, false => some .sqdmlalb
        | 0x2, true  => some .sqdmlalt
        | 0x3, false => some .sqdmlslb
        | 0x3, true  => some .sqdmlslt
        | 0x8, false => some .smlalb
        | 0x8, true  => some .smlalt
        | 0x9, false => some .umlalb
        | 0x9, true  => some .umlalt
        | 0xa, false => some .smlslb
        | 0xa, true  => some .smlslt
        | 0xb, false => some .umlslb
        | 0xb, true  => some .umlslt
        | 0xc, false => some .smullb
        | 0xc, true  => some .smullt
        | 0xd, false => some .umullb
        | 0xd, true  => some .umullt
        | 0xe, false => some .sqdmullb
        | 0xe, true  => some .sqdmullt
        | _,   _     => none
      match op?, decodeIndexedWideSD w with
      | some op, some (ies, zm, idx) => some (.sve2Indexed ies op zn zm zd idx)
      | _, _ => none

/-- Decode top byte `0x45` (`0100_0101`): SVE2 widening binary, interleaved bitwise, shift-left
    long, shift-right accumulate/insert, ABA/ABAL, shift-right narrow, saturating extract narrow,
    and add/sub narrow high-part. -/
def decode45 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let b21 := w.getLsbD 21
  let zm := w.extractLsb' 16 5
  let zn := w.extractLsb' 5 5
  let zd := w.extractLsb' 0 5
  let op15_10 := (w.extractLsb' 10 6).toNat
  if !b21 then
    match op15_10 with
    | 0x00 => if sizeBits != 0#2 then some (.sve2WideBin es .saddlb zn zm zd) else none
    | 0x01 => if sizeBits != 0#2 then some (.sve2WideBin es .saddlt zn zm zd) else none
    | 0x02 => if sizeBits != 0#2 then some (.sve2WideBin es .uaddlb zn zm zd) else none
    | 0x03 => if sizeBits != 0#2 then some (.sve2WideBin es .uaddlt zn zm zd) else none
    | 0x04 => if sizeBits != 0#2 then some (.sve2WideBin es .ssublb zn zm zd) else none
    | 0x05 => if sizeBits != 0#2 then some (.sve2WideBin es .ssublt zn zm zd) else none
    | 0x06 => if sizeBits != 0#2 then some (.sve2WideBin es .usublb zn zm zd) else none
    | 0x07 => if sizeBits != 0#2 then some (.sve2WideBin es .usublt zn zm zd) else none
    | 0x0c => if sizeBits != 0#2 then some (.sve2WideBin es .sabdlb zn zm zd) else none
    | 0x0d => if sizeBits != 0#2 then some (.sve2WideBin es .sabdlt zn zm zd) else none
    | 0x0e => if sizeBits != 0#2 then some (.sve2WideBin es .uabdlb zn zm zd) else none
    | 0x0f => if sizeBits != 0#2 then some (.sve2WideBin es .uabdlt zn zm zd) else none
    | 0x10 => if sizeBits != 0#2 then some (.sve2WideBin es .saddwb zn zm zd) else none
    | 0x11 => if sizeBits != 0#2 then some (.sve2WideBin es .saddwt zn zm zd) else none
    | 0x12 => if sizeBits != 0#2 then some (.sve2WideBin es .uaddwb zn zm zd) else none
    | 0x13 => if sizeBits != 0#2 then some (.sve2WideBin es .uaddwt zn zm zd) else none
    | 0x14 => if sizeBits != 0#2 then some (.sve2WideBin es .ssubwb zn zm zd) else none
    | 0x15 => if sizeBits != 0#2 then some (.sve2WideBin es .ssubwt zn zm zd) else none
    | 0x16 => if sizeBits != 0#2 then some (.sve2WideBin es .usubwb zn zm zd) else none
    | 0x17 => if sizeBits != 0#2 then some (.sve2WideBin es .usubwt zn zm zd) else none
    | 0x18 => if sizeBits != 0#2 then some (.sve2WideBin es .sqdmullb zn zm zd) else none
    | 0x19 => if sizeBits != 0#2 then some (.sve2WideBin es .sqdmullt zn zm zd) else none
    | 0x1a => if sizeBits.getLsbD 0 then some (.sve2WideBin es .pmullb zn zm zd) else none
    | 0x1b => if sizeBits.getLsbD 0 then some (.sve2WideBin es .pmullt zn zm zd) else none
    | 0x1c => if sizeBits != 0#2 then some (.sve2WideBin es .smullb zn zm zd) else none
    | 0x1d => if sizeBits != 0#2 then some (.sve2WideBin es .smullt zn zm zd) else none
    | 0x1e => if sizeBits != 0#2 then some (.sve2WideBin es .umullb zn zm zd) else none
    | 0x1f => if sizeBits != 0#2 then some (.sve2WideBin es .umullt zn zm zd) else none
    | 0x20 => if sizeBits != 0#2 then some (.sve2WideBin es .saddlbt zn zm zd) else none
    | 0x22 => if sizeBits != 0#2 then some (.sve2WideBin es .ssublbt zn zm zd) else none
    | 0x23 => if sizeBits != 0#2 then some (.sve2WideBin es .ssubltb zn zm zd) else none
    | 0x24 => some (.sve2WideBin es .eorbt zn zm zd)
    | 0x25 => some (.sve2WideBin es .eortb zn zm zd)
    | 0x28 | 0x29 | 0x2a | 0x2b =>
      -- SSHLLB/T, USHLLB/T (`bit 23 == 0`, `tsize3 = bit22::bits[20:19] != 0`)
      if w.getLsbD 23 then none
      else
        let tsize3 := BitVec.ofBool (w.getLsbD 22) ++ w.extractLsb' 19 2
        let imm3 := w.extractLsb' 16 3
        match decodeTsize3 tsize3 with
        | none => none
        | some nes =>
          let shift := (tsize3 ++ imm3).toNat - nes.bits
          let op : Sve2ShiftAccOp :=
            match op15_10 with
            | 0x28 => .sshllb
            | 0x29 => .sshllt
            | 0x2a => .ushllb
            | _    => .ushllt
          some (.sraImm nes op zn zd shift)
    | 0x30 => if sizeBits != 0#2 then some (.sve2WideMla es .sabalb zn zm zd) else none
    | 0x31 => if sizeBits != 0#2 then some (.sve2WideMla es .sabalt zn zm zd) else none
    | 0x32 => if sizeBits != 0#2 then some (.sve2WideMla es .uabalb zn zm zd) else none
    | 0x33 => if sizeBits != 0#2 then some (.sve2WideMla es .uabalt zn zm zd) else none
    | 0x38 | 0x39 | 0x3a | 0x3b | 0x3c | 0x3d =>
      -- SSRA/USRA/SRSRA/URSRA/SRI/SLI (`tsize4 = bits[23:22]::bits[20:19] != 0`)
      let tsize := sizeBits ++ w.extractLsb' 19 2
      let imm3 := w.extractLsb' 16 3
      match decodeTsize4 tsize with
      | none => none
      | some ses =>
        let imm := (tsize ++ imm3).toNat
        match op15_10 with
        | 0x38 => some (.sraImm ses .ssra  zn zd (2 * ses.bits - imm))
        | 0x39 => some (.sraImm ses .usra  zn zd (2 * ses.bits - imm))
        | 0x3a => some (.sraImm ses .srsra zn zd (2 * ses.bits - imm))
        | 0x3b => some (.sraImm ses .ursra zn zd (2 * ses.bits - imm))
        | 0x3c => some (.sraImm ses .sri   zn zd (2 * ses.bits - imm))
        | _    => some (.sraImm ses .sli   zn zd (imm - ses.bits))
    | 0x3e => some (.sve2WideMla es .saba zn zm zd)
    | 0x3f => some (.sve2WideMla es .uaba zn zm zd)
    | _    => none
  else
    if op15_10 < 0x10 then
      -- Shift-right narrow (`bit 23 == 0`, `tsize3 != 0`)
      if w.getLsbD 23 then none
      else
        let tsize3 := BitVec.ofBool (w.getLsbD 22) ++ w.extractLsb' 19 2
        let imm3 := w.extractLsb' 16 3
        match decodeTsize3 tsize3 with
        | none => none
        | some nes =>
          let shift := 2 * nes.bits - (tsize3 ++ imm3).toNat
          let op : Sve2ShiftNarrowOp :=
            match op15_10 with
            | 0x00 => .sqshrunb
            | 0x01 => .sqshrunt
            | 0x02 => .sqrshrunb
            | 0x03 => .sqrshrunt
            | 0x04 => .shrnb
            | 0x05 => .shrnt
            | 0x06 => .rshrnb
            | 0x07 => .rshrnt
            | 0x08 => .sqshrnb
            | 0x09 => .sqshrnt
            | 0x0a => .sqrshrnb
            | 0x0b => .sqrshrnt
            | 0x0c => .uqshrnb
            | 0x0d => .uqshrnt
            | 0x0e => .uqrshrnb
            | _    => .uqrshrnt
          some (.sve2ShiftNarrow nes op zn zd shift)
    else
      match op15_10 with
      | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 | 0x15 =>
        -- Saturating extract narrow (`bit 23 == 0`, `bits[18:16] == 000`, `tsize3` one-hot)
        if w.getLsbD 23 || w.extractLsb' 16 3 != 0#3 then none
        else
          let tsize3 := BitVec.ofBool (w.getLsbD 22) ++ w.extractLsb' 19 2
          let wes? : Option SveElemSize :=
            match tsize3.toNat with
            | 1 => some .H16
            | 2 => some .S32
            | 4 => some .D64
            | _ => none
          match wes? with
          | none => none
          | some wes =>
            let op : Sve2ExtractNarrowOp :=
              match op15_10 with
              | 0x10 => .sqxtnb
              | 0x11 => .sqxtnt
              | 0x12 => .uqxtnb
              | 0x13 => .uqxtnt
              | 0x14 => .sqxtunb
              | _    => .sqxtunt
            some (.sve2ExtractNarrow wes op zn zd)
      | 0x18 => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .addhnb  zn zm zd) else none
      | 0x19 => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .addhnt  zn zm zd) else none
      | 0x1a => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .raddhnb zn zm zd) else none
      | 0x1b => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .raddhnt zn zm zd) else none
      | 0x1c => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .subhnb  zn zm zd) else none
      | 0x1d => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .subhnt  zn zm zd) else none
      | 0x1e => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .rsubhnb zn zm zd) else none
      | 0x1f => if sizeBits != 0#2 then some (.sve2AddSubNarrow es .rsubhnt zn zm zd) else none
      | _    => none

/-- Decode top byte `0x64` (`0110_0100`): SVE indexed floating-point `FMUL`/`FMLA`/`FMLS`. -/
def decode64 (w : BitVec 32) : Option SveInstr :=
  if !(w.getLsbD 21) then none
  else
    let zn := w.extractLsb' 5 5
    let zd := w.extractLsb' 0 5
    let (es, zm, idx) := decodeIndexedHSD w
    match (w.extractLsb' 10 6).toNat with
    | 0x00 => some (.fpMlaIdx es .fmla zn zm zd idx)
    | 0x01 => some (.fpMlaIdx es .fmls zn zm zd idx)
    | 0x08 => some (.fpMlaIdx es .fmul zn zm zd idx)
    | _    => none

/-- Decode top byte `0x65` (`0110_0101`): SVE floating-point arithmetic, FMA, conversions,
    comparisons, and reductions. -/
def decode65 (w : BitVec 32) : Option SveInstr :=
  let sizeBits := w.extractLsb' 22 2
  let es := SveElemSize.ofBits sizeBits
  let b21 := w.getLsbD 21
  let b20 := w.getLsbD 20
  let pg := w.extractLsb' 10 3
  let zn := w.extractLsb' 5 5
  let zd := w.extractLsb' 0 5
  if b21 then
    -- Predicated FP FMA (`FMLA`..`FNMLS` and `FMAD`..`FNMSB`)
    if sizeBits == 0#2 then none
    else
      let r20 := w.extractLsb' 16 5
      match (w.extractLsb' 13 3).toNat with
      | 0 => some (.fpMlaPred es .fmla  pg zn  r20 zd)
      | 1 => some (.fpMlaPred es .fmls  pg zn  r20 zd)
      | 2 => some (.fpMlaPred es .fnmla pg zn  r20 zd)
      | 3 => some (.fpMlaPred es .fnmls pg zn  r20 zd)
      | 4 => some (.fpMlaPred es .fmad  pg r20 zn  zd)
      | 5 => some (.fpMlaPred es .fmsb  pg r20 zn  zd)
      | 6 => some (.fpMlaPred es .fnmad pg r20 zn  zd)
      | _ => some (.fpMlaPred es .fnmsb pg r20 zn  zd)
  else
    let op15_13 := (w.extractLsb' 13 3).toNat
    let op19_16 := (w.extractLsb' 16 4).toNat
    match op15_13 with
    | 0 =>
      -- Unpredicated FP binary (`FADD`/`FSUB`/`FMUL`)
      if sizeBits == 0#2 then none
      else
        let zm := w.extractLsb' 16 5
        match (w.extractLsb' 10 3).toNat with
        | 0 => some (.fpBinUnpred es .fadd zn zm zd)
        | 1 => some (.fpBinUnpred es .fsub zn zm zd)
        | 2 => some (.fpBinUnpred es .fmul zn zm zd)
        | _ => none
    | 1 =>
      if sizeBits == 0#2 then none
      else if !b20 then
        -- FP reductions (`FADDV`/`FMAXNMV`/`FMINNMV`/`FMAXV`/`FMINV`)
        match op19_16 with
        | 0 => some (.fpReduce es .faddv   pg zn zd)
        | 4 => some (.fpReduce es .fmaxnmv pg zn zd)
        | 5 => some (.fpReduce es .fminnmv pg zn zd)
        | 6 => some (.fpReduce es .fmaxv   pg zn zd)
        | 7 => some (.fpReduce es .fminv   pg zn zd)
        | _ => none
      else
        -- FP compare with zero (`FCMGE`/`FCMGT`/`FCMLT`/`FCMLE`/`FCMEQ`/`FCMNE #0.0`)
        let ne := w.getLsbD 4
        let pd := w.extractLsb' 0 4
        match op19_16, ne with
        | 0, false => some (.fpCmpZero es .ge pg zn pd)
        | 0, true  => some (.fpCmpZero es .gt pg zn pd)
        | 1, false => some (.fpCmpZero es .lt pg zn pd)
        | 1, true  => some (.fpCmpZero es .le pg zn pd)
        | 2, false => some (.fpCmpZero es .eq pg zn pd)
        | 3, false => some (.fpCmpZero es .ne pg zn pd)
        | _, _     => none
    | 2 | 3 | 6 =>
      -- FP vector compares (`FCMGE`/`FCMGT`/`FCMEQ`/`FCMNE`/`FCMUO`)
      if sizeBits == 0#2 then none
      else
        let zm := w.extractLsb' 16 5
        let o3 := w.getLsbD 4
        let pd := w.extractLsb' 0 4
        match op15_13, o3 with
        | 2, false => some (.fpCmpVec es .ge pg zn zm pd)
        | 2, true  => some (.fpCmpVec es .gt pg zn zm pd)
        | 3, false => some (.fpCmpVec es .eq pg zn zm pd)
        | 3, true  => some (.fpCmpVec es .ne pg zn zm pd)
        | 6, false => some (.fpCmpVec es .uo pg zn zm pd)
        | _, _     => none
    | 4 =>
      if sizeBits == 0#2 then none
      else if !b20 then
        -- Predicated FP binary
        let op? : Option SveFpBinPredOp :=
          match op19_16 with
          | 0  => some .fadd
          | 1  => some .fsub
          | 2  => some .fmul
          | 3  => some .fsubr
          | 4  => some .fmaxnm
          | 5  => some .fminnm
          | 6  => some .fmax
          | 7  => some .fmin
          | 8  => some .fabd
          | 12 => some .fdivr
          | 13 => some .fdiv
          | _  => none
        op?.map fun op => .fpBinPred es op pg zn zd
      else
        -- Predicated FP immediate binary (`bit 19 == 1`, `bits[9:6] == 0000`)
        if !(w.getLsbD 19) || w.extractLsb' 6 4 != 0#4 then none
        else
          let i1 := w.getLsbD 5
          let op : SveFpBinImmOp :=
            match (w.extractLsb' 16 3).toNat with
            | 0 => .fadd
            | 1 => .fsub
            | 2 => .fmul
            | 3 => .fsubr
            | 4 => .fmaxnm
            | 5 => .fminnm
            | 6 => .fmax
            | _ => .fmin
          some (.fpBinImmPred es op pg zd i1)
    | 5 =>
      -- Merging FP unary: FSQRT, FCVT, SCVTF/UCVTF, FCVTZS/FCVTZU
      if !b20 then
        if op19_16 == 13 then
          if sizeBits != 0#2 then some (.fpUnaryPred es .fsqrt pg zn zd) else none
        else if w.extractLsb' 18 2 == 2#2 then
          let opc2 := (w.extractLsb' 16 2).toNat
          match sizeBits.toNat, opc2 with
          | 2, 0 => some (.fpUnaryPred .S32 (.fcvt .S32 .H16) pg zn zd)
          | 2, 1 => some (.fpUnaryPred .S32 (.fcvt .H16 .S32) pg zn zd)
          | 3, 0 => some (.fpUnaryPred .D64 (.fcvt .D64 .H16) pg zn zd)
          | 3, 1 => some (.fpUnaryPred .D64 (.fcvt .H16 .D64) pg zn zd)
          | 3, 2 => some (.fpUnaryPred .D64 (.fcvt .D64 .S32) pg zn zd)
          | 3, 3 => some (.fpUnaryPred .D64 (.fcvt .S32 .D64) pg zn zd)
          | _, _ => none
        else none
      else
        let u := w.getLsbD 16
        let opc2 := (w.extractLsb' 17 2).toNat
        if !(w.getLsbD 19) then
          -- SCVTF / UCVTF
          match sizeBits.toNat, opc2 with
          | 1, 1 => some (.fpUnaryPred .H16 (.intToFp u .H16 .H16) pg zn zd)
          | 1, 2 => some (.fpUnaryPred .S32 (.intToFp u .S32 .H16) pg zn zd)
          | 1, 3 => some (.fpUnaryPred .D64 (.intToFp u .D64 .H16) pg zn zd)
          | 2, 2 => some (.fpUnaryPred .S32 (.intToFp u .S32 .S32) pg zn zd)
          | 3, 0 => some (.fpUnaryPred .D64 (.intToFp u .S32 .D64) pg zn zd)
          | 3, 2 => some (.fpUnaryPred .D64 (.intToFp u .D64 .S32) pg zn zd)
          | 3, 3 => some (.fpUnaryPred .D64 (.intToFp u .D64 .D64) pg zn zd)
          | _, _ => none
        else
          -- FCVTZS / FCVTZU
          match sizeBits.toNat, opc2 with
          | 1, 1 => some (.fpUnaryPred .H16 (.fpToInt u .H16 .H16) pg zn zd)
          | 1, 2 => some (.fpUnaryPred .S32 (.fpToInt u .H16 .S32) pg zn zd)
          | 1, 3 => some (.fpUnaryPred .D64 (.fpToInt u .H16 .D64) pg zn zd)
          | 2, 2 => some (.fpUnaryPred .S32 (.fpToInt u .S32 .S32) pg zn zd)
          | 3, 0 => some (.fpUnaryPred .D64 (.fpToInt u .D64 .S32) pg zn zd)
          | 3, 2 => some (.fpUnaryPred .D64 (.fpToInt u .S32 .D64) pg zn zd)
          | 3, 3 => some (.fpUnaryPred .D64 (.fpToInt u .D64 .D64) pg zn zd)
          | _, _ => none
    | _ => none

/-- Decode top bytes `0x84` and `0x85` (`1000_010.`): Z/P fills (`LDR`), load-and-broadcast
    (`LD1R*`), 32-bit gather loads (`LD1*`/`LDFF1*`), and 32-bit/scalar prefetch hints (`PRF*`). -/
def decode84_85 (w : BitVec 32) : Option SveInstr :=
  if (w &&& 0xffc0e010#32) == 0x85800000#32 then
    let imm9 := w.extractLsb' 16 6 ++ w.extractLsb' 10 3
    some (.ldrP (w.extractLsb' 0 4) (w.extractLsb' 5 5) imm9)
  else if (w &&& 0xffc0e000#32) == 0x85804000#32 then
    let imm9 := w.extractLsb' 16 6 ++ w.extractLsb' 10 3
    some (.ldrZ (w.extractLsb' 0 5) (w.extractLsb' 5 5) imm9)
  else if (w &&& 0xfe408000#32) == 0x84408000#32 then
    let dtype := w.extractLsb' 23 2 ++ w.extractLsb' 13 2
    let (es, msz, signed) := decodeLoadDtype dtype
    some (.ld1r es msz signed (w.extractLsb' 10 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)
            (w.extractLsb' 16 6))
  else if (w &&& 0xffc08010#32) == 0x85c00000#32
       || (w &&& 0xffa08010#32) == 0x84200000#32
       || (w &&& 0xfe60e010#32) == 0x8400e000#32
       || ((w &&& 0xfe60e010#32) == 0x8400c000#32 && w.extractLsb' 16 5 != 31#5) then
    some (.prf w)
  else
    let mszBits := w.extractLsb' 23 2
    let msz := SveElemSize.ofBits mszBits
    if msz == .D64 then none
    else
      let u := w.getLsbD 14
      let ff := w.getLsbD 13
      let signed := !u
      if msz == .S32 && signed then none
      else
        let pg := w.extractLsb' 10 3
        let rnz := w.extractLsb' 5 5
        let zt := w.extractLsb' 0 5
        if !(w.getLsbD 15) then
          -- 32-bit gather load (scalar + 32-bit vector offset)
          let xs := w.getLsbD 22
          let scaled := w.getLsbD 21
          if msz == .B8 && scaled then none
          else some (.ld1GatherScalarVec false msz signed ff scaled xs false pg rnz (w.extractLsb' 16 5) zt)
        else if !(w.getLsbD 22) && w.getLsbD 21 then
          -- 32-bit gather load (vector + imm5)
          some (.ld1GatherVecImm false msz signed ff pg rnz zt (w.extractLsb' 16 5))
        else none

/-- Decode top bytes `0xa4` and `0xa5` (`1010_010.`): contiguous loads (`LD1`, `LDFF1`, `LDNF1`,
    `LDNT1`), quadword load-and-replicate (`LD1RQ`), and interleaved structure loads (`LD2`..`LD4`). -/
def decodeA4_A5 (w : BitVec 32) : Option SveInstr :=
  let msz := SveElemSize.ofBits (w.extractLsb' 23 2)
  let opc22_21 := (w.extractLsb' 21 2).toNat
  let dtype := w.extractLsb' 21 4
  let rm := w.extractLsb' 16 5
  let imm4 := w.extractLsb' 16 4
  let pg := w.extractLsb' 10 3
  let rn := w.extractLsb' 5 5
  let zt := w.extractLsb' 0 5
  match (w.extractLsb' 13 3).toNat with
  | 0 =>
    if opc22_21 == 0 && rm != 31#5 then some (.ld1rqReg msz pg rn rm zt) else none
  | 1 =>
    if opc22_21 == 0 && !(w.getLsbD 20) then some (.ld1rqImm msz pg rn zt imm4) else none
  | 2 =>
    if rm == 31#5 then none
    else
      let (es, memSz, signed) := decodeLoadDtype dtype
      some (.ld1Reg .normal es memSz signed pg rn rm zt)
  | 3 =>
    -- LDFF1 scalar+scalar allows Rm == 31 (XZR = zero offset)
    let (es, memSz, signed) := decodeLoadDtype dtype
    some (.ld1Reg .firstFault es memSz signed pg rn rm zt)
  | 5 =>
    let (es, memSz, signed) := decodeLoadDtype dtype
    let kind := if w.getLsbD 20 then SveLoadKind.nonFault else SveLoadKind.normal
    some (.ld1Imm kind es memSz signed pg rn zt imm4)
  | 6 =>
    if rm == 31#5 then none
    else
      match opc22_21 with
      | 0 => some (.ld1Reg .nonTemporal msz msz false pg rn rm zt)
      | 1 => some (.ldNReg 2 msz pg rn rm zt)
      | 2 => some (.ldNReg 3 msz pg rn rm zt)
      | _ => some (.ldNReg 4 msz pg rn rm zt)
  | 7 =>
    if w.getLsbD 20 then none
    else
      match opc22_21 with
      | 0 => some (.ld1Imm .nonTemporal msz msz false pg rn zt imm4)
      | 1 => some (.ldNImm 2 msz pg rn zt imm4)
      | 2 => some (.ldNImm 3 msz pg rn zt imm4)
      | _ => some (.ldNImm 4 msz pg rn zt imm4)
  | _ => none

/-- Decode top bytes `0xc4` and `0xc5` (`1100_010.`): 64-bit gather loads (`LD1*`/`LDFF1*`)
    and 64-bit gather prefetch hints (`PRF*`). -/
def decodeC4_C5 (w : BitVec 32) : Option SveInstr :=
  if (w &&& 0xffa08010#32) == 0xc4200000#32
     || (w &&& 0xffe08010#32) == 0xc4608000#32
     || (w &&& 0xfe60e010#32) == 0xc400e000#32 then
    some (.prf w)
  else
    let msz := SveElemSize.ofBits (w.extractLsb' 23 2)
    let u := w.getLsbD 14
    let ff := w.getLsbD 13
    let signed := !u
    if msz == .D64 && signed then none
    else
      let pg := w.extractLsb' 10 3
      let rnz := w.extractLsb' 5 5
      let zt := w.extractLsb' 0 5
      if !(w.getLsbD 15) then
        -- 64-bit gather load (scalar + unpacked 32-bit vector offset)
        let xs := w.getLsbD 22
        let scaled := w.getLsbD 21
        if msz == .B8 && scaled then none
        else some (.ld1GatherScalarVec true msz signed ff scaled xs false pg rnz (w.extractLsb' 16 5) zt)
      else if w.getLsbD 22 then
        -- 64-bit gather load (scalar + 64-bit vector offset)
        let scaled := w.getLsbD 21
        if msz == .B8 && scaled then none
        else some (.ld1GatherScalarVec true msz signed ff scaled false true pg rnz (w.extractLsb' 16 5) zt)
      else if w.getLsbD 21 then
        -- 64-bit gather load (vector + imm5)
        some (.ld1GatherVecImm true msz signed ff pg rnz zt (w.extractLsb' 16 5))
      else none

/-- Decode top bytes `0xe4` and `0xe5` (`1110_010.`): Z/P spills (`STR`), contiguous stores
    (`ST1`, `STNT1`), interleaved structure stores (`ST2`..`ST4`), and scatter stores (`ST1*`). -/
def decodeE4_E5 (w : BitVec 32) : Option SveInstr :=
  let mszBits := w.extractLsb' 23 2
  let msz := SveElemSize.ofBits mszBits
  let szBits := w.extractLsb' 21 2
  let rm := w.extractLsb' 16 5
  let imm4 := w.extractLsb' 16 4
  let pg := w.extractLsb' 10 3
  let rn := w.extractLsb' 5 5
  let zt := w.extractLsb' 0 5
  match (w.extractLsb' 13 3).toNat with
  | 0 =>
    if (w &&& 0xffc0e010#32) == 0xe5800000#32 then
      let imm9 := w.extractLsb' 16 6 ++ w.extractLsb' 10 3
      some (.strP (w.extractLsb' 0 4) rn imm9)
    else none
  | 2 =>
    if (w &&& 0xffc0e000#32) == 0xe5804000#32 then
      let imm9 := w.extractLsb' 16 6 ++ w.extractLsb' 10 3
      some (.strZ zt rn imm9)
    else if rm == 31#5 then none
    else
      match decodeSt1Es mszBits szBits with
      | some es => some (.st1Reg false es msz pg rn rm zt)
      | none    => none
  | 3 =>
    if rm == 31#5 then none
    else
      match szBits.toNat with
      | 0 => some (.st1Reg true msz msz pg rn rm zt)
      | 1 => some (.stNReg 2 msz pg rn rm zt)
      | 2 => some (.stNReg 3 msz pg rn rm zt)
      | _ => some (.stNReg 4 msz pg rn rm zt)
  | 4 | 6 =>
    -- Scatter store (scalar + 32-bit vector offset)
    let is64 := !(w.getLsbD 22)
    let scaled := w.getLsbD 21
    let xs := w.getLsbD 14
    if (!is64 && msz == .D64) || (msz == .B8 && scaled) then none
    else some (.st1ScatterScalarVec is64 msz scaled xs false pg rn rm zt)
  | 5 =>
    if !(w.getLsbD 22) then
      -- 64-bit scatter store (scalar + 64-bit vector offset)
      let scaled := w.getLsbD 21
      if msz == .B8 && scaled then none
      else some (.st1ScatterScalarVec true msz scaled false true pg rn rm zt)
    else
      -- 32-bit or 64-bit scatter store (vector + imm5)
      let is64 := !(w.getLsbD 21)
      if !is64 && msz == .D64 then none
      else some (.st1ScatterVecImm is64 msz pg rn zt rm)
  | 7 =>
    if !(w.getLsbD 20) then
      match decodeSt1Es mszBits szBits with
      | some es => some (.st1Imm false es msz pg rn zt imm4)
      | none    => none
    else
      match szBits.toNat with
      | 0 => some (.st1Imm true msz msz pg rn zt imm4)
      | 1 => some (.stNImm 2 msz pg rn zt imm4)
      | 2 => some (.stNImm 3 msz pg rn zt imm4)
      | _ => some (.stNImm 4 msz pg rn zt imm4)
  | _ => none

/-! ## Top-Level SVE / SVE2 Decoder (`Arm64.Sve.decode`) -/

/-- Decode a 32-bit A64 instruction word in the SVE/SVE2 space (`bits[28:25] == 0b0010`),
    returning `none` for all non-SVE words, reserved/unallocated encodings, and unmodeled
    extensions. -/
def decode (w : BitVec 32) : Option SveInstr :=
  if (w &&& 0x1e000000#32) != 0x04000000#32 then none
  else
    match (w.extractLsb' 24 8).toNat with
    | 0x04 => decode04 w
    | 0x05 => decode05 w
    | 0x24 => decode24 w
    | 0x25 => decode25 w
    | 0x44 => decode44 w
    | 0x45 => decode45 w
    | 0x64 => decode64 w
    | 0x65 => decode65 w
    | 0x84 | 0x85 => decode84_85 w
    | 0xa4 | 0xa5 => decodeA4_A5 w
    | 0xc4 | 0xc5 => decodeC4_C5 w
    | 0xe4 | 0xe5 => decodeE4_E5 w
    | _ => none

end Sve
end Arm64
