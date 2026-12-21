/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.BitVecOps

/-!
# Trusted Pure 128-Bit SIMD Lane Helpers (`AsmCore.Pure.SimdOps`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems).
- **Purpose & Key Exports**: Pure 128-bit vector lane manipulation, polynomial multiplication,
  saturation/rounding shift, and vector ALU evaluators (`getSimdLane`, `setSimdLane`,
  `replicateSimdElem`, `mapSimdLanes`, `zipSimdLanes`, `narrowSimdLanes`, `simdLaneUInt`,
  `simdLaneSInt`, `intToSimdLane`, `aslRShr`, `aslSignedSat`, `aslUnsignedSat`, `aslSat`,
  `polyMul`, `evalPmull`, `simdDeinterleaveReg`, `evalSimdDupScalar`, `evalSimdThreeDiff`,
  `vfpExpandImm32`, `vfpExpandImm64`, `advSimdExpandImm`, `simdClz`, `simdCls`,
  `evalSimdModImmExt`, `evalSimdImmShiftNonZeroExt`, `simdThreeSameFpMnemonic`,
  `evalSimdThreeSameExt`, `simdTwoRegMiscFpMnemonic`, `evalSimdTwoRegMiscExt`).
-/

@[expose] public section

namespace AsmCore

/-- Extract an `esize`-bit lane at `idx` from a 128-bit vector. -/
def getSimdLane (v : BitVec 128) (esize : Nat) (idx : Nat) : BitVec 128 :=
  (v >>> (idx * esize)) &&& ((1#128 <<< esize) - 1#128)

/-- Replicate the low `msz`-sized element of `elem` across all lanes of a 64-bit (`q = false`) or
    128-bit (`q = true`) SIMD vector, zeroing bits `[127:64]` when `q = false`. -/
def replicateSimdElem (q : Bool) (msz : MemWidth) (elem : BitVec 64) : BitVec 128 :=
  let v64 : BitVec 64 :=
    match msz with
    | .B8  => let b := elem.truncate 8;  b ++ b ++ b ++ b ++ b ++ b ++ b ++ b
    | .H16 => let h := elem.truncate 16; h ++ h ++ h ++ h
    | .W32 => let w := elem.truncate 32; w ++ w
    | .X64 => elem
  if q then v64 ++ v64 else v64.zeroExtend 128

/-- Apply a unary lane-wise function across `numLanes` lanes of `esize` bits. -/
def mapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128) (f : BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let lane := (v >>> (i * esize)) &&& mask
      let outLane := (f lane) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Apply a binary lane-wise function across `numLanes` lanes of `esize` bits. -/
def zipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let a := (vn >>> (i * esize)) &&& mask
      let b := (vm >>> (i * esize)) &&& mask
      let outLane := (f a b) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Expand an 8-bit floating-point immediate (`VFPExpandImm`) to IEEE-754 binary32. -/
def vfpExpandImm32 (imm8 : BitVec 8) : BitVec 32 :=
  let sign : BitVec 1 := imm8.extractLsb' 7 1
  let notB6 : BitVec 1 := ~~~(imm8.extractLsb' 6 1)
  let repB6 : BitVec 5 := if imm8.getLsbD 6 then 0b11111#5 else 0b00000#5
  let rest : BitVec 6 := imm8.extractLsb' 0 6
  sign ++ notB6 ++ repB6 ++ rest ++ 0#19

/-- Expand an 8-bit floating-point immediate (`VFPExpandImm`) to IEEE-754 binary64. -/
def vfpExpandImm64 (imm8 : BitVec 8) : BitVec 64 :=
  let sign : BitVec 1 := imm8.extractLsb' 7 1
  let notB6 : BitVec 1 := ~~~(imm8.extractLsb' 6 1)
  let repB6 : BitVec 8 := if imm8.getLsbD 6 then 0xff#8 else 0x00#8
  let rest : BitVec 6 := imm8.extractLsb' 0 6
  sign ++ notB6 ++ repB6 ++ rest ++ 0#48

/-- Carry-less polynomial multiplication over GF(2), returning the `2 * esize`-bit product
    zero-extended to 128 bits (`esize ≤ 64`). -/
def polyMul (esize : Nat) (op1 op2 : BitVec 64) : BitVec 128 :=
  let ext2 : BitVec 128 := op2.zeroExtend 128
  (List.range esize).foldl (fun res i =>
    if op1.getLsbD i then res ^^^ (ext2 <<< i) else res) 0#128

/-- Evaluate `PMULL` (`q = false`) / `PMULL2` (`q = true`) on 128-bit source vectors `vn`, `vm`
    (`is64 = false` for `8H <- 8B/16B` with `esize = 8`; `is64 = true` for `1Q <- 1D/2D` with
    `esize = 64`). -/
def evalPmull (q is64 : Bool) (vn vm : BitVec 128) : BitVec 128 :=
  let op1 : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
  let op2 : BitVec 64 := if q then vm.extractLsb' 64 64 else vm.truncate 64
  if is64 then
    polyMul 64 op1 op2
  else
    (List.range 8).foldl (fun acc e =>
      let e1 : BitVec 64 := (op1 >>> (e * 8)) &&& 0xff#64
      let e2 : BitVec 64 := (op2 >>> (e * 8)) &&& 0xff#64
      acc ||| (polyMul 8 e1 e2 <<< (e * 16))) 0#128

/-- Unsigned integer value (`UInt(x<esize-1:0>)`) of an `esize`-bit SIMD lane (`esize ≤ 64`). -/
def simdLaneUInt (esize : Nat) (x : BitVec 128) : Int :=
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Int.ofNat (x &&& mask).toNat

/-- Two's-complement signed integer value (`SInt(x<esize-1:0>)`) of an `esize`-bit SIMD lane (`esize ≤ 64`). -/
def simdLaneSInt (esize : Nat) (x : BitVec 128) : Int :=
  let u := simdLaneUInt esize x
  if x.getLsbD (esize - 1) then u - Int.ofNat (1 <<< esize) else u

/-- Truncate mathematical integer `v` to its low `esize` two's-complement bits (`v<esize-1:0>`). -/
def intToSimdLane (esize : Nat) (v : Int) : BitVec 128 :=
  (BitVec.ofInt 128 v) &&& ((1#128 <<< esize) - 1#128)

/-- Insert the low `esize` bits of `elem` into lane `idx` of 128-bit vector `v`,
    preserving all other bits of `v`. -/
def setSimdLane (v : BitVec 128) (esize : Nat) (idx : Nat) (elem : BitVec 128) : BitVec 128 :=
  let mask : BitVec 128 := ((1#128 <<< esize) - 1#128) <<< (idx * esize)
  (v &&& ~~~mask) ||| ((elem <<< (idx * esize)) &&& mask)

/-- Extract the `sIdx`-th destination register (zero-extended to 128 bits when `q = false`)
    from the `selem` contiguous `datasize`-bit memory chunks `c0..c3` (`selem ∈ {2, 3, 4}`). -/
def simdDeinterleaveReg (q : Bool) (size : BitVec 2) (selem sIdx : Nat)
    (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  let datasize := if q then 128 else 64
  let esize := 8 <<< size.toNat
  let elements := datasize / esize
  (List.range elements).foldl (fun acc e =>
    let idx := e * selem + sIdx
    let k := idx / elements
    let j := idx % elements
    let chunk := match k with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
    let lane := getSimdLane chunk esize j
    acc ||| (lane <<< (e * esize))) 0#128

/-- Evaluate AdvSIMD scalar `DUP <V><d>, <Vn>.<T>[<index>]`. -/
def evalSimdDupScalar (imm5 : BitVec 5) (vn : BitVec 128) : BitVec 128 :=
  if imm5.getLsbD 0 then
    getSimdLane vn 8 (imm5.toNat >>> 1)
  else if imm5.getLsbD 1 then
    getSimdLane vn 16 (imm5.toNat >>> 2)
  else if imm5.getLsbD 2 then
    getSimdLane vn 32 (imm5.toNat >>> 3)
  else
    getSimdLane vn 64 (imm5.toNat >>> 4)

/-- Evaluate AdvSIMD three-different instructions. -/
def evalSimdThreeDiff (q u : Bool) (size : BitVec 2) (opcode : BitVec 4)
    (vd vn vm : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< size.toNat
  let dstEsize := 2 * esize
  let numLanes := 64 / esize
  if opcode == 4#4 || opcode == 6#4 then
    let isSub := opcode == 6#4
    let roundConst : Int := if u then Int.ofNat (1 <<< (esize - 1)) else 0
    let dstMask : BitVec 64 := (1#64 <<< esize) - 1#64
    let res64 : BitVec 64 :=
      (List.range numLanes).foldl (fun acc e =>
        let e1 := simdLaneUInt dstEsize (getSimdLane vn dstEsize e)
        let e2 := simdLaneUInt dstEsize (getSimdLane vm dstEsize e)
        let sum := (if isSub then e1 - e2 else e1 + e2) + roundConst
        let narrow := (((intToSimdLane dstEsize sum) >>> esize).truncate 64) &&& dstMask
        acc ||| (narrow <<< (e * esize))) 0#64
    if q then res64 ++ vd.truncate 64 else res64.zeroExtend 128
  else
    let nHalf : BitVec 128 := if q then vn >>> 64 else vn
    let mHalf : BitVec 128 := if q then vm >>> 64 else vm
    let narrowVal (v : BitVec 128) (e : Nat) : Int :=
      let lane := getSimdLane v esize e
      if u then simdLaneUInt esize lane else simdLaneSInt esize lane
    let wideVal (v : BitVec 128) (e : Nat) : Int :=
      let lane := getSimdLane v dstEsize e
      if u then simdLaneUInt dstEsize lane else simdLaneSInt dstEsize lane
    (List.range numLanes).foldl (fun acc e =>
      let n := narrowVal nHalf e
      let m := narrowVal mHalf e
      let val : Int :=
        match opcode with
        | 0#4  => n + m
        | 1#4  => wideVal vn e + m
        | 2#4  => n - m
        | 3#4  => wideVal vn e - m
        | 5#4  => wideVal vd e + Int.ofNat (n - m).natAbs
        | 7#4  => Int.ofNat (n - m).natAbs
        | 8#4  => wideVal vd e + n * m
        | 10#4 => wideVal vd e - n * m
        | _    => n * m
      let wide := intToSimdLane dstEsize val
      acc ||| (wide <<< (e * dstEsize))) 0#128

/-- Arithmetic right shift of mathematical integer `value` by `shift > 0`, with optional
    rounding (`+ 2^(shift - 1)` before floor-dividing by `2^shift`). -/
def aslRShr (value : Int) (shift : Nat) (round : Bool) : Int :=
  if shift == 0 then value
  else
    let v := if round then value + Int.ofNat (1 <<< (shift - 1)) else value
    v / Int.ofNat (1 <<< shift)

/-- Signed saturation `SignedSatQ{esize}(i)` value component (`[-2^(esize-1), 2^(esize-1) - 1]`). -/
def aslSignedSat (esize : Nat) (i : Int) : BitVec 128 :=
  let half : Int := Int.ofNat (1 <<< (esize - 1))
  let maxVal : Int := half - 1
  let minVal : Int := -half
  let clamped : Int := if i > maxVal then maxVal else if i < minVal then minVal else i
  intToSimdLane esize clamped

/-- Unsigned saturation `UnsignedSatQ{esize}(i)` value component (`[0, 2^esize - 1]`). -/
def aslUnsignedSat (esize : Nat) (i : Int) : BitVec 128 :=
  let maxVal : Int := Int.ofNat (1 <<< esize) - 1
  let clamped : Int := if i > maxVal then maxVal else if i < 0 then 0 else i
  BitVec.ofNat 128 clamped.toNat

/-- Saturation `SatQ{esize}(i, unsigned)`. -/
def aslSat (esize : Nat) (i : Int) (unsigned : Bool) : BitVec 128 :=
  if unsigned then aslUnsignedSat esize i else aslSignedSat esize i

/-- Narrow `64 / esize` wide lanes of width `2 * esize` from 128-bit `vn` into a 64-bit result,
    writing `Vpart{64}(d, Q)` (`Q = false` zero-extends upper 64 bits; `Q = true` writes upper
    64 bits `[127:64]` and preserves `vd[63:0]`). -/
def narrowSimdLanes (q : Bool) (esize : Nat) (vd vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) : BitVec 128 :=
  let srcEsize := 2 * esize
  let numLanes := 64 / esize
  let dstMask : BitVec 64 := (1#64 <<< esize) - 1#64
  let res64 : BitVec 64 :=
    (List.range numLanes).foldl (fun acc e =>
      let wide := getSimdLane vn srcEsize e
      let narrow := ((f wide).truncate 64) &&& dstMask
      acc ||| (narrow <<< (e * esize))) 0#64
  if q then res64 ++ vd.truncate 64 else res64.zeroExtend 128

/-- Expand an 8-bit AdvSIMD modified immediate to 64 bits. -/
def advSimdExpandImm (op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8) : BitVec 64 :=
  let c31 := cmode.extractLsb' 1 3
  let c0 := cmode.getLsbD 0
  match c31 with
  | 0b000#3 =>
    let w32 : BitVec 32 := imm8.zeroExtend 32
    w32 ++ w32
  | 0b001#3 =>
    let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< 8
    w32 ++ w32
  | 0b010#3 =>
    let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< 16
    w32 ++ w32
  | 0b011#3 =>
    let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< 24
    w32 ++ w32
  | 0b100#3 =>
    let h16 : BitVec 16 := imm8.zeroExtend 16
    h16 ++ h16 ++ h16 ++ h16
  | 0b101#3 =>
    let h16 : BitVec 16 := (imm8.zeroExtend 16) <<< 8
    h16 ++ h16 ++ h16 ++ h16
  | 0b110#3 =>
    let w32 : BitVec 32 :=
      if !c0 then ((imm8.zeroExtend 32) <<< 8) ||| 0xff#32
      else ((imm8.zeroExtend 32) <<< 16) ||| 0xffff#32
    w32 ++ w32
  | _ =>
    if !c0 && !op then
      imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8
    else if !c0 && op then
      let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
      b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0
    else if c0 && !op then
      let w32 := vfpExpandImm32 imm8
      w32 ++ w32
    else
      vfpExpandImm64 imm8

/-- Count leading zero bits on an `esize`-bit SIMD lane. -/
def simdClz (esize : Nat) (lane : BitVec 128) : Nat :=
  ((List.range esize).foldl (fun (count, done) j =>
    let bitIdx := esize - 1 - j
    if done then (count, true)
    else if lane.getLsbD bitIdx then (count, true)
    else (count + 1, false)) (0, false)).1

/-- Count leading sign bits on an `esize`-bit SIMD lane. -/
def simdCls (esize : Nat) (lane : BitVec 128) : Nat :=
  let sign := lane.getLsbD (esize - 1)
  ((List.range (esize - 1)).foldl (fun (count, done) k =>
    let bitIdx := esize - 2 - k
    if done then (count, true)
    else if lane.getLsbD bitIdx != sign then (count, true)
    else (count + 1, false)) (0, false)).1

/-- Evaluate AdvSIMD modified-immediate encodings (`simdImmShift` with `immh == 0`) beyond basic
    `MOVI`: `MOVI` MSL (`cmode = 110x`), `MVNI` (`LSL` 16/32-bit and `MSL` 32-bit), `ORR`/`BIC`
    immediate (`cmode = 0xx1 / 10x1`), and vector `FMOV #imm8` (`cmode = 1111, o2 = 0`). -/
def evalSimdModImmExt (q op : Bool) (immb : BitVec 3) (opc : BitVec 5) (rn : BitVec 5)
    (vd : BitVec 128) : Except String (BitVec 128) :=
  let o2 := opc.getLsbD 0
  let cmode := opc.extractLsb' 1 4
  if o2 then
    if !op && cmode == 0b1111#4 then
      .error s!"unsupported AdvSIMD: simdImmShift vector-FP FMOV FP16 (q={if q then 1 else 0} op=0 cmode=1111 o2=1) — vector FP not modeled in Arm64/Trusted/ISA"
    else
      .error s!"unsupported AdvSIMD: simdImmShift modified-immediate (q={if q then 1 else 0} op={if op then 1 else 0} cmode={cmode.toNat} o2=1) — architecturally UNDEFINED"
  else
    let imm8 : BitVec 8 := immb ++ rn
    let imm64 := advSimdExpandImm op cmode imm8
    let packQ (d64 : BitVec 64) : BitVec 128 := if q then d64 ++ d64 else d64.zeroExtend 128
    let dst := if q then vd else (vd.truncate 64).zeroExtend 128
    if !op && ((cmode &&& 0b1001#4) == 0b0000#4 || (cmode &&& 0b1101#4) == 0b1000#4 ||
        (cmode &&& 0b1110#4) == 0b1100#4 || cmode == 0b1110#4 || cmode == 0b1111#4) then
      -- MOVI (LSL, MSL, 8-bit) and FMOV (vector 2S/4S)
      .ok (packQ imm64)
    else if !op && ((cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4) then
      -- ORR (vector, immediate) 16-bit and 32-bit
      .ok (dst ||| packQ imm64)
    else if op && ((cmode &&& 0b1001#4) == 0b0000#4 || (cmode &&& 0b1101#4) == 0b1000#4 ||
        (cmode &&& 0b1110#4) == 0b1100#4) then
      -- MVNI (LSL 16/32-bit and MSL 32-bit)
      .ok (packQ (~~~imm64))
    else if op && ((cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4) then
      -- BIC (vector, immediate) 16-bit and 32-bit
      .ok (dst &&& packQ (~~~imm64))
    else if op && cmode == 0b1110#4 then
      -- MOVI Dd / Vd.2D, #imm
      .ok (packQ imm64)
    else if op && cmode == 0b1111#4 then
      if q then
        -- FMOV Vd.2D, #imm8
        .ok (packQ imm64)
      else
        .error "unsupported AdvSIMD: simdImmShift modified-immediate (q=0 op=1 cmode=1111 o2=0) — architecturally UNDEFINED"
    else
      .error s!"unsupported AdvSIMD: simdImmShift modified-immediate (q={if q then 1 else 0} op={if op then 1 else 0} cmode={cmode.toNat} o2=0) — architecturally UNDEFINED"

/-- Evaluate AdvSIMD shift-by-immediate encodings (`simdImmShift` with `immh != 0`):
    `SSHR`/`USHR`, `SSRA`/`USRA`, `SRSHR`/`URSHR`, `SRSRA`/`URSRA`, `SRI`, `SHL`, `SLI`,
    `SQSHLU`, `SQSHL`/`UQSHL` (imm), narrowing `SHRN`/`RSHRN`/`SQSHRUN`/`SQRSHRUN`/`SQSHRN`/
    `SQRSHRN`/`UQSHRN`/`UQRSHRN` (+2), and widening `SSHLL`/`USHLL` (+2). -/
def evalSimdImmShiftNonZeroExt (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (vd vn : BitVec 128) : Except String (BitVec 128) :=
  let immhb := (immh ++ immb).toNat
  let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
  let shiftLeftAmt := immhb - esize
  let shiftRightAmt := 2 * esize - immhb
  if (opc == 0b00000#5 || opc == 0b00010#5 || opc == 0b00100#5 || opc == 0b00110#5) &&
      !(immh.getLsbD 3 && !q) then
    -- SSHR/USHR (`00000`), SSRA/USRA (`00010`), SRSHR/URSHR (`00100`), SRSRA/URSRA (`00110`)
    let round := opc == 0b00100#5 || opc == 0b00110#5
    let accum := opc == 0b00010#5 || opc == 0b00110#5
    let res := zipSimdLanes q esize vn vd (fun lane acc =>
      let val := if op then simdLaneUInt esize lane else simdLaneSInt esize lane
      let sh := intToSimdLane esize (aslRShr val shiftRightAmt round)
      if accum then acc + sh else sh)
    .ok res
  else if op && opc == 0b01100#5 && !(immh.getLsbD 3 && !q) then
    -- SQSHLU (immediate)
    let res := mapSimdLanes q esize vn (fun lane =>
      aslUnsignedSat esize ((simdLaneSInt esize lane) * Int.ofNat (1 <<< shiftLeftAmt)))
    .ok res
  else if opc == 0b01110#5 && !(immh.getLsbD 3 && !q) then
    -- SQSHL (`op = 0`) / UQSHL (`op = 1`) (immediate)
    let res := mapSimdLanes q esize vn (fun lane =>
      let val := if op then simdLaneUInt esize lane else simdLaneSInt esize lane
      aslSat esize (val * Int.ofNat (1 <<< shiftLeftAmt)) op)
    .ok res
  else if (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3 then
    -- SHRN/SHRN2 (`op = 0, 10000`), RSHRN/RSHRN2 (`op = 0, 10001`),
    -- SQSHRUN/SQSHRUN2 (`op = 1, 10000`), SQRSHRUN/SQRSHRUN2 (`op = 1, 10001`)
    let round := opc.getLsbD 0
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      if !op then
        intToSimdLane esize (aslRShr (simdLaneUInt (2 * esize) wide) shiftRightAmt round)
      else
        aslUnsignedSat esize (aslRShr (simdLaneSInt (2 * esize) wide) shiftRightAmt round))
    .ok res
  else if (opc == 0b10010#5 || opc == 0b10011#5) && !immh.getLsbD 3 then
    -- SQSHRN/SQSHRN2 (`op = 0, 10010`), SQRSHRN/SQRSHRN2 (`op = 0, 10011`),
    -- UQSHRN/UQSHRN2 (`op = 1, 10010`), UQRSHRN/UQRSHRN2 (`op = 1, 10011`)
    let round := opc.getLsbD 0
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      let val := if op then simdLaneUInt (2 * esize) wide else simdLaneSInt (2 * esize) wide
      aslSat esize (aslRShr val shiftRightAmt round) op)
    .ok res
  else if !op && opc == 0b10100#5 && !immh.getLsbD 3 then
    -- SSHLL / SSHLL2 (`SXTL` / `SXTL2` when `shiftLeftAmt == 0`)
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    let dstEsize := 2 * esize
    let numLanes := 64 / esize
    let res : BitVec 128 :=
      (List.range numLanes).foldl (fun acc e =>
        let lane := getSimdLane half esize e
        let sVal := (simdLaneSInt esize lane) * Int.ofNat (1 <<< shiftLeftAmt)
        let wide := intToSimdLane dstEsize sVal
        acc ||| (wide <<< (e * dstEsize))) 0#128
    .ok res
  else if (opc == 0b11100#5 || opc == 0b11111#5) && (immh.extractLsb' 2 2 != 0#2) &&
      !(immh.getLsbD 3 && !q) then
    let mnem :=
      if opc == 0b11100#5 then (if op then "UCVTF" else "SCVTF")
      else (if op then "FCVTZU" else "FCVTZS")
    .error s!"unsupported AdvSIMD: simdImmShift vector-FP fixed-point {mnem} (q={if q then 1 else 0} u={if op then 1 else 0} immh={immh.toNat} immb={immb.toNat} opcode={opc.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
  else
    .error s!"unsupported AdvSIMD: simdImmShift (q={if q then 1 else 0} u={if op then 1 else 0} immh={immh.toNat} immb={immb.toNat} opcode={opc.toNat}) — architecturally UNDEFINED"

/-- Name the vector-FP mnemonic in `simdThreeSame` (`opcode[4:3] == 11`) when known. -/
def simdThreeSameFpMnemonic (u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Option String :=
  let s1 := size.getLsbD 1
  match opcode with
  | 0b11000#5 => some (if !u then (if !s1 then "FMAXNM" else "FMINNM") else (if !s1 then "FMAXNMP" else "FMINNMP"))
  | 0b11001#5 => if !u then some (if !s1 then "FMLA" else "FMLS") else some "BFMLA/BFMLS"
  | 0b11010#5 => if !u then some (if !s1 then "FADD" else "FSUB") else (if !s1 then some "FADDP" else some "BFDOT")
  | 0b11011#5 => if !s1 then some (if !u then "FMULX" else "FMUL") else none
  | 0b11100#5 => if !u then (if !s1 then some "FCMEQ" else none) else some (if !s1 then "FCMGE" else "FCMGT")
  | 0b11101#5 => if u then some (if !s1 then "FACGE" else "FACGT") else some "FMLAL2/FMLSL2"
  | 0b11110#5 => some (if !u then (if !s1 then "FMAX" else "FMIN") else (if !s1 then "FMAXP" else "FMINP"))
  | 0b11111#5 => if !u then some (if !s1 then "FRECPS" else "FRSQRTS") else (if !s1 then some "FDIV" else none)
  | _ => none

/-- Evaluate `simdThreeSame` encodings beyond core logical/add/sub/cmp/sshl/addp. -/
def evalSimdThreeSameExt (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) : Except String (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let truncQ (x : BitVec 128) : BitVec 128 := if q then x else (x.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2) then
    -- BIT (`u = 1, size = 10`) and BIF (`u = 1, size = 11`)
    let mask := if size == 0b10#2 then vm else ~~~vm
    .ok (truncQ (vd ^^^ ((vd ^^^ vn) &&& mask)))
  else if (opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2 then
    -- Halving arithmetic: SHADD/UHADD (`00000`), SRHADD/URHADD (`00010`), SHSUB/UHSUB (`00100`)
    let round := opcode == 0b00010#5
    let isSub := opcode == 0b00100#5
    let res := zipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      let sum := if isSub then v1 - v2 else v1 + v2
      intToSimdLane esize (aslRShr sum 1 round))
    .ok res
  else if (opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !q) then
    -- Saturating arithmetic: SQADD/UQADD (`00001`), SQSUB/UQSUB (`00101`)
    let isSub := opcode == 0b00101#5
    let res := zipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      let sum := if isSub then v1 - v2 else v1 + v2
      aslSat esize sum u)
    .ok res
  else if !(size == 0b11#2 && !q) &&
      (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5) then
    -- Variable shifts: SQSHL/UQSHL (`01001`), SRSHL/URSHL (`01010`), SQRSHL/UQRSHL (`01011`)
    let round := opcode == 0b01010#5 || opcode == 0b01011#5
    let sat := opcode == 0b01001#5 || opcode == 0b01011#5
    let maxSh : Int := Int.ofNat (esize + 1)
    let res := zipSimdLanes q esize vn vm (fun a b =>
      let rawShift : Int := (b.truncate 8).toInt
      let shift : Int :=
        if rawShift > maxSh then maxSh else if rawShift < -maxSh then -maxSh else rawShift
      let val : Int := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let shifted : Int :=
        if shift >= 0 then val * Int.ofNat (1 <<< shift.toNat)
        else aslRShr val (-shift).toNat round
      if sat then aslSat esize shifted u else intToSimdLane esize shifted)
    .ok res
  else if (opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2 then
    -- Element-wise min/max: SMAX/UMAX (`01100`), SMIN/UMIN (`01101`)
    let isMax := opcode == 0b01100#5
    let res := zipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      intToSimdLane esize (if isMax then max v1 v2 else min v1 v2))
    .ok res
  else if (opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2 then
    -- Absolute difference & accumulate: SABD/UABD (`01110`), SABA/UABA (`01111`)
    let isAcc := opcode == 0b01111#5
    let diffVec := zipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      BitVec.ofNat 128 (v1 - v2).natAbs)
    let res := if isAcc then zipSimdLanes q esize vd diffVec (fun acc d => acc + d) else diffVec
    .ok res
  else if opcode == 0b10010#5 && size != 0b11#2 then
    -- MLA (`u = 0`) and MLS (`u = 1`)
    let prodVec := zipSimdLanes q esize vn vm (fun a b => a * b)
    let res := zipSimdLanes q esize vd prodVec (fun acc p => if u then acc - p else acc + p)
    .ok res
  else if opcode == 0b10011#5 && !u && size != 0b11#2 then
    -- MUL (`u = 0, size != 11`)
    .ok (zipSimdLanes q esize vn vm (fun a b => a * b))
  else if opcode == 0b10011#5 && u && size == 0b00#2 then
    -- PMUL Vd.<8B|16B>, Vn.<8B|16B>, Vm.<8B|16B> (`u = 1, size = 00`)
    .ok (zipSimdLanes q 8 vn vm (fun a b => polyMul 8 (a.truncate 64) (b.truncate 64)))
  else if (opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2 then
    -- Pairwise min/max: SMAXP/UMAXP (`10100`), SMINP/UMINP (`10101`)
    let isMax := opcode == 0b10100#5
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let res : BitVec 128 :=
      (List.range elems).foldl (fun acc i =>
        let src := if i < half then vn else vm
        let j := if i < half then i else i - half
        let a := getSimdLane src esize (2 * j)
        let b := getSimdLane src esize (2 * j + 1)
        let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
        let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
        let lane := intToSimdLane esize (if isMax then max v1 v2 else min v1 v2)
        acc ||| (lane <<< (i * esize))) 0#128
    .ok res
  else if opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2) then
    -- SQDMULH (`u = 0`) and SQRDMULH (`u = 1`) on 16-bit (`01`) and 32-bit (`10`) lanes
    let res := zipSimdLanes q esize vn vm (fun a b =>
      let v1 := simdLaneSInt esize a
      let v2 := simdLaneSInt esize b
      aslSignedSat esize (aslRShr (2 * v1 * v2) esize u))
    .ok res
  else
    match simdThreeSameFpMnemonic u size opcode with
    | some mnem =>
      .error s!"unsupported AdvSIMD: simdThreeSame vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
    | none =>
      .error s!"unsupported AdvSIMD: simdThreeSame (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED"

/-- Name the vector-FP mnemonic in `simdTwoRegMisc` when known. -/
def simdTwoRegMiscFpMnemonic (u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Option String :=
  let s1 := size.getLsbD 1
  match opcode with
  | 0b01100#5 => if s1 then some (if !u then "FCMGT" else "FCMGE") else none
  | 0b01101#5 => if !u && !s1 then some "FCMEQ" else if u && s1 then some "FCMLE" else none
  | 0b01110#5 => if !u && s1 then some "FCMLT" else none
  | 0b10110#5 => if !s1 then some (if !u then "FCVTN" else "FCVTXN") else none
  | 0b10111#5 => if !u && !s1 then some "FCVTL" else none
  | 0b11000#5 => if !u then some (if !s1 then "FRINTN" else "FRINTP") else if !s1 then some "FRINTA" else none
  | 0b11001#5 => some (if !u then (if !s1 then "FRINTM" else "FRINTZ") else (if !s1 then "FRINTX" else "FRINTI"))
  | 0b11010#5 => some (if !u then (if !s1 then "FCVTNS" else "FCVTPS") else (if !s1 then "FCVTNU" else "FCVTPU"))
  | 0b11011#5 => some (if !u then (if !s1 then "FCVTMS" else "FCVTZS") else (if !s1 then "FCVTMU" else "FCVTZU"))
  | 0b11100#5 => if !s1 then some (if !u then "FCVTAS" else "FCVTAU") else none
  | 0b11101#5 => some (if !s1 then (if !u then "SCVTF" else "UCVTF") else (if !u then "FRECPE" else "FRSQRTE"))
  | 0b11110#5 => if !s1 then some (if !u then "FRINT32Z" else "FRINT32X") else none
  | 0b11111#5 => if !s1 then some (if !u then "FRINT64Z" else "FRINT64X") else if u then some "FSQRT" else none
  | _ => none

/-- Evaluate `simdTwoRegMisc` encodings beyond core `REV64`/`REV32`/zero-comparisons/`NOT`/`CNT`. -/
def evalSimdTwoRegMiscExt (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) : Except String (BitVec 128) :=
  let esize := 8 <<< size.toNat
  if !u && opcode == 0b00001#5 && size == 0b00#2 then
    -- REV16 Vd.<8B|16B>, Vn.<8B|16B>: reverse bytes within each 16-bit halfword
    let lo := rev16_64 (vn.truncate 64)
    let hi := if q then rev16_64 (vn.extractLsb' 64 64) else 0#64
    .ok (hi ++ lo)
  else if (opcode == 0b00010#5 || opcode == 0b00110#5) && size != 0b11#2 then
    -- Pairwise add long & accumulate: SADDLP/UADDLP (`00010`), SADALP/UADALP (`00110`)
    let isAcc := opcode == 0b00110#5
    let dstEsize := 2 * esize
    let numPairs := (if q then 128 else 64) / dstEsize
    let dstMask : BitVec 128 := (1#128 <<< dstEsize) - 1#128
    let res : BitVec 128 :=
      (List.range numPairs).foldl (fun acc e =>
        let p0 := getSimdLane vn esize (2 * e)
        let p1 := getSimdLane vn esize (2 * e + 1)
        let v0 := if u then simdLaneUInt esize p0 else simdLaneSInt esize p0
        let v1 := if u then simdLaneUInt esize p1 else simdLaneSInt esize p1
        let sum := intToSimdLane dstEsize (v0 + v1)
        let outLane := if isAcc then (getSimdLane vd dstEsize e + sum) &&& dstMask else sum
        acc ||| (outLane <<< (e * dstEsize))) 0#128
    .ok res
  else if opcode == 0b00011#5 && !(size == 0b11#2 && !q) then
    -- SUQADD (`u = 0`) and USQADD (`u = 1`)
    let res := zipSimdLanes q esize vn vd (fun a d =>
      if !u then
        aslSignedSat esize (simdLaneUInt esize a + simdLaneSInt esize d)
      else
        aslUnsignedSat esize (simdLaneSInt esize a + simdLaneUInt esize d))
    .ok res
  else if opcode == 0b00100#5 && size != 0b11#2 then
    -- CLS (`u = 0`) / CLZ (`u = 1`)
    let res := mapSimdLanes q esize vn (fun lane =>
      BitVec.ofNat 128 (if u then simdClz esize lane else simdCls esize lane))
    .ok res
  else if u && opcode == 0b00101#5 && size == 0b01#2 then
    -- RBIT Vd.<8B|16B>, Vn.<8B|16B>: reverse bits within each byte (`size = 01` in encoding)
    let res := mapSimdLanes q 8 vn (fun a => (reverseBits (a.truncate 8)).zeroExtend 128)
    .ok res
  else if opcode == 0b00111#5 && !(size == 0b11#2 && !q) then
    -- SQABS (`u = 0`) and SQNEG (`u = 1`)
    let res := mapSimdLanes q esize vn (fun a =>
      let v := simdLaneSInt esize a
      aslSignedSat esize (if u then -v else Int.ofNat v.natAbs))
    .ok res
  else if opcode == 0b01011#5 && !(size == 0b11#2 && !q) then
    -- ABS (`u = 0`) and NEG (`u = 1`)
    let res := mapSimdLanes q esize vn (fun a =>
      let v := simdLaneSInt esize a
      intToSimdLane esize (if u then -v else Int.ofNat v.natAbs))
    .ok res
  else if opcode == 0b01111#5 && size.getLsbD 1 && !(size == 0b11#2 && !q) then
    -- FABS (`u = 0`) and FNEG (`u = 1`) on 32-bit (`size = 10`) and 64-bit (`size = 11, q = 1`) lanes
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let res := mapSimdLanes q esize vn (fun a =>
      if u then a ^^^ signBit else a &&& (signBit - 1#128))
    .ok res
  else if opcode == 0b10010#5 && size != 0b11#2 then
    -- XTN/XTN2 (`u = 0`) and SQXTUN/SQXTUN2 (`u = 1`)
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      if !u then wide
      else aslUnsignedSat esize (simdLaneSInt (2 * esize) wide))
    .ok res
  else if u && opcode == 0b10011#5 && size != 0b11#2 then
    -- SHLL / SHLL2 Vd.<2*esize>, Vn.<esize>, #esize (`U = 1, opcode = 10011`)
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    let dstEsize := 2 * esize
    let numLanes := 64 / esize
    let dstMask : BitVec 128 := (1#128 <<< dstEsize) - 1#128
    let res : BitVec 128 :=
      (List.range numLanes).foldl (fun acc e =>
        let lane := getSimdLane half esize e
        let wide := (lane <<< esize) &&& dstMask
        acc ||| (wide <<< (e * dstEsize))) 0#128
    .ok res
  else if opcode == 0b10100#5 && size != 0b11#2 then
    -- SQXTN/SQXTN2 (`u = 0`) and UQXTN/UQXTN2 (`u = 1`)
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      if !u then aslSignedSat esize (simdLaneSInt (2 * esize) wide)
      else aslUnsignedSat esize (simdLaneUInt (2 * esize) wide))
    .ok res
  else if opcode == 0b11100#5 && size == 0b10#2 then
    -- URECPE (`u = 0`) and URSQRTE (`u = 1`) on 32-bit lanes (`2S` / `4S`)
    let res := mapSimdLanes q 32 vn (fun x =>
      if !u then
        if !x.getLsbD 31 then 0xffffffff#128
        else
          let scaled := (x.extractLsb' 23 9).toNat * 2 + 1
          let b := (1 <<< 19) / scaled
          let r := (b + 1) / 2
          (BitVec.ofNat 128 r) <<< 23
      else
        if (x.extractLsb' 30 2) == 0#2 then 0xffffffff#128
        else
          let a :=
            if x.getLsbD 31 then (((x.extractLsb' 24 8).toNat) * 2 + 1) * 2
            else ((x.extractLsb' 23 8).toNat) * 2 + 1
          let b := (List.range 512).foldl (fun best k =>
            let cand := 512 + k
            if a * cand * cand < (1 <<< 28) then cand else best) 512
          let r := (b + 1) / 2
          (BitVec.ofNat 128 r) <<< 23)
    .ok res
  else
    match simdTwoRegMiscFpMnemonic u size opcode with
    | some mnem =>
      .error s!"unsupported AdvSIMD: simdTwoRegMisc vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
    | none =>
      .error s!"unsupported AdvSIMD: simdTwoRegMisc (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED"

end AsmCore
