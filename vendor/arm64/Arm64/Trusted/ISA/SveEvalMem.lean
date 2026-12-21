/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.State

/-!
# ARMv9 SVE / SVE2 Control, Predicate, & Memory Semantics (`Arm64.Trusted.ISA.SveEvalMem`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Architectural execution semantics `Arm64.Sve.execMemOrCtrl?` for
  `SveInstr` Group A (vector-length arithmetic, element counting, scalar/vector count-based
  increment/decrement, predicate generation/test/logic/permute/`WHILE*`/`CTERM`/`PFIRST`/`PNEXT`,
  and `FFR` control) and Group B (register/predicate spill/fill, contiguous predicated/non-temporal/
  first-fault/non-fault loads and stores, load-and-broadcast `LD1R*`, load-and-replicate quadword
  `LD1RQ*`, multi-vector interleaved `LD2..4`/`ST2..4`, and architectural prefetch NOPs).
- **Kernel-Evaluation Design**: All lane and byte loops use structural recursion on `Nat` so
  `decide +kernel` evaluates cleanly without well-founded recursion overhead.
-/

@[expose] public section

namespace Arm64

namespace Sve

/-! ## Saturation, Predicate, & Memory Helpers -/

/-- Clamp a signed integer `x` into the `w`-bit two's-complement range `[-2^(w-1), 2^(w-1) - 1]`. -/
def satSigned (w : Nat) (x : Int) : BitVec w :=
  let lo : Int := -(Int.ofNat (1 <<< (w - 1)))
  let hi : Int := Int.ofNat ((1 <<< (w - 1)) - 1)
  let clamped : Int := if x < lo then lo else if x > hi then hi else x
  BitVec.ofInt w clamped

/-- Clamp an integer `x` into the `w`-bit unsigned range `[0, 2^w - 1]`. -/
def satUnsigned (w : Nat) (x : Int) : BitVec w :=
  if x < 0 then
    BitVec.ofNat w 0
  else
    let hi : Nat := (1 <<< w) - 1
    let n : Nat := x.toNat
    if n > hi then BitVec.allOnes w else BitVec.ofNat w n

/-- Apply scalar wrapping or saturating increment/decrement by `delta` (`INC*`/`DEC*`,
    `SQINC*`/`SQDEC*`, `UQINC*`/`UQDEC*`, `INCP`/`DECP`, `SQINCP`/`UQINCP`/`SQDECP`/`UQDECP`).
    Per ARM ASL, 32-bit signed saturating ops sign-extend to 64 bits (`SignExtend{64}`), while
    32-bit unsigned saturating ops zero-extend to 64 bits (`ZeroExtend{64}`). -/
def applyScalarIncDec (mode : SveIncMode) (isDec is32 : Bool) (op64 : BitVec 64) (delta : Nat) :
    BitVec 64 :=
  let signedDelta : Int := if isDec then -(Int.ofNat delta) else Int.ofNat delta
  match mode with
  | .wrap =>
    if is32 then
      let v32 := op64.truncate 32
      let d32 := BitVec.ofNat 32 delta
      (if isDec then v32 - d32 else v32 + d32).zeroExtend 64
    else
      let d64 := BitVec.ofNat 64 delta
      if isDec then op64 - d64 else op64 + d64
  | .sq =>
    if is32 then
      let v32 := op64.truncate 32
      (satSigned 32 (v32.toInt + signedDelta)).signExtend 64
    else
      satSigned 64 (op64.toInt + signedDelta)
  | .uq =>
    if is32 then
      let v32 := op64.truncate 32
      (satUnsigned 32 (Int.ofNat v32.toNat + signedDelta)).zeroExtend 64
    else
      satUnsigned 64 (Int.ofNat op64.toNat + signedDelta)

/-- Sign-extend an `es`-sized lane stored in the low bits of `v : BitVec 64` to `Int`. -/
@[inline] def laneToSInt (es : SveElemSize) (v : BitVec 64) : Int :=
  match es with
  | .B8  => (v.truncate 8).toInt
  | .H16 => (v.truncate 16).toInt
  | .S32 => (v.truncate 32).toInt
  | .D64 => v.toInt

/-- Apply wrapping or saturating increment/decrement by `delta` to one `es`-sized vector lane. -/
def applyElemIncDec (es : SveElemSize) (mode : SveIncMode) (isDec : Bool)
    (op64 : BitVec 64) (delta : Nat) : BitVec 64 :=
  let signedDelta : Int := if isDec then -(Int.ofNat delta) else Int.ofNat delta
  match mode with
  | .wrap =>
    let d := BitVec.ofNat 64 delta
    if isDec then op64 - d else op64 + d
  | .sq =>
    match es with
    | .B8  => (satSigned 8 (laneToSInt .B8 op64 + signedDelta)).zeroExtend 64
    | .H16 => (satSigned 16 (laneToSInt .H16 op64 + signedDelta)).zeroExtend 64
    | .S32 => (satSigned 32 (laneToSInt .S32 op64 + signedDelta)).zeroExtend 64
    | .D64 => satSigned 64 (laneToSInt .D64 op64 + signedDelta)
  | .uq =>
    match es with
    | .B8  => (satUnsigned 8 (Int.ofNat op64.toNat + signedDelta)).zeroExtend 64
    | .H16 => (satUnsigned 16 (Int.ofNat op64.toNat + signedDelta)).zeroExtend 64
    | .S32 => (satUnsigned 32 (Int.ofNat op64.toNat + signedDelta)).zeroExtend 64
    | .D64 => satUnsigned 64 (Int.ofNat op64.toNat + signedDelta)

/-- Map `applyElemIncDec` across all `lanes` elements of a `Z` register. -/
def mapZIncDec (zVal : BitVec 2048) (es : SveElemSize) (mode : SveIncMode) (isDec : Bool)
    (delta lanes : Nat) : BitVec 2048 :=
  let rec go (rem e : Nat) (acc : BitVec 2048) : BitVec 2048 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let lane := getZLane64 zVal e es.bits
      let out := applyElemIncDec es mode isDec lane delta
      go k (e + 1) (setZLane64 acc e es.bits out)
  go lanes 0 0#2048

/-- Count active elements in `p` at element byte stride `eBytes` across `lanes` lanes. -/
def countActivePred (p : BitVec 256) (lanes eBytes : Nat) : Nat :=
  let rec go (rem e acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let acc' := if activePredElem p e eBytes then acc + 1 else acc
      go k (e + 1) acc'
  go lanes 0 0

/-- Count lanes active in both `pg` and `pn` at element byte stride `eBytes`. -/
def countActivePredBoth (pg pn : BitVec 256) (lanes eBytes : Nat) : Nat :=
  let rec go (rem e acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let acc' := if activePredElem pg e eBytes && activePredElem pn e eBytes then acc + 1 else acc
      go k (e + 1) acc'
  go lanes 0 0

/-- Whether any lane `0 .. lanes - 1` is active in `p` at element byte stride `eBytes`. -/
def anyActivePred (p : BitVec 256) (lanes eBytes : Nat) : Bool :=
  let rec go (rem e : Nat) : Bool :=
    match rem with
    | 0 => false
    | k + 1 => if activePredElem p e eBytes then true else go k (e + 1)
  go lanes 0

/-- Extract the full `psize`-bit predicate slot at index `idx` (bits `[idx*psize + psize - 1 : idx*psize]`). -/
@[inline] def getPredSlot (p : BitVec 256) (idx psize : Nat) : BitVec 256 :=
  (p >>> (idx * psize)) &&& (BitVec.allOnes 256 >>> (256 - psize))

/-- Place a `psize`-bit slot value (in low bits of `slot`) at index `idx` of `acc`. -/
@[inline] def putPredSlot (acc : BitVec 256) (idx psize : Nat) (slot : BitVec 256) : BitVec 256 :=
  let lo := idx * psize
  let mask := (BitVec.allOnes 256 >>> (256 - psize)) <<< lo
  (acc &&& ~~~mask) ||| ((slot &&& (BitVec.allOnes 256 >>> (256 - psize))) <<< lo)

/-- Evaluate one `WHILE*` comparison condition between `op1` and `op2` at width `w`. -/
@[inline] def whileCond {w : Nat} (op : SveWhileOp) (op1 op2 : BitVec w) : Bool :=
  match op with
  | .lt => op1.toInt < op2.toInt
  | .le => op1.toInt <= op2.toInt
  | .lo => op1.toNat < op2.toNat
  | .ls => op1.toNat <= op2.toNat
  | .ge => op1.toInt >= op2.toInt
  | .gt => op1.toInt > op2.toInt
  | .hs => op1.toNat >= op2.toNat
  | .hi => op1.toNat > op2.toNat

/-- Evaluate `WHILELT`/`LE`/`LO`/`LS` (ascending `e = 0 .. lanes - 1`, `op1 := op1 + 1`) or
    SVE2 `WHILEGE`/`GT`/`HS`/`HI` (descending `e = lanes - 1 .. 0`, `op1 := op1 - 1`) at scalar
    width `w` (`32` or `64`), matching ARM ASL `while*_p_p_rr`. -/
def evalWhileBits {w : Nat} (es : SveElemSize) (op : SveWhileOp) (op1Init op2 : BitVec w)
    (lanes : Nat) : BitVec 256 :=
  let isDesc := match op with | .ge | .gt | .hs | .hi => true | _ => false
  if isDesc then
    let rec goDesc (rem : Nat) (op1 : BitVec w) (last : Bool) (acc : BitVec 256) : BitVec 256 :=
      match rem with
      | 0 => acc
      | k + 1 =>
        let last' := last && whileCond op op1 op2
        let acc' := setPredElem acc k es.bytes last'
        goDesc k (op1 - BitVec.ofNat w 1) last' acc'
    goDesc lanes op1Init true 0#256
  else
    let rec goAsc (rem e : Nat) (op1 : BitVec w) (last : Bool) (acc : BitVec 256) : BitVec 256 :=
      match rem with
      | 0 => acc
      | k + 1 =>
        let last' := last && whileCond op op1 op2
        let acc' := setPredElem acc e es.bytes last'
        goAsc k (e + 1) (op1 + BitVec.ofNat w 1) last' acc'
    goAsc lanes 0 op1Init true 0#256

/-- Find the lowest active lane `e ∈ [start, start + rem)` in `p` at stride `eBytes`. -/
def findFirstActiveFrom (p : BitVec 256) (start rem eBytes : Nat) : Option Nat :=
  let rec go (r e : Nat) : Option Nat :=
    match r with
    | 0 => none
    | k + 1 => if activePredElem p e eBytes then some e else go k (e + 1)
  go rem start

/-- Find the highest active lane `e ∈ [0, lanes)` in `p` at stride `eBytes` (ARM ASL `LastActiveElement`). -/
def findLastActive (p : BitVec 256) (lanes eBytes : Nat) : Option Nat :=
  let rec go (rem : Nat) : Option Nat :=
    match rem with
    | 0 => none
    | k + 1 => if activePredElem p k eBytes then some k else go k
  go lanes

/-- Read a little-endian memory element of size `msz`, sign- or zero-extended to 64 bits. -/
@[inline] def readMemElem {V : Type} (m : Mem V) (msz : SveElemSize) (signed : Bool)
    (addr : BitVec 64) : BitVec 64 :=
  match msz with
  | .B8 =>
    let b := m.read8 addr
    if signed then b.signExtend 64 else b.zeroExtend 64
  | .H16 =>
    let h := m.read16 addr
    if signed then h.signExtend 64 else h.zeroExtend 64
  | .S32 =>
    let w := m.read32 addr
    if signed then w.signExtend 64 else w.zeroExtend 64
  | .D64 =>
    m.read64 addr

/-- Write the low `msz.bits` bits of `val` to little-endian memory at `addr`. -/
@[inline] def writeMemElem {V : Type} [VmMeta V] (m : Mem V) (msz : SveElemSize)
    (addr : BitVec 64) (val : BitVec 64) : Mem V :=
  match msz with
  | .B8  => m.write8 addr (val.truncate 8)
  | .H16 => m.write16 addr (val.truncate 16)
  | .S32 => m.write32 addr (val.truncate 32)
  | .D64 => m.write64 addr val

/-- Read `nBytes` little-endian bytes from `m` starting at `addr` into a `BitVec 2048`. -/
def readMemZ {V : Type} (m : Mem V) (addr : BitVec 64) (nBytes : Nat) : BitVec 2048 :=
  let rec go (rem i : Nat) (curAddr : BitVec 64) (acc : BitVec 2048) : BitVec 2048 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let b : BitVec 2048 := (m.read8 curAddr).zeroExtend 2048
      go k (i + 1) (curAddr + 1#64) (acc ||| (b <<< (i * 8)))
  go nBytes 0 addr 0#2048

/-- Write `nBytes` little-endian bytes from `zVal` into `m` starting at `addr`. -/
def writeMemZ {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (zVal : BitVec 2048)
    (nBytes : Nat) : Mem V :=
  let rec go (rem i : Nat) (curAddr : BitVec 64) (curMem : Mem V) : Mem V :=
    match rem with
    | 0 => curMem
    | k + 1 =>
      let b : BitVec 8 := (zVal.extractLsb' (i * 8) 8)
      go k (i + 1) (curAddr + 1#64) (curMem.write8 curAddr b)
  go nBytes 0 addr m

/-- Read `nBytes` little-endian bytes from `m` starting at `addr` into a `BitVec 256`. -/
def readMemP {V : Type} (m : Mem V) (addr : BitVec 64) (nBytes : Nat) : BitVec 256 :=
  let rec go (rem i : Nat) (curAddr : BitVec 64) (acc : BitVec 256) : BitVec 256 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let b : BitVec 256 := (m.read8 curAddr).zeroExtend 256
      go k (i + 1) (curAddr + 1#64) (acc ||| (b <<< (i * 8)))
  go nBytes 0 addr 0#256

/-- Write `nBytes` little-endian bytes from `pVal` into `m` starting at `addr`. -/
def writeMemP {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (pVal : BitVec 256)
    (nBytes : Nat) : Mem V :=
  let rec go (rem i : Nat) (curAddr : BitVec 64) (curMem : Mem V) : Mem V :=
    match rem with
    | 0 => curMem
    | k + 1 =>
      let b : BitVec 8 := (pVal.extractLsb' (i * 8) 8)
      go k (i + 1) (curAddr + 1#64) (curMem.write8 curAddr b)
  go nBytes 0 addr m

/-- Normal / non-temporal contiguous `LD1*`/`LDNT1*` lane loop. -/
def execLd1Normal {OsExt VmExt : Type} [VmMeta VmExt]
    (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  let lanes := es.lanes s.sve.vlBytes
  let pgVal := s.readPReg (pg.zeroExtend 4)
  let step : BitVec 64 := BitVec.ofNat 64 msz.bytes
  let rec go (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 2048) : Option (BitVec 2048) :=
    match rem with
    | 0 => some acc
    | k + 1 =>
      if activePredElem pgVal e es.bytes then
        if !s.mem.canRead curAddr msz.bytes then
          none
        else
          let data := readMemElem s.mem msz signed curAddr
          go k (e + 1) (curAddr + step) (setZLane64 acc e es.bits data)
      else
        go k (e + 1) (curAddr + step) acc
  match go lanes 0 addr 0#2048 with
  | none => s.setStatus (.Exception "permission fault")
  | some res => (s.writeZReg zt res).advancePC

/-- Shared contiguous `LD1*`/`LDNT1*`/`LDFF1*`/`LDNF1*` execution given effective base address `addr`.
    First-fault (`LDFF1*`) and non-fault (`LDNF1*`) loads fail closed because Arm `MemNF` allows
    spurious suppression of any element after the first. -/
def execLd1 {OsExt VmExt : Type} [VmMeta VmExt]
    (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  match kind with
  | .normal | .nonTemporal => execLd1Normal es msz signed pg zt addr s
  | .firstFault | .nonFault => s.setStatus (.Exception "unmodeled nondeterministic SVE load")

/-- Shared contiguous `ST1*`/`STNT1*` execution given effective base address `addr`. -/
def execSt1 {OsExt VmExt : Type} [VmMeta VmExt]
    (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  let lanes := es.lanes s.sve.vlBytes
  let pgVal := s.readPReg (pg.zeroExtend 4)
  let srcVal := s.readZReg zt
  let step : BitVec 64 := BitVec.ofNat 64 msz.bytes
  let rec go (rem e : Nat) (curAddr : BitVec 64) (curMem : Mem VmExt) : Option (Mem VmExt) :=
    match rem with
    | 0 => some curMem
    | k + 1 =>
      if activePredElem pgVal e es.bytes then
        if !curMem.canWrite curAddr msz.bytes then
          none
        else
          let elem := getZLane64 srcVal e es.bits
          go k (e + 1) (curAddr + step) (writeMemElem curMem msz curAddr elem)
      else
        go k (e + 1) (curAddr + step) curMem
  match go lanes 0 addr s.mem with
  | none => s.setStatus (.Exception "permission fault")
  | some m' => (s.setMem m').advancePC

/-- Shared `LD1RQ*` execution (load 128-bit quadword predicated by low 16 bits of `Pg`, then
    replicate across all `vlQuads` quadwords of `Zt`). -/
def execLd1rq {OsExt VmExt : Type} [VmMeta VmExt]
    (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  let qLanes := 16 / es.bytes
  let pgVal := s.readPReg (pg.zeroExtend 4)
  let step : BitVec 64 := BitVec.ofNat 64 es.bytes
  let rec goQuad (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 128) : Option (BitVec 128) :=
    match rem with
    | 0 => some acc
    | k + 1 =>
      if activePredElem pgVal e es.bytes then
        if !s.mem.canRead curAddr es.bytes then
          none
        else
          let data := readMemElem s.mem es false curAddr
          let mask64 : BitVec 64 := BitVec.allOnes 64 >>> (64 - es.bits)
          let lane128 : BitVec 128 := ((data &&& mask64).zeroExtend 128) <<< (e * es.bits)
          goQuad k (e + 1) (curAddr + step) (acc ||| lane128)
      else
        goQuad k (e + 1) (curAddr + step) acc
  match goQuad qLanes 0 addr 0#128 with
  | none => s.setStatus (.Exception "permission fault")
  | some quad =>
    let quad2048 : BitVec 2048 := quad.zeroExtend 2048
    let rec rep (rem q : Nat) (acc : BitVec 2048) : BitVec 2048 :=
      match rem with
      | 0 => acc
      | k + 1 => rep k (q + 1) (acc ||| (quad2048 <<< (q * 128)))
    let res := rep s.sve.vlQuads 0 0#2048
    (s.writeZReg zt res).advancePC

/-- Shared multi-vector interleaved load (`LD2*`/`LD3*`/`LD4*`) execution given base `addr`. -/
def execLdN {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  let lanes := es.lanes s.sve.vlBytes
  let pgVal := s.readPReg (pg.zeroExtend 4)
  let loadOneReg (r : Nat) : Option (BitVec 2048) :=
    let rec goLane (rem e : Nat) (acc : BitVec 2048) : Option (BitVec 2048) :=
      match rem with
      | 0 => some acc
      | k + 1 =>
        if activePredElem pgVal e es.bytes then
          let laneAddr := addr + BitVec.ofNat 64 ((e * nreg + r) * es.bytes)
          if !s.mem.canRead laneAddr es.bytes then
            none
          else
            let data := readMemElem s.mem es false laneAddr
            goLane k (e + 1) (setZLane64 acc e es.bits data)
        else
          goLane k (e + 1) acc
    goLane lanes 0 0#2048
  let rec goRegs (rem r : Nat) (cur : CpuState OsExt VmExt) : Option (CpuState OsExt VmExt) :=
    match rem with
    | 0 => some cur
    | k + 1 =>
      match loadOneReg r with
      | none => none
      | some zVal => goRegs k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal)
  match goRegs nreg 0 s with
  | none => s.setStatus (.Exception "permission fault")
  | some s' => s'.advancePC

/-- Shared multi-vector interleaved store (`ST2*`/`ST3*`/`ST4*`) execution given base `addr`. -/
def execStN {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  let lanes := es.lanes s.sve.vlBytes
  let pgVal := s.readPReg (pg.zeroExtend 4)
  let step : BitVec 64 := BitVec.ofNat 64 es.bytes
  let rec goReg (remR r e : Nat) (curAddr : BitVec 64) (curMem : Mem VmExt) :
      Option (Mem VmExt × BitVec 64) :=
    match remR with
    | 0 => some (curMem, curAddr)
    | k + 1 =>
      if activePredElem pgVal e es.bytes then
        if !curMem.canWrite curAddr es.bytes then
          none
        else
          let zVal := s.readZReg (zt + BitVec.ofNat 5 r)
          let elem := getZLane64 zVal e es.bits
          goReg k (r + 1) e (curAddr + step) (writeMemElem curMem es curAddr elem)
      else
        goReg k (r + 1) e (curAddr + step) curMem
  let rec goLane (remE e : Nat) (curAddr : BitVec 64) (curMem : Mem VmExt) : Option (Mem VmExt) :=
    match remE with
    | 0 => some curMem
    | k + 1 =>
      match goReg nreg 0 e curAddr curMem with
      | none => none
      | some (m', nextAddr) => goLane k (e + 1) nextAddr m'
  match goLane lanes 0 addr s.mem with
  | none => s.setStatus (.Exception "permission fault")
  | some m' => (s.setMem m').advancePC

/-- Build a `PTRUE` predicate register value with the lowest `count` lanes active. -/
def evalPtrue (es : SveElemSize) (lanes count : Nat) : BitVec 256 :=
  let rec go (rem e : Nat) (acc : BitVec 256) : BitVec 256 :=
    match rem with
    | 0 => acc
    | k + 1 => go k (e + 1) (setPredElem acc e es.bytes (e < count))
  go lanes 0 0#256

/-- Evaluate `PUNPKLO` (`high = false`) / `PUNPKHI` (`high = true`). -/
def evalPredUnpk (pnVal : BitVec 256) (high : Bool) (elements : Nat) : BitVec 256 :=
  let rec go (rem e : Nat) (acc : BitVec 256) : BitVec 256 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let srcIdx := if high then e + elements else e
      let pbit := activePredElem pnVal srcIdx 1
      go k (e + 1) (setPredElem acc e 2 pbit)
  go elements 0 0#256

/-- Evaluate `REV <Pd>.<T>, <Pn>.<T>` by reversing `sw` subwords of `psize` bits. -/
def evalPredRev (pnVal : BitVec 256) (psize sw : Nat) : BitVec 256 :=
  let rec go (rem i : Nat) (acc : BitVec 256) : BitVec 256 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let slot := getPredSlot pnVal i psize
      go k (i + 1) (putPredSlot acc ((sw - 1) - i) psize slot)
  go sw 0 0#256

/-- Evaluate `ZIP1`/`ZIP2`/`UZP1`/`UZP2`/`TRN1`/`TRN2` on predicate registers. -/
def evalPredPermute (pop : SvePermuteOp) (pnVal pmVal : BitVec 256) (psize pairs : Nat) :
    BitVec 256 :=
  let rec go (rem p : Nat) (acc : BitVec 256) : BitVec 256 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let acc' :=
        match pop with
        | .zip1 =>
          let a1 := putPredSlot acc (2 * p) psize (getPredSlot pnVal p psize)
          putPredSlot a1 (2 * p + 1) psize (getPredSlot pmVal p psize)
        | .zip2 =>
          let a1 := putPredSlot acc (2 * p) psize (getPredSlot pnVal (pairs + p) psize)
          putPredSlot a1 (2 * p + 1) psize (getPredSlot pmVal (pairs + p) psize)
        | .uzp1 =>
          let a1 := putPredSlot acc p psize (getPredSlot pnVal (2 * p) psize)
          putPredSlot a1 (pairs + p) psize (getPredSlot pmVal (2 * p) psize)
        | .uzp2 =>
          let a1 := putPredSlot acc p psize (getPredSlot pnVal (2 * p + 1) psize)
          putPredSlot a1 (pairs + p) psize (getPredSlot pmVal (2 * p + 1) psize)
        | .trn1 =>
          let a1 := putPredSlot acc (2 * p) psize (getPredSlot pnVal (2 * p) psize)
          putPredSlot a1 (2 * p + 1) psize (getPredSlot pmVal (2 * p) psize)
        | .trn2 =>
          let a1 := putPredSlot acc (2 * p) psize (getPredSlot pnVal (2 * p + 1) psize)
          putPredSlot a1 (2 * p + 1) psize (getPredSlot pmVal (2 * p + 1) psize)
      go k (p + 1) acc'
  go pairs 0 0#256

/-- Broadcast a loaded element `data` to active lanes of a `Z` register (zeroing inactive lanes). -/
def evalLd1Broadcast (pgVal : BitVec 256) (es : SveElemSize) (lanes : Nat) (data : BitVec 64) :
    BitVec 2048 :=
  let rec go (rem e : Nat) (acc : BitVec 2048) : BitVec 2048 :=
    match rem with
    | 0 => acc
    | k + 1 =>
      let acc' :=
        if activePredElem pgVal e es.bytes then
          setZLane64 acc e es.bits data
        else
          acc
      go k (e + 1) acc'
  go lanes 0 0#2048

/-! ## Group A & Group B Dispatcher (`execMemOrCtrl?`) -/

/-- Execute Group A (VL/predicate/while/FFR control) and Group B (memory) SVE/SVE2 instructions.
    Returns `some s'` for all Group A and Group B constructors, and `none` for Groups C–F. -/
def execMemOrCtrl? {OsExt VmExt : Type} [VmMeta VmExt] (op : SveInstr)
    (s : CpuState OsExt VmExt) : Option (CpuState OsExt VmExt) :=
  match op with
  -- Group A: VL, Element-Count, Predicates, While, FFR
  | .rdvl rd imm6 =>
    let len : BitVec 64 := imm6.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes
    some ((s.writeReg64 (Reg.fromZRBits rd) len).advancePC)

  | .addvl rd rn imm6 =>
    let op1 := s.readReg64 (Reg.fromSPBits rn)
    let res := op1 + imm6.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes
    some ((s.writeReg64 (Reg.fromSPBits rd) res).advancePC)

  | .addpl rd rn imm6 =>
    let op1 := s.readReg64 (Reg.fromSPBits rn)
    let res := op1 + imm6.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes
    some ((s.writeReg64 (Reg.fromSPBits rd) res).advancePC)

  | .cntElem es rd pat imm4 =>
    let count := decodePredCount pat (es.lanes s.sve.vlBytes)
    let val := BitVec.ofNat 64 (count * (imm4.toNat + 1))
    some ((s.writeReg64 (Reg.fromZRBits rd) val).advancePC)

  | .incDecScalar es mode isDec is32 rdn pat imm4 =>
    let delta := decodePredCount pat (es.lanes s.sve.vlBytes) * (imm4.toNat + 1)
    let reg := Reg.fromZRBits rdn
    let res := applyScalarIncDec mode isDec is32 (s.readReg64 reg) delta
    some ((s.writeReg64 reg res).advancePC)

  | .incDecVec es mode isDec zdn pat imm4 =>
    let lanes := es.lanes s.sve.vlBytes
    let delta := decodePredCount pat lanes * (imm4.toNat + 1)
    let res := mapZIncDec (s.readZReg zdn) es mode isDec delta lanes
    some ((s.writeZReg zdn res).advancePC)

  | .cntp es pg pn rd =>
    let lanes := es.lanes s.sve.vlBytes
    let count := countActivePredBoth (s.readPReg pg) (s.readPReg pn) lanes es.bytes
    some ((s.writeReg64 (Reg.fromZRBits rd) (BitVec.ofNat 64 count)).advancePC)

  | .incDecPScalar es mode isDec is32 pm rdn =>
    let lanes := es.lanes s.sve.vlBytes
    let count := countActivePred (s.readPReg pm) lanes es.bytes
    let reg := Reg.fromZRBits rdn
    let res := applyScalarIncDec mode isDec is32 (s.readReg64 reg) count
    some ((s.writeReg64 reg res).advancePC)

  | .incDecPVec es mode isDec pm zdn =>
    let lanes := es.lanes s.sve.vlBytes
    let count := countActivePred (s.readPReg pm) lanes es.bytes
    let res := mapZIncDec (s.readZReg zdn) es mode isDec count lanes
    some ((s.writeZReg zdn res).advancePC)

  | .ptrue es setFlags pat pd =>
    let lanes := es.lanes s.sve.vlBytes
    let count := decodePredCount pat lanes
    let res := evalPtrue es lanes count
    let s1 := if setFlags then s.setPState (predTestPState res res lanes es.bytes) else s
    some ((s1.writePReg pd res).advancePC)

  | .pfalse pd =>
    some ((s.writePReg pd 0#256).advancePC)

  | .ptest pg pn =>
    let ps := predTestPState (s.readPReg pg) (s.readPReg pn) s.sve.plBits 1
    some ((s.setPState ps).advancePC)

  | .whileCmp es wop is64 rn rm pd =>
    let lanes := es.lanes s.sve.vlBytes
    let rn64 := s.readReg64 (Reg.fromZRBits rn)
    let rm64 := s.readReg64 (Reg.fromZRBits rm)
    let res :=
      if is64 then
        evalWhileBits es wop rn64 rm64 lanes
      else
        evalWhileBits es wop (rn64.truncate 32) (rm64.truncate 32) lanes
    let ps := predTestPState s.sve.pMask res lanes es.bytes
    some (((s.setPState ps).writePReg pd res).advancePC)

  | .cterm is64 isNe rn rm =>
    let rn64 := s.readReg64 (Reg.fromZRBits rn)
    let rm64 := s.readReg64 (Reg.fromZRBits rm)
    let eq := if is64 then rn64 == rm64 else rn64.truncate 32 == rm64.truncate 32
    let term := if isNe then !eq else eq
    let ps' :=
      if term then
        { s.pstate with n := true, v := false }
      else
        { s.pstate with n := false, v := !s.pstate.c }
    some ((s.setPState ps').advancePC)

  | .predLogic lop setFlags zeroing pg pn pm pd =>
    let pgVal := s.readPReg pg
    let pnVal := s.readPReg pn
    let pmVal := s.readPReg pm
    let pdVal := s.readPReg pd
    let raw : BitVec 256 :=
      match lop with
      | .and  => pnVal &&& pmVal
      | .bic  => pnVal &&& ~~~pmVal
      | .eor  => pnVal ^^^ pmVal
      | .orr  => pnVal ||| pmVal
      | .orn  => pnVal ||| ~~~pmVal
      | .nor  => ~~~(pnVal ||| pmVal)
      | .nand => ~~~(pnVal &&& pmVal)
    let inactive := if zeroing then 0#256 else pdVal &&& ~~~pgVal
    let res := (inactive ||| (raw &&& pgVal)) &&& s.sve.pMask
    let s1 := if setFlags then s.setPState (predTestPState pgVal res s.sve.plBits 1) else s
    some ((s1.writePReg pd res).advancePC)

  | .predSel pg pn pm pd =>
    let pgVal := s.readPReg pg
    let pnVal := s.readPReg pn
    let pmVal := s.readPReg pm
    let res := ((pnVal &&& pgVal) ||| (pmVal &&& ~~~pgVal)) &&& s.sve.pMask
    some ((s.writePReg pd res).advancePC)

  | .predUnpk high pn pd =>
    let res := evalPredUnpk (s.readPReg pn) high (s.sve.plBits / 2)
    some ((s.writePReg pd res).advancePC)

  | .predRev es pn pd =>
    let psize := es.bytes
    let res := evalPredRev (s.readPReg pn) psize (s.sve.plBits / psize)
    some ((s.writePReg pd res).advancePC)

  | .predPermute es pop pn pm pd =>
    let psize := es.bytes
    let pairs := s.sve.plBits / (2 * psize)
    let res := evalPredPermute pop (s.readPReg pn) (s.readPReg pm) psize pairs
    some ((s.writePReg pd res).advancePC)

  | .pfirst pg pdn =>
    let elements := s.sve.plBits
    let pgVal := s.readPReg pg
    let pdnVal := s.readPReg pdn
    let res :=
      match findFirstActiveFrom pgVal 0 elements 1 with
      | some first => setPredElem pdnVal first 1 true
      | none => pdnVal
    let ps := predTestPState pgVal res elements 1
    some (((s.setPState ps).writePReg pdn res).advancePC)

  | .pnext es pg pdn =>
    let elements := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg pg
    let pdnVal := s.readPReg pdn
    let start :=
      match findLastActive pdnVal elements es.bytes with
      | some last => last + 1
      | none => 0
    let res :=
      if start < elements then
        match findFirstActiveFrom pgVal start (elements - start) es.bytes with
        | some idx => setPredElem 0#256 idx es.bytes true
        | none => 0#256
      else
        0#256
    let ps := predTestPState pgVal res elements es.bytes
    some (((s.setPState ps).writePReg pdn res).advancePC)

  | .predBrk before setFlags merging pg pn pd =>
    let pl := s.sve.plBits
    let pgVal := s.readPReg pg
    let pnVal := s.readPReg pn
    let pdVal := if merging then s.readPReg pd else 0#256
    let rec goBrk (i rem : Nat) (brk : Bool) (acc : BitVec 256) : BitVec 256 :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        let elem := activePredElem pnVal i 1
        if activePredElem pgVal i 1 then
          if before then
            let brk' := brk || elem
            let acc' := setPredElem acc i 1 (!brk')
            goBrk (i + 1) rem' brk' acc'
          else
            let acc' := setPredElem acc i 1 (!brk)
            let brk' := brk || elem
            goBrk (i + 1) rem' brk' acc'
        else if merging then
          goBrk (i + 1) rem' brk (setPredElem acc i 1 (activePredElem pdVal i 1))
        else
          goBrk (i + 1) rem' brk acc
    let res := goBrk 0 pl false 0#256
    let s1 := if setFlags then s.setPState (predTestPState pgVal res pl 1) else s
    some ((s1.writePReg pd res).advancePC)

  | .predBrkp before setFlags pg pn pm pd =>
    let pl := s.sve.plBits
    let pgVal := s.readPReg pg
    let pnVal := s.readPReg pn
    let pmVal := s.readPReg pm
    let initLast :=
      match findLastActive pgVal pl 1 with
      | some idx => activePredElem pnVal idx 1
      | none => false
    let rec goBrkp (i rem : Nat) (last : Bool) (acc : BitVec 256) : BitVec 256 :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        if activePredElem pgVal i 1 then
          let elem := activePredElem pmVal i 1
          if before then
            let last' := last && !elem
            let acc' := setPredElem acc i 1 last'
            goBrkp (i + 1) rem' last' acc'
          else
            let acc' := setPredElem acc i 1 last
            let last' := last && !elem
            goBrkp (i + 1) rem' last' acc'
        else
          goBrkp (i + 1) rem' last acc
    let res := goBrkp 0 pl initLast 0#256
    let s1 := if setFlags then s.setPState (predTestPState pgVal res pl 1) else s
    some ((s1.writePReg pd res).advancePC)

  | .predBrkn setFlags pg pn pdm =>
    let pl := s.sve.plBits
    let pgVal := s.readPReg pg
    let pnVal := s.readPReg pn
    let lastAct :=
      match findLastActive pgVal pl 1 with
      | some idx => activePredElem pnVal idx 1
      | none => false
    let res := if lastAct then s.readPReg pdm else 0#256
    let s1 := if setFlags then s.setPState (predTestPState s.sve.pMask res pl 1) else s
    some ((s1.writePReg pdm res).advancePC)

  | .setffr =>
    some ((s.writeFfr s.sve.pMask).advancePC)

  | .wrffr pn =>
    some ((s.writeFfr (s.readPReg pn)).advancePC)

  | .rdffr pred setFlags pd =>
    let ffrVal := s.readFfr
    match pred with
    | none =>
      some ((s.writePReg pd ffrVal).advancePC)
    | some pg =>
      let pgVal := s.readPReg pg
      let res := ffrVal &&& pgVal
      let s1 := if setFlags then s.setPState (predTestPState pgVal res s.sve.plBits 1) else s
      some ((s1.writePReg pd res).advancePC)

  -- Group B: Memory (Spill/Fill, Contiguous, Broadcast, Multi-Structure, Prefetch)
  | .ldrZ zt rn imm9 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes
      if !s.mem.canRead addr s.sve.vlBytes then
        some (s.setStatus (.Exception "permission fault"))
      else
        let zVal := readMemZ s.mem addr s.sve.vlBytes
        some ((s.writeZReg zt zVal).advancePC)

  | .strZ zt rn imm9 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes
      if !s.mem.canWrite addr s.sve.vlBytes then
        some (s.setStatus (.Exception "permission fault"))
      else
        let m' := writeMemZ s.mem addr (s.readZReg zt) s.sve.vlBytes
        some ((s.setMem m').advancePC)

  | .ldrP pt rn imm9 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes
      if !s.mem.canRead addr s.sve.plBytes then
        some (s.setStatus (.Exception "permission fault"))
      else
        let pVal := readMemP s.mem addr s.sve.plBytes
        some ((s.writePReg pt pVal).advancePC)

  | .strP pt rn imm9 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes
      if !s.mem.canWrite addr s.sve.plBytes then
        some (s.setStatus (.Exception "permission fault"))
      else
        let m' := writeMemP s.mem addr (s.readPReg pt) s.sve.plBytes
        some ((s.setMem m').advancePC)

  | .ld1Imm kind es msz signed pg rn zt imm4 =>
    match kind with
    | .firstFault | .nonFault =>
      some (s.setStatus (.Exception "unmodeled nondeterministic SVE load"))
    | .normal | .nonTemporal =>
      if rn == 31#5 && !s.spAligned then
        some (s.setStatus (.Exception "SP alignment fault"))
      else
        let lanes := es.lanes s.sve.vlBytes
        let base := s.readReg64 (Reg.fromSPBits rn)
        let addr := base + imm4.signExtend 64 * BitVec.ofNat 64 (lanes * msz.bytes)
        some (execLd1 kind es msz signed pg zt addr s)

  | .ld1Reg kind es msz signed pg rn rm zt =>
    match kind with
    | .firstFault | .nonFault =>
      some (s.setStatus (.Exception "unmodeled nondeterministic SVE load"))
    | .normal | .nonTemporal =>
      if rn == 31#5 && !s.spAligned then
        some (s.setStatus (.Exception "SP alignment fault"))
      else
        let base := s.readReg64 (Reg.fromSPBits rn)
        let offset := s.readReg64 (Reg.fromZRBits rm) <<< msz.shift
        some (execLd1 kind es msz signed pg zt (base + offset) s)

  | .st1Imm _nonTemporal es msz pg rn zt imm4 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let lanes := es.lanes s.sve.vlBytes
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm4.signExtend 64 * BitVec.ofNat 64 (lanes * msz.bytes)
      some (execSt1 es msz pg zt addr s)

  | .st1Reg _nonTemporal es msz pg rn rm zt =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let offset := s.readReg64 (Reg.fromZRBits rm) <<< msz.shift
      some (execSt1 es msz pg zt (base + offset) s)

  | .ld1r es msz signed pg rn zt imm6 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      if !anyActivePred pgVal lanes es.bytes then
        some ((s.writeZReg zt 0#2048).advancePC)
      else
        let base := s.readReg64 (Reg.fromSPBits rn)
        let addr := base + BitVec.ofNat 64 (imm6.toNat * msz.bytes)
        if !s.mem.canRead addr msz.bytes then
          some (s.setStatus (.Exception "permission fault"))
        else
          let data := readMemElem s.mem msz signed addr
          let res := evalLd1Broadcast pgVal es lanes data
          some ((s.writeZReg zt res).advancePC)

  | .ld1rqImm es pg rn zt imm4 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm4.signExtend 64 * 16#64
      some (execLd1rq es pg zt addr s)

  | .ld1rqReg es pg rn rm zt =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let offset := s.readReg64 (Reg.fromZRBits rm) <<< es.shift
      some (execLd1rq es pg zt (base + offset) s)

  | .ldNImm nreg es pg rn zt imm4 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm4.signExtend 64 * BitVec.ofNat 64 (nreg * s.sve.vlBytes)
      some (execLdN nreg es pg zt addr s)

  | .ldNReg nreg es pg rn rm zt =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let offset := s.readReg64 (Reg.fromZRBits rm) <<< es.shift
      some (execLdN nreg es pg zt (base + offset) s)

  | .stNImm nreg es pg rn zt imm4 =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let addr := base + imm4.signExtend 64 * BitVec.ofNat 64 (nreg * s.sve.vlBytes)
      some (execStN nreg es pg zt addr s)

  | .stNReg nreg es pg rn rm zt =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let base := s.readReg64 (Reg.fromSPBits rn)
      let offset := s.readReg64 (Reg.fromZRBits rm) <<< es.shift
      some (execStN nreg es pg zt (base + offset) s)

  | .ld1GatherScalarVec is64 msz signed firstFault scaled offSigned offIs64 pg rn zm zt =>
    if firstFault then
      some (s.setStatus (.Exception "unmodeled nondeterministic SVE load"))
    else if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let es : SveElemSize := if is64 then .D64 else .S32
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      let base := s.readReg64 (Reg.fromSPBits rn)
      let zmVal := s.readZReg zm
      let scale := if scaled then msz.shift else 0
      let rec goGatherSV (rem e : Nat) (acc : BitVec 2048) : Except String (BitVec 2048) :=
        match rem with
        | 0 => .ok acc
        | k + 1 =>
          if activePredElem pgVal e es.bytes then
            let rawOff : BitVec 64 := getZLane64 zmVal e es.bits
            let extOff : BitVec 64 :=
              if offIs64 then rawOff
              else if offSigned then (rawOff.truncate 32).signExtend 64
              else (rawOff.truncate 32).zeroExtend 64
            let addr := base + (extOff <<< scale)
            if !s.mem.canRead addr msz.bytes then
              .error "permission fault"
            else
              let data := readMemElem s.mem msz signed addr
              goGatherSV k (e + 1) (setZLane64 acc e es.bits data)
          else
            goGatherSV k (e + 1) (setZLane64 acc e es.bits 0#64)
      match goGatherSV lanes 0 0#2048 with
      | .error msg => some (s.setStatus (.Exception msg))
      | .ok res => some ((s.writeZReg zt res).advancePC)

  | .ld1GatherVecImm is64 msz signed firstFault pg zn zt imm5 =>
    if firstFault then
      some (s.setStatus (.Exception "unmodeled nondeterministic SVE load"))
    else
      let es : SveElemSize := if is64 then .D64 else .S32
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      let znVal := s.readZReg zn
      let immOff : BitVec 64 := BitVec.ofNat 64 (imm5.toNat * msz.bytes)
      let rec goGatherVI (rem e : Nat) (acc : BitVec 2048) : Except String (BitVec 2048) :=
        match rem with
        | 0 => .ok acc
        | k + 1 =>
          if activePredElem pgVal e es.bytes then
            let laneBase : BitVec 64 :=
              if is64 then getZLane64 znVal e 64
              else (getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64
            let addr := laneBase + immOff
            if !s.mem.canRead addr msz.bytes then
              .error "permission fault"
            else
              let data := readMemElem s.mem msz signed addr
              goGatherVI k (e + 1) (setZLane64 acc e es.bits data)
          else
            goGatherVI k (e + 1) (setZLane64 acc e es.bits 0#64)
      match goGatherVI lanes 0 0#2048 with
      | .error msg => some (s.setStatus (.Exception msg))
      | .ok res => some ((s.writeZReg zt res).advancePC)

  | .st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
    if rn == 31#5 && !s.spAligned then
      some (s.setStatus (.Exception "SP alignment fault"))
    else
      let es : SveElemSize := if is64 then .D64 else .S32
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      let base := s.readReg64 (Reg.fromSPBits rn)
      let zmVal := s.readZReg zm
      let ztVal := s.readZReg zt
      let scale := if scaled then msz.shift else 0
      let rec goScatterSV (rem e : Nat) (m : Mem VmExt) : Except String (Mem VmExt) :=
        match rem with
        | 0 => .ok m
        | k + 1 =>
          if activePredElem pgVal e es.bytes then
            let rawOff : BitVec 64 := getZLane64 zmVal e es.bits
            let extOff : BitVec 64 :=
              if offIs64 then rawOff
              else if offSigned then (rawOff.truncate 32).signExtend 64
              else (rawOff.truncate 32).zeroExtend 64
            let addr := base + (extOff <<< scale)
            if !m.canWrite addr msz.bytes then
              .error "permission fault"
            else
              let data := getZLane64 ztVal e es.bits
              goScatterSV k (e + 1) (writeMemElem m msz addr data)
          else
            goScatterSV k (e + 1) m
      match goScatterSV lanes 0 s.mem with
      | .error msg => some (s.setStatus (.Exception msg))
      | .ok m'     => some ((s.setMem m').advancePC)

  | .st1ScatterVecImm is64 msz pg zn zt imm5 =>
    let es : SveElemSize := if is64 then .D64 else .S32
    let lanes := es.lanes s.sve.vlBytes
    let pgVal := s.readPReg (pg.zeroExtend 4)
    let znVal := s.readZReg zn
    let ztVal := s.readZReg zt
    let immOff : BitVec 64 := BitVec.ofNat 64 (imm5.toNat * msz.bytes)
    let rec goScatterVI (rem e : Nat) (m : Mem VmExt) : Except String (Mem VmExt) :=
      match rem with
      | 0 => .ok m
      | k + 1 =>
        if activePredElem pgVal e es.bytes then
          let laneBase : BitVec 64 :=
            if is64 then getZLane64 znVal e 64
            else (getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64
          let addr := laneBase + immOff
          if !m.canWrite addr msz.bytes then
            .error "permission fault"
          else
            let data := getZLane64 ztVal e es.bits
            goScatterVI k (e + 1) (writeMemElem m msz addr data)
        else
          goScatterVI k (e + 1) m
    match goScatterVI lanes 0 s.mem with
    | .error msg => some (s.setStatus (.Exception msg))
    | .ok m'     => some ((s.setMem m').advancePC)

  | .prf _ =>
    some s.advancePC

  -- Groups C–F handled by sibling SVE evaluators
  | _ => none

end Sve

end Arm64
