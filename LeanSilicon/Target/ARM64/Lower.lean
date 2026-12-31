/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import Arm64.Trusted.ISA.Syntax
import LeanSilicon.LowIR.AST
import LeanSilicon.LowIR.Opt
import LeanSilicon.RegAlloc.LinearScan
import LeanSilicon.Target.ARM64.ABI
import LeanSilicon.Target.ARM64.March

/-!
  Lowers `LowIR.Func` directly into Google DeepMind `Arm64.Instr` sequences with symbolic labels
  and symbol references. Preserves DOIT-only semantics in `@[secret]` mode, zeroes caller-saved
  registers and local/spill stack frames on `@[secret]` return, and reserves `x18`.
-/

namespace LeanSilicon.Target.ARM64

open _root_.Arm64
open LeanSilicon.LowIR
open LeanSilicon.RegAlloc

/-- Machine-level ARM64 item prior to label offset resolution and `Arm64.encode`. -/
inductive ArmItem where
  | label (id : Nat)
  | instr (i : _root_.Arm64.Instr)
  | bLabel (target : Nat)
  | bCondLabel (cond : CondCode) (target : Nat)
  | cbzLabel (isNonZero : Bool) (rt : Reg) (target : Nat)
  | blSym (sym : String)
  /-- Two-instruction PC-relative address sequence: `adrp dst, sym@PAGE` + `add dst, dst, sym@PAGEOFF`. -/
  | adrpAddSym (dst : Reg) (sym : String)
  deriving Repr, Inhabited

structure LoweredArmFunc where
  name : String
  symbol : String
  exported : Bool
  weak : Bool := false
  secret : Bool
  items : Array ArmItem
  roStrings : Array (String × String)
  deriving Repr, Inhabited

private def align16 (n : Nat) : Nat := ((n + 15) / 16) * 16

private def movReg (dst src : Reg) : _root_.Arm64.Instr :=
  if dst == .sp || src == .sp then
    .addSubImm .W64 .ADD dst src 0#12 false
  else
    .logicalShift .W64 .ORR dst .xzr src .LSL 0

/-- Materialize an arbitrary 64-bit unsigned immediate into `dst` using `MOVZ`/`MOVK`. -/
private def emitImm64 (dst : Reg) (val : UInt64) : Array ArmItem := Id.run do
  if val == 0 then
    return #[.instr (.moveWide .W64 .MOVZ dst 0#16 0)]
  let c0 : Nat := (val &&& 0xFFFF).toNat
  let c1 : Nat := ((val >>> 16) &&& 0xFFFF).toNat
  let c2 : Nat := ((val >>> 32) &&& 0xFFFF).toNat
  let c3 : Nat := ((val >>> 48) &&& 0xFFFF).toNat
  let chunks : Array (Nat × Nat) := #[(c0, 0), (c1, 16), (c2, 32), (c3, 48)]
  let mut out : Array ArmItem := #[]
  let mut first := true
  for (c, hw) in chunks do
    if c != 0 then
      if first then
        out := out.push (.instr (.moveWide .W64 .MOVZ dst (BitVec.ofNat 16 c) hw))
        first := false
      else
        out := out.push (.instr (.moveWide .W64 .MOVK dst (BitVec.ofNat 16 c) hw))
  return out

private def addSubImmOrReg (isSub : Bool) (dst rn : Reg) (imm : Nat) (tmp : Reg) : Array ArmItem :=
  let op : AddSubOp := if isSub then .SUB else .ADD
  if imm == 0 then
    if dst == rn then #[] else #[.instr (movReg dst rn)]
  else if imm < 4096 then
    #[.instr (.addSubImm .W64 op dst rn (BitVec.ofNat 12 imm) false)]
  else if imm < 4096 * 4096 && imm % 4096 == 0 then
    #[.instr (.addSubImm .W64 op dst rn (BitVec.ofNat 12 (imm / 4096)) true)]
  else
    emitImm64 tmp (UInt64.ofNat imm) ++
      #[.instr (.addSubExt .W64 op dst rn tmp .UXTX 0)]

private def regBits : Reg → _root_.Arm64.VReg
  | .gpr idx => idx
  | .sp | .xzr => 31#5

private def widthToMemWidth : LowIR.Width → MemWidth
  | .w8  => .B8
  | .w16 => .H16
  | .w32 | .f32 => .W32
  | .w64 | .f64 => .X64

private def memWidthBytes : MemWidth → Nat
  | .B8  => 1
  | .H16 => 2
  | .W32 => 4
  | .X64 => 8

private def loadSimdMem (sz : SimdMemSize) (vt : _root_.Arm64.VReg) (base : Reg) (offset : Int) (tmp : Reg) : Array ArmItem :=
  let step : Nat := match sz with | .B8 => 1 | .H16 => 2 | .S32 => 4 | .D64 => 8 | .Q128 => 16
  if offset >= 0 && offset.toNat % step == 0 && offset.toNat / step < 4096 then
    #[.instr (.ldrSimd sz vt (.Offset base (BitVec.ofNat 64 offset.toNat)))]
  else if -256 <= offset && offset <= 255 then
    #[.instr (.ldrSimd sz vt (.UnscaledOffset base (BitVec.ofInt 64 offset)))]
  else if offset >= 0 then
    emitImm64 tmp (UInt64.ofNat offset.toNat) ++
      #[.instr (.addSubExt .W64 .ADD tmp base tmp .UXTX 0),
        .instr (.ldrSimd sz vt (.Offset tmp 0#64))]
  else
    emitImm64 tmp (UInt64.ofNat (-offset).toNat) ++
      #[.instr (.addSubExt .W64 .SUB tmp base tmp .UXTX 0),
        .instr (.ldrSimd sz vt (.Offset tmp 0#64))]

private def storeSimdMem (sz : SimdMemSize) (vt : _root_.Arm64.VReg) (base : Reg) (offset : Int) (tmp : Reg) : Array ArmItem :=
  let step : Nat := match sz with | .B8 => 1 | .H16 => 2 | .S32 => 4 | .D64 => 8 | .Q128 => 16
  if offset >= 0 && offset.toNat % step == 0 && offset.toNat / step < 4096 then
    #[.instr (.strSimd sz vt (.Offset base (BitVec.ofNat 64 offset.toNat)))]
  else if -256 <= offset && offset <= 255 then
    #[.instr (.strSimd sz vt (.UnscaledOffset base (BitVec.ofInt 64 offset)))]
  else if offset >= 0 then
    emitImm64 tmp (UInt64.ofNat offset.toNat) ++
      #[.instr (.addSubExt .W64 .ADD tmp base tmp .UXTX 0),
        .instr (.strSimd sz vt (.Offset tmp 0#64))]
  else
    emitImm64 tmp (UInt64.ofNat (-offset).toNat) ++
      #[.instr (.addSubExt .W64 .SUB tmp base tmp .UXTX 0),
        .instr (.strSimd sz vt (.Offset tmp 0#64))]

private def fmovD (dst src : _root_.Arm64.VReg) : _root_.Arm64.Instr :=
  .fpDataProc1 0b01#2 0b000000#6 src dst

private def loadMem (sz : MemWidth) (dst base : Reg) (offset : Int) (tmp : Reg) : Array ArmItem :=
  let w : RegWidth := match sz with | .X64 => .W64 | _ => .W32
  let step := memWidthBytes sz
  if offset >= 0 && offset.toNat % step == 0 && offset.toNat / step < 4096 then
    #[.instr (.ldr w sz false dst (.Offset base (BitVec.ofNat 64 offset.toNat)))]
  else if -256 <= offset && offset <= 255 then
    #[.instr (.ldr w sz false dst (.UnscaledOffset base (BitVec.ofInt 64 offset)))]
  else if offset >= 0 then
    emitImm64 tmp (UInt64.ofNat offset.toNat) ++
      #[.instr (.addSubExt .W64 .ADD tmp base tmp .UXTX 0),
        .instr (.ldr w sz false dst (.Offset tmp 0#64))]
  else
    emitImm64 tmp (UInt64.ofNat (-offset).toNat) ++
      #[.instr (.addSubExt .W64 .SUB tmp base tmp .UXTX 0),
        .instr (.ldr w sz false dst (.Offset tmp 0#64))]

private def storeMem (sz : MemWidth) (src base : Reg) (offset : Int) (tmp : Reg) : Array ArmItem :=
  let step := memWidthBytes sz
  if offset >= 0 && offset.toNat % step == 0 && offset.toNat / step < 4096 then
    #[.instr (.str sz src (.Offset base (BitVec.ofNat 64 offset.toNat)))]
  else if -256 <= offset && offset <= 255 then
    #[.instr (.str sz src (.UnscaledOffset base (BitVec.ofInt 64 offset)))]
  else if offset >= 0 then
    emitImm64 tmp (UInt64.ofNat offset.toNat) ++
      #[.instr (.addSubExt .W64 .ADD tmp base tmp .UXTX 0),
        .instr (.str sz src (.Offset tmp 0#64))]
  else
    emitImm64 tmp (UInt64.ofNat (-offset).toNat) ++
      #[.instr (.addSubExt .W64 .SUB tmp base tmp .UXTX 0),
        .instr (.str sz src (.Offset tmp 0#64))]

/-- Stack frame layout relative to `x29` (`fp`) and `sp`.
    `sp` points to outgoing stack args (`0..outArgBytes-1`).
    `x29 = sp + outArgBytes` points to saved `(x29, x30)` at `[x29, #0]` and `[x29, #8]`. -/
private structure ArmFrameLayout where
  outArgBytes : Nat
  calleeOffsets : Array (Reg × Nat)
  fpCalleeOffsets : Array (_root_.Arm64.VReg × Nat)
  spillBase : Nat
  fpSpillBase : Nat
  slotOffsets : Array (Nat × Nat × Nat × Bool)
  hfaParamOffsets : Array (Nat × Nat × Nat)
  hfaCallRetOffsets : Array (Nat × Nat × Nat × Nat)
  sretSaveOffset? : Option Nat := none
  structCallRetOffsets : Array (Nat × Nat × Nat) := #[]
  frameAboveFP : Nat
  totalFrame : Nat
  deriving Repr

private def maxCallStackArgs (fn : LowIR.Func) (fpVRegs : Array Bool) : Nat := Id.run do
  let mut m : Nat := 0
  let countOverflow (args : Array LowIR.VReg) (argTys : Array ValTy) : Nat := Id.run do
    let mut nInt : Nat := 0
    let mut nFp : Nat := 0
    let mut ov : Nat := 0
    for i in [0 : args.size] do
      let ty := argTys.getD i (if fpVRegs.getD args[i]! false then .f64 else .int)
      let hfa := ty.hfaCount
      if hfa > 0 then
        if nFp + hfa <= 8 then nFp := nFp + hfa else nFp := 8; ov := ov + hfa
      else if ty.isFloat then
        if nFp < 8 then nFp := nFp + 1 else ov := ov + 1
      else
        if nInt < 8 then nInt := nInt + 1 else ov := ov + 1
    return ov
  for b in fn.blocks do
    for ins in b.instrs do
      match ins with
      | .call _ _ args argTys _ =>
        let ov := countOverflow args argTys
        if ov > m then m := ov
      | .callIndirect _ _ args argTys _ =>
        let ov := countOverflow args argTys
        if ov > m then m := ov
      | _ => pure ()
  return m

private def buildFrameLayout (fn : LowIR.Func) (alloc fpAlloc : AllocResult) (fpVRegs : Array Bool) : ArmFrameLayout := Id.run do
  let maxOv := maxCallStackArgs fn fpVRegs
  let outArgBytes := if maxOv > 0 then align16 (maxOv * 8) else 0
  let mut cursor : Nat := 16 -- [x29+0]=saved x29, [x29+8]=saved x30
  let mut calleeOffsets : Array (Reg × Nat) := #[]
  for idx in alloc.usedCalleeRegs do
    calleeOffsets := calleeOffsets.push (regOfIdx idx, cursor)
    cursor := cursor + 8
  let mut fpCalleeOffsets : Array (_root_.Arm64.VReg × Nat) := #[]
  for idx in fpAlloc.usedCalleeRegs do
    fpCalleeOffsets := fpCalleeOffsets.push (fpRegOfIdx idx, cursor)
    cursor := cursor + 8
  let spillBase := cursor
  cursor := cursor + alloc.numSpills * 8
  let fpSpillBase := cursor
  cursor := cursor + fpAlloc.numSpills * 8
  let mut slotOffsets : Array (Nat × Nat × Nat × Bool) := #[]
  for slot in fn.stackSlots do
    let a := max 8 slot.align
    let sz := ((max slot.sizeBytes 8 + a - 1) / a) * a
    cursor := ((cursor + a - 1) / a) * a
    slotOffsets := slotOffsets.push (slot.id, cursor, sz, slot.secret)
    cursor := cursor + sz
  let mut hfaParamOffsets : Array (Nat × Nat × Nat) := #[]
  for i in [0 : fn.params.size] do
    let n := (fn.paramTy i).hfaCount
    if n > 0 then
      cursor := ((cursor + 7) / 8) * 8
      hfaParamOffsets := hfaParamOffsets.push (i, cursor, n)
      cursor := cursor + hfaF64Bytes n
  let mut hfaCallRetOffsets : Array (Nat × Nat × Nat × Nat) := #[]
  for b in fn.blocks do
    for ii in [0 : b.instrs.size] do
      let retHfa := match b.instrs[ii]! with
        | .call (some _) _ _ _ rt => rt.hfaCount
        | .callIndirect (some _) _ _ _ rt => rt.hfaCount
        | _ => 0
      if retHfa > 0 then
        cursor := ((cursor + 7) / 8) * 8
        hfaCallRetOffsets := hfaCallRetOffsets.push (b.id, ii, cursor, retHfa)
        cursor := cursor + hfaF64Bytes retHfa
  let mut sretSaveOffset? : Option Nat := none
  if let .cStructRet sz hfaKind _ _ _ := fn.retTy then
    if hfaKind == 0 && sz > 16 then
      cursor := ((cursor + 7) / 8) * 8
      sretSaveOffset? := some cursor
      cursor := cursor + 8
  let mut structCallRetOffsets : Array (Nat × Nat × Nat) := #[]
  for b in fn.blocks do
    for ii in [0 : b.instrs.size] do
      let structRetSz? : Option Nat := match b.instrs[ii]! with
        | .call _ _ _ _ (.cStructRet sz _ _ _ _) => some sz
        | .callIndirect _ _ _ _ (.cStructRet sz _ _ _ _) => some sz
        | _ => none
      if let some sz := structRetSz? then
        let slotSz := ((max sz 16 + 7) / 8) * 8
        cursor := ((cursor + 7) / 8) * 8
        structCallRetOffsets := structCallRetOffsets.push (b.id, ii, cursor)
        cursor := cursor + slotSz
  let frameAboveFP := align16 cursor
  let totalFrame := outArgBytes + frameAboveFP
  return { outArgBytes, calleeOffsets, fpCalleeOffsets, spillBase, fpSpillBase, slotOffsets,
           hfaParamOffsets, hfaCallRetOffsets, sretSaveOffset?, structCallRetOffsets,
           frameAboveFP, totalFrame }

private def hfaParamOffsetOf (fl : ArmFrameLayout) (paramIdx : Nat) : Nat :=
  match fl.hfaParamOffsets.find? (·.1 == paramIdx) with
  | some (_, off, _) => off
  | none => fl.spillBase

private def hfaCallRetOffsetOf (fl : ArmFrameLayout) (bid ii : Nat) : Nat :=
  match fl.hfaCallRetOffsets.find? (fun e => e.1 == bid && e.2.1 == ii) with
  | some (_, _, off, _) => off
  | none => fl.spillBase

private def structCallRetOffsetOf (fl : ArmFrameLayout) (bid ii : Nat) : Nat :=
  match fl.structCallRetOffsets.find? (fun e => e.1 == bid && e.2.1 == ii) with
  | some (_, _, off) => off
  | none => fl.spillBase

private def spillOffsetOf (fl : ArmFrameLayout) (slot : Nat) : Int :=
  Int.ofNat (fl.spillBase + slot * 8)

private def fpSpillOffsetOf (fl : ArmFrameLayout) (slot : Nat) : Int :=
  Int.ofNat (fl.fpSpillBase + slot * 8)

private def stackSlotOffsetOf (fl : ArmFrameLayout) (id : Nat) : Int :=
  match fl.slotOffsets.find? (·.1 == id) with
  | some (_, off, _, _) => Int.ofNat off
  | none => Int.ofNat fl.spillBase

private def loadLoc (fl : ArmFrameLayout) (dst : Reg) (loc : Loc) : Array ArmItem :=
  match loc with
  | .reg idx =>
    let r := regOfIdx idx
    if r == dst then #[] else #[.instr (movReg dst r)]
  | .spill s => loadMem .X64 dst .fp (spillOffsetOf fl s) scratch3

private def storeLoc (fl : ArmFrameLayout) (loc : Loc) (src : Reg) : Array ArmItem :=
  match loc with
  | .reg idx =>
    let r := regOfIdx idx
    if r == src then #[] else #[.instr (movReg r src)]
  | .spill s => storeMem .X64 src .fp (spillOffsetOf fl s) scratch3

private def loadFpLoc (fl : ArmFrameLayout) (dst : _root_.Arm64.VReg) (loc : Loc) : Array ArmItem :=
  match loc with
  | .reg idx =>
    let r := fpRegOfIdx idx
    if r == dst then #[] else #[.instr (fmovD dst r)]
  | .spill s => loadSimdMem .D64 dst .fp (fpSpillOffsetOf fl s) scratch3

private def storeFpLoc (fl : ArmFrameLayout) (loc : Loc) (src : _root_.Arm64.VReg) : Array ArmItem :=
  match loc with
  | .reg idx =>
    let r := fpRegOfIdx idx
    if r == src then #[] else #[.instr (fmovD r src)]
  | .spill s => storeSimdMem .D64 src .fp (fpSpillOffsetOf fl s) scratch3

private inductive MoveLoc where
  | gpr (r : Reg)
  | memFP (off : Int)
  | memSP (off : Int)
  deriving DecidableEq, Repr, Inhabited

private def emitParallelMoves (moves : Array (MoveLoc × MoveLoc)) : Array ArmItem := Id.run do
  let mut pending := moves.filter fun (s, d) => s != d
  let mut out : Array ArmItem := #[]
  let loadML (dst : Reg) (m : MoveLoc) : Array ArmItem :=
    match m with
    | .gpr r => if r == dst then #[] else #[.instr (movReg dst r)]
    | .memFP off => loadMem .X64 dst .fp off scratch3
    | .memSP off => loadMem .X64 dst .sp off scratch3
  let storeML (m : MoveLoc) (src : Reg) : Array ArmItem :=
    match m with
    | .gpr r => if r == src then #[] else #[.instr (movReg r src)]
    | .memFP off => storeMem .X64 src .fp off scratch3
    | .memSP off => storeMem .X64 src .sp off scratch3

  let bound := pending.size * 2 + 4
  for _ in [0 : bound] do
    if pending.isEmpty then break
    let mut readyIdx : Option Nat := none
    for i in [0 : pending.size] do
      let (_, dst) := pending[i]!
      if !pending.any (fun (s, _) => s == dst) then
        readyIdx := some i
        break
    match readyIdx with
    | some idx =>
      let (src, dst) := pending[idx]!
      pending := pending.eraseIdx! idx
      match src, dst with
      | .gpr sr, .gpr dr => out := out.push (.instr (movReg dr sr))
      | _, _ =>
        out := out ++ loadML scratch0 src ++ storeML dst scratch0
    | none =>
      let (src, dst) := pending[0]!
      out := out ++ loadML scratch2 src
      pending := pending.set! 0 (.gpr scratch2, dst)
  return out

private def locToMoveLoc (fl : ArmFrameLayout) : Loc → MoveLoc
  | .reg idx => .gpr (regOfIdx idx)
  | .spill s => .memFP (spillOffsetOf fl s)

private inductive FpMoveLoc where
  | vreg (r : _root_.Arm64.VReg)
  | memFP (off : Int)
  | memSP (off : Int)
  deriving DecidableEq, Repr, Inhabited

private def fpLocToMoveLoc (fl : ArmFrameLayout) : Loc → FpMoveLoc
  | .reg idx => .vreg (fpRegOfIdx idx)
  | .spill s => .memFP (fpSpillOffsetOf fl s)

private def emitFpParallelMoves (moves : Array (FpMoveLoc × FpMoveLoc)) : Array ArmItem := Id.run do
  let mut pending := moves.filter fun (s, d) => s != d
  let mut out : Array ArmItem := #[]
  let loadML (dst : _root_.Arm64.VReg) (m : FpMoveLoc) : Array ArmItem :=
    match m with
    | .vreg r => if r == dst then #[] else #[.instr (fmovD dst r)]
    | .memFP off => loadSimdMem .D64 dst .fp off scratch3
    | .memSP off => loadSimdMem .D64 dst .sp off scratch3
  let storeML (m : FpMoveLoc) (src : _root_.Arm64.VReg) : Array ArmItem :=
    match m with
    | .vreg r => if r == src then #[] else #[.instr (fmovD r src)]
    | .memFP off => storeSimdMem .D64 src .fp off scratch3
    | .memSP off => storeSimdMem .D64 src .sp off scratch3

  let bound := pending.size * 2 + 4
  for _ in [0 : bound] do
    if pending.isEmpty then break
    let mut readyIdx : Option Nat := none
    for i in [0 : pending.size] do
      let (_, dst) := pending[i]!
      if !pending.any (fun (s, _) => s == dst) then
        readyIdx := some i
        break
    match readyIdx with
    | some idx =>
      let (src, dst) := pending[idx]!
      pending := pending.eraseIdx! idx
      match src, dst with
      | .vreg sr, .vreg dr => out := out.push (.instr (fmovD dr sr))
      | _, _ =>
        out := out ++ loadML fpScratch0 src ++ storeML dst fpScratch0
    | none =>
      let (src, dst) := pending[0]!
      out := out ++ loadML fpScratch2 src
      pending := pending.set! 0 (.vreg fpScratch2, dst)
  return out

private def emitBinOp (op : BinOp) (dst lhs rhs : Reg) : Array ArmItem :=
  let cmpSet (invCond : CondCode) : Array ArmItem := #[
    .instr (.addSubShift .W64 .SUBS .xzr lhs rhs .LSL 0),
    .instr (.condSelect .W64 .CSINC dst .xzr .xzr invCond)
  ]
  match op with
  | .add  => #[.instr (.addSubShift .W64 .ADD dst lhs rhs .LSL 0)]
  | .sub  => #[.instr (.addSubShift .W64 .SUB dst lhs rhs .LSL 0)]
  | .mul  => #[.instr (.dataProc3 .W64 .MADD dst lhs rhs .xzr)]
  | .udiv => #[.instr (.dataProc2 .W64 .UDIV dst lhs rhs)]
  | .sdiv => #[.instr (.dataProc2 .W64 .SDIV dst lhs rhs)]
  | .urem => #[
      .instr (.dataProc2 .W64 .UDIV scratch2 lhs rhs),
      .instr (.dataProc3 .W64 .MSUB dst scratch2 rhs lhs)
    ]
  | .srem => #[
      .instr (.dataProc2 .W64 .SDIV scratch2 lhs rhs),
      .instr (.dataProc3 .W64 .MSUB dst scratch2 rhs lhs)
    ]
  | .and  => #[.instr (.logicalShift .W64 .AND dst lhs rhs .LSL 0)]
  | .or   => #[.instr (.logicalShift .W64 .ORR dst lhs rhs .LSL 0)]
  | .xor  => #[.instr (.logicalShift .W64 .EOR dst lhs rhs .LSL 0)]
  | .shl  => #[.instr (.dataProc2 .W64 .LSLV dst lhs rhs)]
  | .lshr => #[.instr (.dataProc2 .W64 .LSRV dst lhs rhs)]
  | .ashr => #[.instr (.dataProc2 .W64 .ASRV dst lhs rhs)]
  | .eq   => cmpSet .NE
  | .ne   => cmpSet .EQ
  | .ult  => cmpSet .CS
  | .ule  => cmpSet .HI
  | .ugt  => cmpSet .LS
  | .uge  => cmpSet .CC
  | .slt  => cmpSet .GE
  | .sle  => cmpSet .GT
  | .sgt  => cmpSet .LE
  | .sge  => cmpSet .LT
  | _     => #[]

private def emitUnOp (op : UnOp) (dst src : Reg) : Array ArmItem :=
  match op with
  | .not => #[.instr (.logicalShift .W64 .ORN dst .xzr src .LSL 0)]
  | .neg => #[.instr (.addSubShift .W64 .SUB dst .xzr src .LSL 0)]
  | .trunc .w8  | .zext .w8  => #[.instr (.bitfield .W64 .UBFM dst src 0 7)]
  | .trunc .w16 | .zext .w16 => #[.instr (.bitfield .W64 .UBFM dst src 0 15)]
  | .trunc .w32 | .zext .w32 | .trunc .f32 | .zext .f32 =>
    #[.instr (.logicalShift .W32 .ORR dst .xzr src .LSL 0)]
  | .trunc .w64 | .zext .w64 | .trunc .f64 | .zext .f64 =>
    if dst == src then #[] else #[.instr (movReg dst src)]
  | .sext .w8  => #[.instr (.bitfield .W64 .SBFM dst src 0 7)]
  | .sext .w16 => #[.instr (.bitfield .W64 .SBFM dst src 0 15)]
  | .sext .w32 | .sext .f32 => #[.instr (.bitfield .W64 .SBFM dst src 0 31)]
  | .sext .w64 | .sext .f64 => if dst == src then #[] else #[.instr (movReg dst src)]
  | .bswap16 => #[
      .instr (.dataProc1 .W32 .REV16 dst src),
      .instr (.bitfield .W64 .UBFM dst dst 0 15)
    ]
  | .bswap32 => #[.instr (.dataProc1 .W32 .REV dst src)]
  | .bswap64 => #[.instr (.dataProc1 .W64 .REV dst src)]
  | _ => #[]

private def emitMemZero (baseReg : Reg) (sizeBytes : Nat) (baseOff : Int := 0) : Array ArmItem := Id.run do
  let mut out : Array ArmItem := #[]
  let nWords := sizeBytes / 8
  for i in [:nWords] do
    out := out ++ storeMem .X64 .xzr baseReg (baseOff + Int.ofNat (i * 8)) scratch3
  let remStart := nWords * 8
  for off in [remStart : sizeBytes] do
    out := out ++ storeMem .B8 .xzr baseReg (baseOff + Int.ofNat off) scratch3
  return out

private def emitEpilogue (fn : LowIR.Func) (fl : ArmFrameLayout)
    (retVal : Option LowIR.VReg) (alloc fpAlloc : AllocResult) (fpVRegs : Array Bool) : Array ArmItem := Id.run do
  let mut out : Array ArmItem := #[]
  if let some rv := retVal then
    match fn.retTy with
    | .cStructRet sz hfaKind hfaCount _ _ =>
      out := out ++ loadLoc fl scratch0 (alloc.locOf rv)
      if hfaKind == 2 then
        for k in [0 : min hfaCount hfaReturnRegs.size] do
          out := out ++ loadSimdMem .D64 hfaReturnRegs[k]! scratch0 (Int.ofNat (k * 8)) scratch3
      else if hfaKind == 1 then
        for k in [0 : min hfaCount hfaReturnRegs.size] do
          out := out ++ loadSimdMem .S32 hfaReturnRegs[k]! scratch0 (Int.ofNat (k * 4)) scratch3
      else if sz <= 8 then
        out := out ++ loadMem .X64 .x0 scratch0 0 scratch3
      else if sz <= 16 then
        out := out ++ loadMem .X64 .x0 scratch0 0 scratch3
        out := out ++ loadMem .X64 .x1 scratch0 8 scratch3
      else
        let sretOff := fl.sretSaveOffset?.getD fl.spillBase
        out := out ++ loadMem .X64 scratch1 .fp (Int.ofNat sretOff) scratch3
        let mut off : Nat := 0
        while off + 8 <= sz do
          out := out ++ loadMem .X64 scratch2 scratch0 (Int.ofNat off) scratch3
          out := out ++ storeMem .X64 scratch2 scratch1 (Int.ofNat off) scratch3
          off := off + 8
        if off + 4 <= sz then
          out := out ++ loadMem .W32 scratch2 scratch0 (Int.ofNat off) scratch3
          out := out ++ storeMem .W32 scratch2 scratch1 (Int.ofNat off) scratch3
          off := off + 4
        if off + 2 <= sz then
          out := out ++ loadMem .H16 scratch2 scratch0 (Int.ofNat off) scratch3
          out := out ++ storeMem .H16 scratch2 scratch1 (Int.ofNat off) scratch3
          off := off + 2
        if off < sz then
          out := out ++ loadMem .B8 scratch2 scratch0 (Int.ofNat off) scratch3
          out := out ++ storeMem .B8 scratch2 scratch1 (Int.ofNat off) scratch3
    | _ =>
      let retHfa := fn.retTy.hfaCount
      if retHfa > 0 then
        out := out ++ loadLoc fl scratch0 (alloc.locOf rv)
        for k in [0 : min retHfa hfaReturnRegs.size] do
          out := out ++ loadSimdMem .D64 hfaReturnRegs[k]! scratch0 (Int.ofNat (k * 8)) scratch3
      else if fn.retTy.isFloat || fpVRegs.getD rv false then
        out := out ++ loadFpLoc fl 0#5 (fpAlloc.locOf rv)
      else
        out := out ++ loadLoc fl .x0 (alloc.locOf rv)
  if fn.secret then
    -- Zero any outgoing stack-argument area `[sp .. sp + outArgBytes)` if present
    let outWords := fl.outArgBytes / 8
    for i in [:outWords] do
      out := out ++ storeMem .X64 .xzr .sp (Int.ofNat (i * 8)) scratch3
    -- Zero every spill slot and local stack slot in `[x29 + spillBase .. x29 + frameAboveFP)`
    let wipeWords := (fl.frameAboveFP - fl.spillBase) / 8
    for i in [:wipeWords] do
      let off := fl.spillBase + i * 8
      out := out ++ storeMem .X64 .xzr .fp (Int.ofNat off) scratch3
    -- Zero `x0` as well on void secret returns so no secret intermediate leaks in `x0`
    if retVal.isNone then
      out := out.push (.instr (.moveWide .W64 .MOVZ .x0 0#16 0))
    -- Zero all caller-saved registers except return register `x0` (and never `x18`)
    for r in secretClobberRegs do
      out := out.push (.instr (.moveWide .W64 .MOVZ r 0#16 0))
  for (r, off) in fl.calleeOffsets do
    out := out ++ loadMem .X64 r .fp (Int.ofNat off) scratch3
    if fn.secret then
      out := out ++ storeMem .X64 .xzr .fp (Int.ofNat off) scratch3
  for (vr, off) in fl.fpCalleeOffsets do
    out := out ++ loadSimdMem .D64 vr .fp (Int.ofNat off) scratch3
    if fn.secret then
      out := out ++ storeMem .X64 .xzr .fp (Int.ofNat off) scratch3
  if fl.outArgBytes < 512 && fl.outArgBytes % 8 == 0 then
    out := out.push (.instr (.ldp .W64 false .fp .lr (.Offset .sp (BitVec.ofNat 64 fl.outArgBytes))))
  else
    out := out ++ loadMem .X64 .lr .fp 8 scratch3 ++ loadMem .X64 .fp .fp 0 scratch3
  out := out ++ addSubImmOrReg false .sp .sp fl.totalFrame scratch3
  if fn.secret && fl.totalFrame >= 4096 && !(fl.totalFrame < 4096 * 4096 && fl.totalFrame % 4096 == 0) then
    out := out.push (.instr (.moveWide .W64 .MOVZ scratch3 0#16 0))
  out := out.push (.instr (.ret .lr))
  return out

private def armCmpCond? : BinOp → Option CondCode
  | .eq  => some .EQ
  | .ne  => some .NE
  | .ult => some .CC
  | .ule => some .LS
  | .ugt => some .HI
  | .uge => some .CS
  | .slt => some .LT
  | .sle => some .LE
  | .sgt => some .GT
  | .sge => some .GE
  | _    => none

private def invertArmCond : CondCode → CondCode
  | .EQ => .NE | .NE => .EQ
  | .CS => .CC | .CC => .CS
  | .MI => .PL | .PL => .MI
  | .VS => .VC | .VC => .VS
  | .HI => .LS | .LS => .HI
  | .GE => .LT | .LT => .GE
  | .GT => .LE | .LE => .GT
  | c   => c

private def computeArmUseCounts (fn : LowIR.Func) : Array Nat := Id.run do
  let mut maxV : Nat := 0
  for p in fn.params do maxV := max maxV p
  for b in fn.blocks do
    for bp in b.params do maxV := max maxV bp
    for ins in b.instrs do
      if let some d := ins.defReg? then maxV := max maxV d
      for u in ins.useRegs do maxV := max maxV u
    for u in b.term.useRegs do maxV := max maxV u
  let mut cnt : Array Nat := Array.replicate (maxV + 1) 0
  for b in fn.blocks do
    for ins in b.instrs do
      for u in ins.useRegs do
        if u < cnt.size then cnt := cnt.set! u (cnt[u]! + 1)
    for u in b.term.useRegs do
      if u < cnt.size then cnt := cnt.set! u (cnt[u]! + 1)
  return cnt

/-- Lower a `LowIR.Func` to ARM64 `LoweredArmFunc` using DeepMind `Arm64.Instr`.
    `arch` only affects the 32-bit atomics (`rmw32Instrs`). -/
def lowerArmFunc (fn : LowIR.Func) (arch : ArmArch := .lse) : LoweredArmFunc := Id.run do
  let fn := LowIR.Opt.optFunc fn
  let fastOpt := !fn.secret
  let useCounts := if fastOpt then computeArmUseCounts fn else #[]
  let fpVRegs := fn.computeFpVRegs
  let isFp (v : LowIR.VReg) : Bool := fpVRegs.getD v false
  let (alloc, fpAlloc) := linearScanSplit arm64PoolConfig arm64FpPoolConfig fn fpVRegs
  let fl := buildFrameLayout fn alloc fpAlloc fpVRegs
  let mut out : Array ArmItem := #[]
  let mut roStrings : Array (String × String) := #[]
  let mut strCounter : Nat := 0
  let mut nextSynthLabel : Nat := 100000

  let gprOrLoad (v : LowIR.VReg) (tmp : Reg) : Reg × Array ArmItem :=
    match alloc.locOf v with
    | .reg idx => (regOfIdx idx, #[])
    | .spill s => (tmp, loadMem .X64 tmp .fp (spillOffsetOf fl s) scratch3)

  let blockParamsOf (bid : BlockId) : Array LowIR.VReg :=
    match fn.blocks.find? (·.id == bid) with
    | some b => b.params
    | none => #[]

  -- Prologue: allocate frame, save (x29, x30), set x29, save callee-saved regs
  out := out ++ addSubImmOrReg true .sp .sp fl.totalFrame scratch3
  if fl.outArgBytes < 512 && fl.outArgBytes % 8 == 0 then
    out := out.push (.instr (.stp .W64 .fp .lr (.Offset .sp (BitVec.ofNat 64 fl.outArgBytes))))
  else
    out := out ++ addSubImmOrReg false scratch2 .sp fl.outArgBytes scratch3
      ++ storeMem .X64 .fp scratch2 0 scratch3
      ++ storeMem .X64 .lr scratch2 8 scratch3
  out := out ++ addSubImmOrReg false .fp .sp fl.outArgBytes scratch3
  if let some sretOff := fl.sretSaveOffset? then
    out := out ++ storeMem .X64 .x8 .fp (Int.ofNat sretOff) scratch3
  for (r, off) in fl.calleeOffsets do
    out := out ++ storeMem .X64 r .fp (Int.ofNat off) scratch3
  for (vr, off) in fl.fpCalleeOffsets do
    out := out ++ storeSimdMem .D64 vr .fp (Int.ofNat off) scratch3

  -- Move incoming ABI parameters into their allocated locations (separate int & FP arg counters + AAPCS64 HFA)
  let mut paramMoves : Array (MoveLoc × MoveLoc) := #[]
  let mut fpParamMoves : Array (FpMoveLoc × FpMoveLoc) := #[]
  let mut hfaPtrInits : Array (LowIR.VReg × Nat) := #[]
  let mut intIdx : Nat := 0
  let mut fpIdx : Nat := 0
  let mut stackIdx : Nat := 0
  for i in [0 : fn.params.size] do
    let v := fn.params[i]!
    let ty := fn.paramTy i
    let hfa := ty.hfaCount
    if hfa > 0 then
      let off := hfaParamOffsetOf fl i
      if fpIdx + hfa <= fpArgRegs.size then
        for k in [0 : hfa] do
          out := out ++ storeSimdMem .D64 fpArgRegs[fpIdx + k]! .fp (Int.ofNat (off + k * 8)) scratch3
        fpIdx := fpIdx + hfa
      else
        fpIdx := fpArgRegs.size
        for k in [0 : hfa] do
          out := out ++ loadSimdMem .D64 fpScratch0 .fp (Int.ofNat (fl.frameAboveFP + (stackIdx + k) * 8)) scratch3
          out := out ++ storeSimdMem .D64 fpScratch0 .fp (Int.ofNat (off + k * 8)) scratch3
        stackIdx := stackIdx + hfa
      hfaPtrInits := hfaPtrInits.push (v, off)
    else if ty.isFloat then
      let dst := fpLocToMoveLoc fl (fpAlloc.locOf v)
      let src : FpMoveLoc :=
        if h : fpIdx < fpArgRegs.size then .vreg fpArgRegs[fpIdx]
        else .memFP (Int.ofNat (fl.frameAboveFP + stackIdx * 8))
      if fpIdx < fpArgRegs.size then fpIdx := fpIdx + 1 else stackIdx := stackIdx + 1
      fpParamMoves := fpParamMoves.push (src, dst)
    else
      let dst := locToMoveLoc fl (alloc.locOf v)
      let src : MoveLoc :=
        if h : intIdx < argRegs.size then .gpr argRegs[intIdx]
        else .memFP (Int.ofNat (fl.frameAboveFP + stackIdx * 8))
      if intIdx < argRegs.size then intIdx := intIdx + 1 else stackIdx := stackIdx + 1
      paramMoves := paramMoves.push (src, dst)
  out := out ++ emitParallelMoves paramMoves
  out := out ++ emitFpParallelMoves fpParamMoves
  for (v, off) in hfaPtrInits do
    out := out ++ addSubImmOrReg false scratch0 .fp off scratch3
      ++ storeLoc fl (alloc.locOf v) scratch0

  -- Lower each basic block in order
  for bi in [0 : fn.blocks.size] do
    let blk := fn.blocks[bi]!
    let nextBlockId? := fn.blocks[bi + 1]?.map (·.id)
    out := out.push (.label blk.id)

    let mut fusedCmp? : Option (CondCode × LowIR.VReg × LowIR.VReg) := none
    let mut insLimit := blk.instrs.size
    if fastOpt && blk.instrs.size > 0 then
      if let .br cond _ _ _ _ _ := blk.term then
        if useCounts.getD cond 0 == 1 then
          if let .bin d op lhs rhs := blk.instrs[blk.instrs.size - 1]! then
            if d == cond then
              if let some cc := armCmpCond? op then
                fusedCmp? := some (cc, lhs, rhs)
                insLimit := blk.instrs.size - 1

    let mut blkConsts : Std.HashMap LowIR.VReg UInt64 := {}
    for ii in [0 : insLimit] do
      let ins := blk.instrs[ii]!
      match ins with
      | .const dst val =>
        if fastOpt then blkConsts := blkConsts.insert dst val
        match alloc.locOf dst with
        | .reg idx => out := out ++ emitImm64 (regOfIdx idx) val
        | .spill s => out := out ++ emitImm64 scratch0 val ++ storeMem .X64 scratch0 .fp (spillOffsetOf fl s) scratch3
      | .fconst dst bits isF32 =>
        let raw := if isF32 then bits &&& 0xFFFFFFFF else bits
        out := out ++ emitImm64 scratch0 raw
        let dVReg := match fpAlloc.locOf dst with | .reg idx => fpRegOfIdx idx | .spill _ => fpScratch0
        if isF32 then
          out := out.push (.instr (.fmovGprVec false 0b00#2 0b00#2 0b111#3 (regBits scratch0) dVReg))
        else
          out := out.push (.instr (.fmovGprVec true 0b01#2 0b00#2 0b111#3 (regBits scratch0) dVReg))
        if let .spill s := fpAlloc.locOf dst then
          out := out ++ storeSimdMem .D64 dVReg .fp (fpSpillOffsetOf fl s) scratch3
      | .copy dst src =>
        if fastOpt then blkConsts := blkConsts.erase dst
        if isFp dst || isFp src then
          out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src) ++ storeFpLoc fl (fpAlloc.locOf dst) fpScratch0
        else if fastOpt then
          let (sReg, ldS) := gprOrLoad src scratch0
          out := out ++ ldS ++ storeLoc fl (alloc.locOf dst) sReg
        else
          out := out ++ loadLoc fl scratch0 (alloc.locOf src) ++ storeLoc fl (alloc.locOf dst) scratch0
      | .bin dst op lhs rhs =>
        if fastOpt then blkConsts := blkConsts.erase dst
        if op.isFloatOp then
          out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf lhs)
          out := out ++ loadFpLoc fl fpScratch1 (fpAlloc.locOf rhs)
          let emitFpArith (ftype : BitVec 2) (opc : BitVec 4) : Array ArmItem := Id.run do
            let dVReg := match fpAlloc.locOf dst with | .reg idx => fpRegOfIdx idx | .spill _ => fpScratch0
            let mut acc : Array ArmItem := #[.instr (.fpDataProc2 ftype fpScratch1 opc fpScratch0 dVReg)]
            if let .spill s := fpAlloc.locOf dst then
              acc := acc ++ storeSimdMem .D64 dVReg .fp (fpSpillOffsetOf fl s) scratch3
            return acc
          let emitFpCmp (ftype : BitVec 2) (invCond : CondCode) : Array ArmItem := Id.run do
            let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
            let mut acc : Array ArmItem := #[
              .instr (.fpCompare ftype fpScratch1 0b00#2 fpScratch0 0b00000#5),
              .instr (.condSelect .W64 .CSINC dReg .xzr .xzr invCond)
            ]
            if let .spill s := alloc.locOf dst then
              acc := acc ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
            return acc
          match op with
          | .fmul64 => out := out ++ emitFpArith 0b01#2 0x0#4
          | .fdiv64 => out := out ++ emitFpArith 0b01#2 0x1#4
          | .fadd64 => out := out ++ emitFpArith 0b01#2 0x2#4
          | .fsub64 => out := out ++ emitFpArith 0b01#2 0x3#4
          | .fmul32 => out := out ++ emitFpArith 0b00#2 0x0#4
          | .fdiv32 => out := out ++ emitFpArith 0b00#2 0x1#4
          | .fadd32 => out := out ++ emitFpArith 0b00#2 0x2#4
          | .fsub32 => out := out ++ emitFpArith 0b00#2 0x3#4
          -- IEEE-754 after FCMP (NaN => N=0,Z=0,C=1,V=1):
          -- EQ (inv NE), NE (inv EQ), MI/lt (inv PL), LS/le (inv HI), GT (inv LE), GE (inv LT)
          | .feq64 => out := out ++ emitFpCmp 0b01#2 .NE
          | .fne64 => out := out ++ emitFpCmp 0b01#2 .EQ
          | .flt64 => out := out ++ emitFpCmp 0b01#2 .PL
          | .fle64 => out := out ++ emitFpCmp 0b01#2 .HI
          | .fgt64 => out := out ++ emitFpCmp 0b01#2 .LE
          | .fge64 => out := out ++ emitFpCmp 0b01#2 .LT
          | .feq32 => out := out ++ emitFpCmp 0b00#2 .NE
          | .fne32 => out := out ++ emitFpCmp 0b00#2 .EQ
          | .flt32 => out := out ++ emitFpCmp 0b00#2 .PL
          | .fle32 => out := out ++ emitFpCmp 0b00#2 .HI
          | .fgt32 => out := out ++ emitFpCmp 0b00#2 .LE
          | .fge32 => out := out ++ emitFpCmp 0b00#2 .LT
          | _ => pure ()
        else if fastOpt then
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
          let (lReg, ldL) := gprOrLoad lhs scratch0
          let handledImm : Bool ←
            match op, blkConsts[rhs]? with
            | .add, some cv =>
              if cv.toNat < 4096 then
                out := out ++ ldL ++ #[.instr (.addSubImm .W64 .ADD dReg lReg (BitVec.ofNat 12 cv.toNat) false)]
                pure true
              else pure false
            | .sub, some cv =>
              if cv.toNat < 4096 then
                out := out ++ ldL ++ #[.instr (.addSubImm .W64 .SUB dReg lReg (BitVec.ofNat 12 cv.toNat) false)]
                pure true
              else pure false
            | .shl, some cv =>
              let s := cv.toNat &&& 63
              if s == 0 then
                out := out ++ ldL ++ (if dReg == lReg then #[] else #[.instr (movReg dReg lReg)])
              else
                out := out ++ ldL ++ #[.instr (.bitfield .W64 .UBFM dReg lReg (64 - s) (63 - s))]
              pure true
            | .lshr, some cv =>
              let s := cv.toNat &&& 63
              if s == 0 then
                out := out ++ ldL ++ (if dReg == lReg then #[] else #[.instr (movReg dReg lReg)])
              else
                out := out ++ ldL ++ #[.instr (.bitfield .W64 .UBFM dReg lReg s 63)]
              pure true
            | .ashr, some cv =>
              let s := cv.toNat &&& 63
              if s == 0 then
                out := out ++ ldL ++ (if dReg == lReg then #[] else #[.instr (movReg dReg lReg)])
              else
                out := out ++ ldL ++ #[.instr (.bitfield .W64 .SBFM dReg lReg s 63)]
              pure true
            | _, _ => pure false
          if !handledImm then
            let (rReg, ldR) := gprOrLoad rhs scratch1
            out := out ++ ldL ++ ldR ++ emitBinOp op dReg lReg rReg
          if let .spill s := alloc.locOf dst then
            out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
        else
          out := out ++ loadLoc fl scratch0 (alloc.locOf lhs)
          out := out ++ loadLoc fl scratch1 (alloc.locOf rhs)
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
          out := out ++ emitBinOp op dReg scratch0 scratch1
          if let .spill s := alloc.locOf dst then
            out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .un dst op src =>
        if fastOpt then blkConsts := blkConsts.erase dst
        if op.srcIsFloat || op.dstIsFloat then
          let storeFpDst (dVReg : _root_.Arm64.VReg) : Array ArmItem :=
            match fpAlloc.locOf dst with
            | .spill s => storeSimdMem .D64 dVReg .fp (fpSpillOffsetOf fl s) scratch3
            | .reg _ => #[]
          let storeIntDst (dReg : Reg) : Array ArmItem :=
            match alloc.locOf dst with
            | .spill s => storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
            | .reg _ => #[]
          let dVReg := match fpAlloc.locOf dst with | .reg idx => fpRegOfIdx idx | .spill _ => fpScratch0
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
          match op with
          | .fabs64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b01#2 0b000001#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .fneg64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b01#2 0b000010#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .fsqrt64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b01#2 0b000011#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .fabs32 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b00#2 0b000001#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .fneg32 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b00#2 0b000010#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .fsqrt32 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b00#2 0b000011#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .f64ToF32 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b01#2 0b000100#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .f32ToF64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fpDataProc1 0b00#2 0b000101#6 fpScratch0 dVReg)] ++ storeFpDst dVReg
          | .i64ToF64 =>
            out := out ++ loadLoc fl scratch0 (alloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b01#2 0b00#2 0b010#3 (regBits scratch0) dVReg)] ++ storeFpDst dVReg
          | .u64ToF64 =>
            out := out ++ loadLoc fl scratch0 (alloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b01#2 0b00#2 0b011#3 (regBits scratch0) dVReg)] ++ storeFpDst dVReg
          | .i64ToF32 =>
            out := out ++ loadLoc fl scratch0 (alloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b00#2 0b00#2 0b010#3 (regBits scratch0) dVReg)] ++ storeFpDst dVReg
          | .u64ToF32 =>
            out := out ++ loadLoc fl scratch0 (alloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b00#2 0b00#2 0b011#3 (regBits scratch0) dVReg)] ++ storeFpDst dVReg
          | .f64ToI64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b01#2 0b11#2 0b000#3 fpScratch0 (regBits dReg))] ++ storeIntDst dReg
          | .f64ToU64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b01#2 0b11#2 0b001#3 fpScratch0 (regBits dReg))] ++ storeIntDst dReg
          | .f32ToI64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b00#2 0b11#2 0b000#3 fpScratch0 (regBits dReg))] ++ storeIntDst dReg
          | .f32ToU64 =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b00#2 0b11#2 0b001#3 fpScratch0 (regBits dReg))] ++ storeIntDst dReg
          | .bitsToF64 =>
            out := out ++ loadLoc fl scratch0 (alloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b01#2 0b00#2 0b111#3 (regBits scratch0) dVReg)] ++ storeFpDst dVReg
          | .bitsToF32 =>
            out := out ++ loadLoc fl scratch0 (alloc.locOf src)
              ++ #[.instr (.fmovGprVec false 0b00#2 0b00#2 0b111#3 (regBits scratch0) dVReg)] ++ storeFpDst dVReg
          | .f64ToBits =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fmovGprVec true 0b01#2 0b00#2 0b110#3 fpScratch0 (regBits dReg))] ++ storeIntDst dReg
          | .f32ToBits =>
            out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src)
              ++ #[.instr (.fmovGprVec false 0b00#2 0b00#2 0b110#3 fpScratch0 (regBits dReg))] ++ storeIntDst dReg
          | _ => pure ()
        else
          let (sReg, ldS) := if fastOpt then gprOrLoad src scratch0 else (scratch0, loadLoc fl scratch0 (alloc.locOf src))
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
          out := out ++ ldS ++ emitUnOp op dReg sReg
          if let .spill s := alloc.locOf dst then
            out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .select dst cond tVal fVal =>
        if fastOpt then blkConsts := blkConsts.erase dst
        if isFp dst || isFp tVal || isFp fVal then
          out := out ++ loadLoc fl scratch0 (alloc.locOf cond)
          out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf tVal)
          out := out ++ loadFpLoc fl fpScratch1 (fpAlloc.locOf fVal)
          let dVReg := match fpAlloc.locOf dst with | .reg idx => fpRegOfIdx idx | .spill _ => fpScratch0
          out := out.push (.instr (.addSubShift .W64 .SUBS .xzr scratch0 .xzr .LSL 0))
          out := out.push (.instr (.fpCondSelect 0b01#2 fpScratch1 0b0001#4 fpScratch0 dVReg)) -- CondCode.NE = 1
          if let .spill s := fpAlloc.locOf dst then
            out := out ++ storeSimdMem .D64 dVReg .fp (fpSpillOffsetOf fl s) scratch3
        else if fastOpt then
          let (cReg, ldC) := gprOrLoad cond scratch0
          let (tReg, ldT) := gprOrLoad tVal scratch1
          let (fReg, ldF) := gprOrLoad fVal scratch2
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
          out := out ++ ldC ++ ldT ++ ldF
          out := out.push (.instr (.addSubShift .W64 .SUBS .xzr cReg .xzr .LSL 0))
          out := out.push (.instr (.condSelect .W64 .CSEL dReg tReg fReg .NE))
          if let .spill s := alloc.locOf dst then
            out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
        else
          out := out ++ loadLoc fl scratch0 (alloc.locOf cond)
          out := out ++ loadLoc fl scratch1 (alloc.locOf tVal)
          out := out ++ loadLoc fl scratch2 (alloc.locOf fVal)
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
          out := out.push (.instr (.addSubShift .W64 .SUBS .xzr scratch0 .xzr .LSL 0))
          out := out.push (.instr (.condSelect .W64 .CSEL dReg scratch1 scratch2 .NE))
          if let .spill s := alloc.locOf dst then
            out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .stackAddr dst slotId =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let off := stackSlotOffsetOf fl slotId
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out ++ addSubImmOrReg false dReg .fp off.toNat scratch3
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .load dst w addr offset =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let (aReg, ldA) := if fastOpt then gprOrLoad addr scratch0 else (scratch0, loadLoc fl scratch0 (alloc.locOf addr))
        out := out ++ ldA
        if w.isFloat then
          let sz : SimdMemSize := if w == .f32 then .S32 else .D64
          let dVReg := match fpAlloc.locOf dst with | .reg idx => fpRegOfIdx idx | .spill _ => fpScratch0
          out := out ++ loadSimdMem sz dVReg aReg offset.toInt scratch3
          if let .spill s := fpAlloc.locOf dst then
            out := out ++ storeSimdMem .D64 dVReg .fp (fpSpillOffsetOf fl s) scratch3
        else
          let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch1
          out := out ++ loadMem (widthToMemWidth w) dReg aReg offset.toInt scratch3
          if let .spill s := alloc.locOf dst then
            out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .store w addr offset val =>
        let (aReg, ldA) := if fastOpt then gprOrLoad addr scratch0 else (scratch0, loadLoc fl scratch0 (alloc.locOf addr))
        out := out ++ ldA
        if w.isFloat then
          let sz : SimdMemSize := if w == .f32 then .S32 else .D64
          out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf val)
          out := out ++ storeSimdMem sz fpScratch0 aReg offset.toInt scratch3
        else
          let (vReg, ldV) := if fastOpt then gprOrLoad val scratch1 else (scratch1, loadLoc fl scratch1 (alloc.locOf val))
          out := out ++ ldV
          out := out ++ storeMem (widthToMemWidth w) vReg aReg offset.toInt scratch3
      | .atomicSub32 addr val =>
        -- 32-bit atomic subtract: negate `val` and atomically add (`w10` to `[x9]`, old value to `w11`)
        out := out ++ loadLoc fl scratch0 (alloc.locOf addr)
        out := out ++ loadLoc fl scratch1 (alloc.locOf val)
        out := out.push (.instr (.addSubShift .W32 .SUB scratch1 .xzr scratch1 .LSL 0))
        out := out ++ (rmw32Instrs arch .add).map ArmItem.instr
      | .atomicFetchAdd32 dst addr val =>
        if fastOpt then blkConsts := blkConsts.erase dst
        out := out ++ loadLoc fl scratch0 (alloc.locOf addr)
        out := out ++ loadLoc fl scratch1 (alloc.locOf val)
        -- Atomic add of `w10` to `[x9]`, old value to `w11` (LSE: `LDADDAL w10, w11, [x9]`)
        out := out ++ (rmw32Instrs arch .add).map ArmItem.instr
        match alloc.locOf dst with
        | .reg idx => out := out.push (.instr (movReg (regOfIdx idx) scratch2))
        | .spill s => out := out ++ storeMem .X64 scratch2 .fp (spillOffsetOf fl s) scratch3
      | .atomicXchg32 dst addr val =>
        if fastOpt then blkConsts := blkConsts.erase dst
        out := out ++ loadLoc fl scratch0 (alloc.locOf addr)
        out := out ++ loadLoc fl scratch1 (alloc.locOf val)
        -- Atomic exchange of `w10` with `[x9]`, old value to `w11` (LSE: `SWPAL w10, w11, [x9]`)
        out := out ++ (rmw32Instrs arch .swp).map ArmItem.instr
        match alloc.locOf dst with
        | .reg idx => out := out.push (.instr (movReg (regOfIdx idx) scratch2))
        | .spill s => out := out ++ storeMem .X64 scratch2 .fp (spillOffsetOf fl s) scratch3
      | .volatileLoad dst w addr offset =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let (aReg, ldA) := gprOrLoad addr scratch0
        out := out ++ ldA
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out ++ loadMem (widthToMemWidth w) dReg aReg offset.toInt scratch3
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .volatileStore w addr offset val =>
        let (aReg, ldA) := gprOrLoad addr scratch0
        let (vReg, ldV) := gprOrLoad val scratch1
        out := out ++ ldA ++ ldV
        out := out ++ storeMem (widthToMemWidth w) vReg aReg offset.toInt scratch3
      | .memBarrier kind =>
        let op2 : BitVec 3 := match kind with | .full => 5#3 | .dsb => 4#3 | .isb => 6#3
        out := out.push (.instr (.barrier 0xF#4 op2))
      | .hwPause =>
        out := out.push (.instr (.hint 1#7))
      | .hwWfi =>
        out := out.push (.instr (.hint 3#7))
      | .hwWfe =>
        out := out.push (.instr (.hint 2#7))
      | .hwSev =>
        out := out.push (.instr (.hint 4#7))
      | .hwTimer dst =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out.push (.instr (.sysReg true 0x5F01#15 dReg))
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .armSysRegRead dst sysreg =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out.push (.instr (.sysReg true (BitVec.ofNat 15 sysreg.toNat) dReg))
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .armSysRegWrite sysreg src =>
        let (sReg, ldS) := gprOrLoad src scratch0
        out := out ++ ldS
        out := out.push (.instr (.sysReg false (BitVec.ofNat 15 sysreg.toNat) sReg))
      | .x86HasRdrand dst | .x86RdrandTry dst _ =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out ++ emitImm64 dReg 0
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .globalAddr dst sym =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out.push (.adrpAddSym dReg sym)
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .strAddr dst value =>
        if fastOpt then blkConsts := blkConsts.erase dst
        let sym := s!".Lstr_{fn.symbol}_{strCounter}"
        strCounter := strCounter + 1
        roStrings := roStrings.push (sym, value)
        let dReg := match alloc.locOf dst with | .reg idx => regOfIdx idx | .spill _ => scratch0
        out := out.push (.adrpAddSym dReg sym)
        if let .spill s := alloc.locOf dst then
          out := out ++ storeMem .X64 dReg .fp (spillOffsetOf fl s) scratch3
      | .trap _ =>
        out := out.push (.instr (.system true 0#16)) -- BRK #0
      | .ctBarrier dst src =>
        if fastOpt then blkConsts := blkConsts.erase dst
        if isFp dst || isFp src then
          out := out ++ loadFpLoc fl fpScratch0 (fpAlloc.locOf src) ++ storeFpLoc fl (fpAlloc.locOf dst) fpScratch0
        else
          out := out ++ loadLoc fl scratch0 (alloc.locOf src) ++ storeLoc fl (alloc.locOf dst) scratch0
      | .memZero addr sizeBytes baseOff =>
        out := out ++ loadLoc fl scratch0 (alloc.locOf addr)
        out := out ++ emitMemZero scratch0 sizeBytes baseOff.toInt
      | .call dst? sym args argTys retTy =>
        if fastOpt then
          if let some d := dst? then blkConsts := blkConsts.erase d
        let mut callMoves : Array (MoveLoc × MoveLoc) := #[]
        let mut fpCallMoves : Array (FpMoveLoc × FpMoveLoc) := #[]
        let mut hfaLoads : Array (LowIR.VReg × Nat × Nat × Nat) := #[]
        let mut cIntIdx : Nat := 0
        let mut cFpIdx : Nat := 0
        let mut cStackIdx : Nat := 0
        for i in [0 : args.size] do
          let a := args[i]!
          let ty := argTys.getD i (if isFp a then .f64 else .int)
          let hfa := ty.hfaCount
          if hfa > 0 then
            if cFpIdx + hfa <= fpArgRegs.size then
              hfaLoads := hfaLoads.push (a, cFpIdx, 0, hfa)
              cFpIdx := cFpIdx + hfa
            else
              cFpIdx := fpArgRegs.size
              hfaLoads := hfaLoads.push (a, fpArgRegs.size, cStackIdx, hfa)
              cStackIdx := cStackIdx + hfa
          else if ty.isFloat then
            let src := fpLocToMoveLoc fl (fpAlloc.locOf a)
            let dst : FpMoveLoc :=
              if h : cFpIdx < fpArgRegs.size then .vreg fpArgRegs[cFpIdx]
              else .memSP (Int.ofNat (cStackIdx * 8))
            if cFpIdx < fpArgRegs.size then cFpIdx := cFpIdx + 1 else cStackIdx := cStackIdx + 1
            fpCallMoves := fpCallMoves.push (src, dst)
          else
            let src := locToMoveLoc fl (alloc.locOf a)
            let dst : MoveLoc :=
              if h : cIntIdx < argRegs.size then .gpr argRegs[cIntIdx]
              else .memSP (Int.ofNat (cStackIdx * 8))
            if cIntIdx < argRegs.size then cIntIdx := cIntIdx + 1 else cStackIdx := cStackIdx + 1
            callMoves := callMoves.push (src, dst)
        out := out ++ emitFpParallelMoves fpCallMoves
        for (a, fpStart, stStart, hfa) in hfaLoads do
          out := out ++ loadLoc fl scratch0 (alloc.locOf a)
          if fpStart + hfa <= fpArgRegs.size then
            for k in [0 : hfa] do
              out := out ++ loadSimdMem .D64 fpArgRegs[fpStart + k]! scratch0 (Int.ofNat (k * 8)) scratch3
          else
            for k in [0 : hfa] do
              out := out ++ loadSimdMem .D64 fpScratch0 scratch0 (Int.ofNat (k * 8)) scratch3
              out := out ++ storeSimdMem .D64 fpScratch0 .sp (Int.ofNat ((stStart + k) * 8)) scratch3
        out := out ++ emitParallelMoves callMoves
        if let .cStructRet sz hfaKind _ _ _ := retTy then
          if hfaKind == 0 && sz > 16 then
            let off := structCallRetOffsetOf fl blk.id ii
            out := out ++ addSubImmOrReg false .x8 .fp off scratch3
        out := out.push (.blSym sym)
        if let some dst := dst? then
          match retTy with
          | .cStructRet sz hfaKind hfaCount _ _ =>
            let off := structCallRetOffsetOf fl blk.id ii
            if hfaKind == 2 then
              for k in [0 : min hfaCount hfaReturnRegs.size] do
                out := out ++ storeSimdMem .D64 hfaReturnRegs[k]! .fp (Int.ofNat (off + k * 8)) scratch3
            else if hfaKind == 1 then
              for k in [0 : min hfaCount hfaReturnRegs.size] do
                out := out ++ storeSimdMem .S32 hfaReturnRegs[k]! .fp (Int.ofNat (off + k * 4)) scratch3
            else if sz <= 8 then
              out := out ++ storeMem .X64 .x0 .fp (Int.ofNat off) scratch3
            else if sz <= 16 then
              out := out ++ storeMem .X64 .x0 .fp (Int.ofNat off) scratch3
              out := out ++ storeMem .X64 .x1 .fp (Int.ofNat (off + 8)) scratch3
            out := out ++ addSubImmOrReg false scratch0 .fp off scratch3
              ++ storeLoc fl (alloc.locOf dst) scratch0
          | _ =>
            let retHfa := retTy.hfaCount
            if retHfa > 0 then
              let off := hfaCallRetOffsetOf fl blk.id ii
              for k in [0 : min retHfa hfaReturnRegs.size] do
                out := out ++ storeSimdMem .D64 hfaReturnRegs[k]! .fp (Int.ofNat (off + k * 8)) scratch3
              out := out ++ addSubImmOrReg false scratch0 .fp off scratch3
                ++ storeLoc fl (alloc.locOf dst) scratch0
            else if retTy.isFloat then
              out := out ++ storeFpLoc fl (fpAlloc.locOf dst) 0#5
            else
              out := out ++ storeLoc fl (alloc.locOf dst) .x0
      | .callIndirect dst? fnPtr args argTys retTy =>
        if fastOpt then
          if let some d := dst? then blkConsts := blkConsts.erase d
        let mut callMoves : Array (MoveLoc × MoveLoc) := #[]
        let mut fpCallMoves : Array (FpMoveLoc × FpMoveLoc) := #[]
        let mut hfaLoads : Array (LowIR.VReg × Nat × Nat × Nat) := #[]
        callMoves := callMoves.push (locToMoveLoc fl (alloc.locOf fnPtr), .gpr callTargetScratch)
        let mut cIntIdx : Nat := 0
        let mut cFpIdx : Nat := 0
        let mut cStackIdx : Nat := 0
        for i in [0 : args.size] do
          let a := args[i]!
          let ty := argTys.getD i (if isFp a then .f64 else .int)
          let hfa := ty.hfaCount
          if hfa > 0 then
            if cFpIdx + hfa <= fpArgRegs.size then
              hfaLoads := hfaLoads.push (a, cFpIdx, 0, hfa)
              cFpIdx := cFpIdx + hfa
            else
              cFpIdx := fpArgRegs.size
              hfaLoads := hfaLoads.push (a, fpArgRegs.size, cStackIdx, hfa)
              cStackIdx := cStackIdx + hfa
          else if ty.isFloat then
            let src := fpLocToMoveLoc fl (fpAlloc.locOf a)
            let dst : FpMoveLoc :=
              if h : cFpIdx < fpArgRegs.size then .vreg fpArgRegs[cFpIdx]
              else .memSP (Int.ofNat (cStackIdx * 8))
            if cFpIdx < fpArgRegs.size then cFpIdx := cFpIdx + 1 else cStackIdx := cStackIdx + 1
            fpCallMoves := fpCallMoves.push (src, dst)
          else
            let src := locToMoveLoc fl (alloc.locOf a)
            let dst : MoveLoc :=
              if h : cIntIdx < argRegs.size then .gpr argRegs[cIntIdx]
              else .memSP (Int.ofNat (cStackIdx * 8))
            if cIntIdx < argRegs.size then cIntIdx := cIntIdx + 1 else cStackIdx := cStackIdx + 1
            callMoves := callMoves.push (src, dst)
        out := out ++ emitFpParallelMoves fpCallMoves
        for (a, fpStart, stStart, hfa) in hfaLoads do
          out := out ++ loadLoc fl scratch0 (alloc.locOf a)
          if fpStart + hfa <= fpArgRegs.size then
            for k in [0 : hfa] do
              out := out ++ loadSimdMem .D64 fpArgRegs[fpStart + k]! scratch0 (Int.ofNat (k * 8)) scratch3
          else
            for k in [0 : hfa] do
              out := out ++ loadSimdMem .D64 fpScratch0 scratch0 (Int.ofNat (k * 8)) scratch3
              out := out ++ storeSimdMem .D64 fpScratch0 .sp (Int.ofNat ((stStart + k) * 8)) scratch3
        out := out ++ emitParallelMoves callMoves
        if let .cStructRet sz hfaKind _ _ _ := retTy then
          if hfaKind == 0 && sz > 16 then
            let off := structCallRetOffsetOf fl blk.id ii
            out := out ++ addSubImmOrReg false .x8 .fp off scratch3
        out := out.push (.instr (.blr callTargetScratch))
        if let some dst := dst? then
          match retTy with
          | .cStructRet sz hfaKind hfaCount _ _ =>
            let off := structCallRetOffsetOf fl blk.id ii
            if hfaKind == 2 then
              for k in [0 : min hfaCount hfaReturnRegs.size] do
                out := out ++ storeSimdMem .D64 hfaReturnRegs[k]! .fp (Int.ofNat (off + k * 8)) scratch3
            else if hfaKind == 1 then
              for k in [0 : min hfaCount hfaReturnRegs.size] do
                out := out ++ storeSimdMem .S32 hfaReturnRegs[k]! .fp (Int.ofNat (off + k * 4)) scratch3
            else if sz <= 8 then
              out := out ++ storeMem .X64 .x0 .fp (Int.ofNat off) scratch3
            else if sz <= 16 then
              out := out ++ storeMem .X64 .x0 .fp (Int.ofNat off) scratch3
              out := out ++ storeMem .X64 .x1 .fp (Int.ofNat (off + 8)) scratch3
            out := out ++ addSubImmOrReg false scratch0 .fp off scratch3
              ++ storeLoc fl (alloc.locOf dst) scratch0
          | _ =>
            let retHfa := retTy.hfaCount
            if retHfa > 0 then
              let off := hfaCallRetOffsetOf fl blk.id ii
              for k in [0 : min retHfa hfaReturnRegs.size] do
                out := out ++ storeSimdMem .D64 hfaReturnRegs[k]! .fp (Int.ofNat (off + k * 8)) scratch3
              out := out ++ addSubImmOrReg false scratch0 .fp off scratch3
                ++ storeLoc fl (alloc.locOf dst) scratch0
            else if retTy.isFloat then
              out := out ++ storeFpLoc fl (fpAlloc.locOf dst) 0#5
            else
              out := out ++ storeLoc fl (alloc.locOf dst) .x0

    -- Block terminator
    let emitEdgeMoves (tgt : BlockId) (args : Array LowIR.VReg) : Array ArmItem := Id.run do
      let params := blockParamsOf tgt
      let mut moves : Array (MoveLoc × MoveLoc) := #[]
      let mut fpMoves : Array (FpMoveLoc × FpMoveLoc) := #[]
      for i in [0 : min params.size args.size] do
        let p := params[i]!
        let a := args[i]!
        if isFp p || isFp a then
          fpMoves := fpMoves.push (fpLocToMoveLoc fl (fpAlloc.locOf a), fpLocToMoveLoc fl (fpAlloc.locOf p))
        else
          moves := moves.push (locToMoveLoc fl (alloc.locOf a), locToMoveLoc fl (alloc.locOf p))
      return emitParallelMoves moves ++ emitFpParallelMoves fpMoves

    match blk.term with
    | .ret v? =>
      out := out ++ emitEpilogue fn fl v? alloc fpAlloc fpVRegs
    | .jmp tgt args =>
      out := out ++ emitEdgeMoves tgt args
      if !fastOpt || nextBlockId? != some tgt then
        out := out.push (.bLabel tgt)
    | .br cond tId tArgs fId fArgs _ =>
      match fusedCmp? with
      | some (cc, lhs, rhs) =>
        let (lReg, ldL) := gprOrLoad lhs scratch0
        out := out ++ ldL
        match blkConsts[rhs]? with
        | some cv =>
          if cv.toNat < 4096 then
            out := out.push (.instr (.addSubImm .W64 .SUBS .xzr lReg (BitVec.ofNat 12 cv.toNat) false))
          else
            let (rReg, ldR) := gprOrLoad rhs scratch1
            out := out ++ ldR
            out := out.push (.instr (.addSubShift .W64 .SUBS .xzr lReg rReg .LSL 0))
        | none =>
          let (rReg, ldR) := gprOrLoad rhs scratch1
          out := out ++ ldR
          out := out.push (.instr (.addSubShift .W64 .SUBS .xzr lReg rReg .LSL 0))
        if tArgs.isEmpty && fArgs.isEmpty then
          if nextBlockId? == some fId then
            out := out.push (.bCondLabel cc tId)
          else if nextBlockId? == some tId then
            out := out.push (.bCondLabel (invertArmCond cc) fId)
          else
            out := out.push (.bCondLabel cc tId)
            out := out.push (.bLabel fId)
        else if tArgs.isEmpty then
          out := out.push (.bCondLabel cc tId)
          out := out ++ emitEdgeMoves fId fArgs
          if nextBlockId? != some fId then out := out.push (.bLabel fId)
        else
          let trueStub := nextSynthLabel
          nextSynthLabel := nextSynthLabel + 1
          out := out.push (.bCondLabel cc trueStub)
          out := out ++ emitEdgeMoves fId fArgs
          out := out.push (.bLabel fId)
          out := out.push (.label trueStub)
          out := out ++ emitEdgeMoves tId tArgs
          if nextBlockId? != some tId then out := out.push (.bLabel tId)
      | none =>
        let (cReg, ldC) := if fastOpt then gprOrLoad cond scratch0 else (scratch0, loadLoc fl scratch0 (alloc.locOf cond))
        out := out ++ ldC
        if tArgs.isEmpty && fArgs.isEmpty && fastOpt then
          if nextBlockId? == some fId then
            out := out.push (.cbzLabel true cReg tId)
          else if nextBlockId? == some tId then
            out := out.push (.cbzLabel false cReg fId)
          else
            out := out.push (.cbzLabel true cReg tId)
            out := out.push (.bLabel fId)
        else if tArgs.isEmpty then
          out := out.push (.cbzLabel true cReg tId)
          out := out ++ emitEdgeMoves fId fArgs
          if !fastOpt || nextBlockId? != some fId then
            out := out.push (.bLabel fId)
        else
          let trueStub := nextSynthLabel
          nextSynthLabel := nextSynthLabel + 1
          out := out.push (.cbzLabel true cReg trueStub)
          out := out ++ emitEdgeMoves fId fArgs
          out := out.push (.bLabel fId)
          out := out.push (.label trueStub)
          out := out ++ emitEdgeMoves tId tArgs
          if !fastOpt || nextBlockId? != some tId then
            out := out.push (.bLabel tId)

  return {
    name := fn.name
    symbol := fn.symbol
    exported := fn.exported
    weak := fn.weak
    secret := fn.secret
    items := out
    roStrings := roStrings
  }

end LeanSilicon.Target.ARM64
