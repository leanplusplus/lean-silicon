/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Arm64.Trusted.ISA.Syntax
import Arm64.Trusted.ISA.Decode
import Arm64.Testing.Harness.Encode
import LeanSilicon.Target.ARM64.Lower

/-!
  Resolves ARM64 internal branch labels via monotonic relaxation (widening any `CBZ`/`CBNZ` or
  `B.cond` whose target exceeds ±1 MiB into an inverted `+8` skip + ±128 MiB `B`), serializes
  every instruction strictly through Google DeepMind's `Arm64.encode`, and round-trip checks
  every emitted 32-bit word against DeepMind's trusted `Arm64.decode`.
-/

namespace LeanSilicon.Target.ARM64

open _root_.Arm64

/-- Architecture-level ARM64 relocation kinds emitted by `emitArmFunc`. -/
inductive ArmRelocKind where
  /-- 26-bit PC-relative call (`BL sym`): Mach-O `ARM64_RELOC_BRANCH26`, ELF64 `R_AARCH64_CALL26`. -/
  | branch26
  /-- 21-bit PC-relative page address (`ADRP rd, sym@PAGE`): Mach-O `PAGE21`, ELF64 `ADR_PREL_PG_HI21`. -/
  | page21
  /-- 12-bit page offset (`ADD rd, rd, sym@PAGEOFF`): Mach-O `PAGEOFF12`, ELF64 `ADD_ABS_LO12_NC`. -/
  | pageoff12
  deriving DecidableEq, Repr, Inhabited

structure ArmReloc where
  offset : Nat
  symbol : String
  kind : ArmRelocKind
  addend : Int := 0
  deriving Repr, Inhabited

structure EmittedArmInsn where
  offset : Nat
  instr : _root_.Arm64.Instr
  word : BitVec 32

structure EmittedArmFunc where
  name : String
  symbol : String
  exported : Bool
  weak : Bool := false
  secret : Bool
  code : ByteArray
  insns : Array EmittedArmInsn
  relocs : Array ArmReloc
  roStrings : Array (String × String)
  deriving Inhabited

/-- Encode one `Arm64.Instr` via DeepMind's `Arm64.encode` and verify round-trip through
    DeepMind's trusted `Arm64.decode`. Zero hand-rolled ARM64 bit-packing! -/
def encodeCheckedArmInstr (i : _root_.Arm64.Instr) : Except String (BitVec 32) :=
  match _root_.Arm64.encode i with
  | none => .error s!"Arm64.encode returned none for: {repr i}"
  | some w =>
    match _root_.Arm64.decode w with
    | some decoded =>
      if decoded == i then .ok w
      else .error s!"Arm64.decode mismatch: encoded {repr i} -> 0x{String.ofList (Nat.toDigits 16 w.toNat)} -> decoded {repr decoded}"
    | none => .error s!"Arm64.decode failed on encoded word 0x{String.ofList (Nat.toDigits 16 w.toNat)} for {repr i}"

private def pushWordLE (arr : Array UInt8) (w : BitVec 32) : Array UInt8 :=
  let v := w.toNat
  arr
    |>.push (UInt8.ofNat (v &&& 0xFF))
    |>.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
    |>.push (UInt8.ofNat ((v >>> 16) &&& 0xFF))
    |>.push (UInt8.ofNat ((v >>> 24) &&& 0xFF))

private def invertCond : _root_.AsmCore.CondCode → _root_.AsmCore.CondCode
  | .EQ => .NE | .NE => .EQ | .CS => .CC | .CC => .CS
  | .MI => .PL | .PL => .MI | .VS => .VC | .VC => .VS
  | .HI => .LS | .LS => .HI | .GE => .LT | .LT => .GE
  | .GT => .LE | .LE => .GT | .AL => .NV | .NV => .AL

/-- Signed 19-bit PC-relative word displacement range (`[-1048576, +1048572]`, ±1 MiB). -/
private def fitsImm19 (disp : Int) : Bool :=
  -1048576 <= disp && disp <= 1048572

private def isCondBranch : ArmItem → Bool
  | .bCondLabel _ _ | .cbzLabel _ _ _ => true
  | _ => false

/-- Emit an ARM64 function with O(1) dense label resolution and monotonic ±1 MiB -> ±128 MiB
    conditional-branch relaxation, encoding & verifying every word via DeepMind `Arm64.encode`/`decode`.
    Fails if any final instruction is not allowed at level `arch` (`checkArmArch`). -/
def emitArmFunc (lf : LoweredArmFunc) (arch : ArmArch := .lse) : Except String EmittedArmFunc := do
  -- Count labels and conditional branches
  let mut maxLbl : Nat := 0
  let mut numCond : Nat := 0
  for item in lf.items do
    match item with
    | .label id => maxLbl := max maxLbl id
    | _ => if isCondBranch item then numCond := numCond + 1

  -- Monotonic relaxation: widen any conditional branch (`bCondLabel` / `cbzLabel`) whose offset
  -- exceeds ±1 MiB from 4 bytes to 8 bytes (inverted short skip `+8` + ±128 MiB `b target`).
  let mut wideCond : Array Bool := Array.replicate numCond false
  let mut labelOffsets : Array (Option Nat) := Array.replicate (maxLbl + 1) none
  let mut condOffsets : Array Nat := Array.replicate numCond 0
  let mut stable := false

  for pass in [0 : 16] do
    let mut curOff : Nat := 0
    let mut newLabels : Array (Option Nat) := Array.replicate (maxLbl + 1) none
    let mut newCondOffs : Array Nat := Array.replicate numCond 0
    let mut widened := false
    let mut cIdx : Nat := 0

    for item in lf.items do
      match item with
      | .label id =>
        newLabels := newLabels.set! id (some curOff)
      | .adrpAddSym _ _ =>
        curOff := curOff + 8
      | .bCondLabel _ tgt | .cbzLabel _ _ tgt =>
        newCondOffs := newCondOffs.set! cIdx curOff
        if pass > 0 && !wideCond[cIdx]! then
          match labelOffsets.getD tgt none with
          | some targetOff =>
            let disp : Int := Int.ofNat targetOff - Int.ofNat condOffsets[cIdx]!
            if !fitsImm19 disp then
              wideCond := wideCond.set! cIdx true
              widened := true
          | none =>
            throw s!"unknown ARM64 label L{tgt} in {lf.name}"
        curOff := curOff + (if wideCond[cIdx]! then 8 else 4)
        cIdx := cIdx + 1
      | _ =>
        curOff := curOff + 4

    if pass > 0 && !widened && newLabels == labelOffsets && newCondOffs == condOffsets then
      stable := true
      labelOffsets := newLabels
      condOffsets := newCondOffs
      break
    labelOffsets := newLabels
    condOffsets := newCondOffs

  if !stable then
    throw s!"ARM64 branch relaxation failed to converge in {lf.name}"

  let lookupLabel (id : Nat) : Except String Nat :=
    match labelOffsets.getD id none with
    | some off => .ok off
    | none => .error s!"unknown ARM64 label L{id} in {lf.name}"

  -- Final pass: encode every instruction via DeepMind `Arm64.encode` + verify via `Arm64.decode`
  let mut codeBytes : Array UInt8 := #[]
  let mut insns : Array EmittedArmInsn := #[]
  let mut relocs : Array ArmReloc := #[]
  let mut curOff : Nat := 0
  let mut cIdx : Nat := 0

  for item in lf.items do
    match item with
    | .label _ => pure ()
    | .instr i =>
      let w ← encodeCheckedArmInstr i
      insns := insns.push { offset := curOff, instr := i, word := w }
      codeBytes := pushWordLE codeBytes w
      curOff := curOff + 4
    | .bLabel tgt =>
      let targetOff ← lookupLabel tgt
      let disp := BitVec.ofInt 64 (Int.ofNat targetOff - Int.ofNat curOff)
      let i : _root_.Arm64.Instr := .b disp
      let w ← encodeCheckedArmInstr i
      insns := insns.push { offset := curOff, instr := i, word := w }
      codeBytes := pushWordLE codeBytes w
      curOff := curOff + 4
    | .bCondLabel cond tgt =>
      let targetOff ← lookupLabel tgt
      if wideCond[cIdx]! then
        let iSkip : _root_.Arm64.Instr := .bCond (invertCond cond) 8#64
        let wSkip ← encodeCheckedArmInstr iSkip
        insns := insns.push { offset := curOff, instr := iSkip, word := wSkip }
        codeBytes := pushWordLE codeBytes wSkip
        curOff := curOff + 4
        let disp := BitVec.ofInt 64 (Int.ofNat targetOff - Int.ofNat curOff)
        let iJump : _root_.Arm64.Instr := .b disp
        let wJump ← encodeCheckedArmInstr iJump
        insns := insns.push { offset := curOff, instr := iJump, word := wJump }
        codeBytes := pushWordLE codeBytes wJump
        curOff := curOff + 4
      else
        let disp := BitVec.ofInt 64 (Int.ofNat targetOff - Int.ofNat curOff)
        let i : _root_.Arm64.Instr := .bCond cond disp
        let w ← encodeCheckedArmInstr i
        insns := insns.push { offset := curOff, instr := i, word := w }
        codeBytes := pushWordLE codeBytes w
        curOff := curOff + 4
      cIdx := cIdx + 1
    | .cbzLabel isNonZero rt tgt =>
      let targetOff ← lookupLabel tgt
      if wideCond[cIdx]! then
        let iSkip : _root_.Arm64.Instr := .cbz .W64 (!isNonZero) rt 8#64
        let wSkip ← encodeCheckedArmInstr iSkip
        insns := insns.push { offset := curOff, instr := iSkip, word := wSkip }
        codeBytes := pushWordLE codeBytes wSkip
        curOff := curOff + 4
        let disp := BitVec.ofInt 64 (Int.ofNat targetOff - Int.ofNat curOff)
        let iJump : _root_.Arm64.Instr := .b disp
        let wJump ← encodeCheckedArmInstr iJump
        insns := insns.push { offset := curOff, instr := iJump, word := wJump }
        codeBytes := pushWordLE codeBytes wJump
        curOff := curOff + 4
      else
        let disp := BitVec.ofInt 64 (Int.ofNat targetOff - Int.ofNat curOff)
        let i : _root_.Arm64.Instr := .cbz .W64 isNonZero rt disp
        let w ← encodeCheckedArmInstr i
        insns := insns.push { offset := curOff, instr := i, word := w }
        codeBytes := pushWordLE codeBytes w
        curOff := curOff + 4
      cIdx := cIdx + 1
    | .blSym sym =>
      let i : _root_.Arm64.Instr := .bl 0#64
      let w ← encodeCheckedArmInstr i
      insns := insns.push { offset := curOff, instr := i, word := w }
      codeBytes := pushWordLE codeBytes w
      relocs := relocs.push { offset := curOff, symbol := sym, kind := .branch26 }
      curOff := curOff + 4
    | .adrpAddSym dst sym =>
      let i1 : _root_.Arm64.Instr := .adr true dst 0#64
      let w1 ← encodeCheckedArmInstr i1
      insns := insns.push { offset := curOff, instr := i1, word := w1 }
      codeBytes := pushWordLE codeBytes w1
      relocs := relocs.push { offset := curOff, symbol := sym, kind := .page21 }
      curOff := curOff + 4
      let i2 : _root_.Arm64.Instr := .addSubImm .W64 .ADD dst dst 0#12 false
      let w2 ← encodeCheckedArmInstr i2
      insns := insns.push { offset := curOff, instr := i2, word := w2 }
      codeBytes := pushWordLE codeBytes w2
      relocs := relocs.push { offset := curOff, symbol := sym, kind := .pageoff12 }
      curOff := curOff + 4

  if arch != .lse then
    for i in insns do
      match checkArmArch arch i.instr with
      | .ok () => pure ()
      | .error e => throw s!"{lf.name}+0x{String.ofList (Nat.toDigits 16 i.offset)}: {e}"

  return {
    name := lf.name
    symbol := lf.symbol
    exported := lf.exported
    weak := lf.weak
    secret := lf.secret
    code := ByteArray.mk codeBytes
    insns := insns
    relocs := relocs
    roStrings := lf.roStrings
  }

/-- Compile a `LowIR.Func` directly to ARM64 machine code verified by DeepMind's `Arm64.decode`. -/
def compileArmFunc (fn : LowIR.Func) (arch : ArmArch := .lse) : Except String EmittedArmFunc :=
  emitArmFunc (lowerArmFunc fn arch) arch

end LeanSilicon.Target.ARM64
