/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import X86
import LeanSilicon.Target.X86.ABI
import LeanSilicon.Target.X86.Lower

namespace LeanSilicon.Target.X86_64

open _root_.X86
open _root_.X86.Insn

/-- ELF64 x86-64 relocation kind emitted by `emitFunc`. -/
inductive RelocKind where
  /-- `R_X86_64_PC32` (type 2): RIP-relative data/symbol address (`lea reg, [rip + sym]`). -/
  | pc32
  /-- `R_X86_64_PLT32` (type 4): PC-relative direct call (`call sym`). -/
  | plt32
  deriving DecidableEq, Repr, Inhabited

structure Reloc where
  offset : Nat
  symbol : String
  kind : RelocKind
  addend : Int
  deriving Repr, Inhabited

/-- Record of a single emitted instruction, preserving the exact Rattle `X86.Instr` and its
    `X86.encode`-produced bytes for formal simulation and translation validation. -/
structure EmittedInsn where
  offset : Nat
  instr : _root_.X86.Instr
  bytes : List Byte

structure EmittedFunc where
  name : String
  symbol : String
  exported : Bool
  secret : Bool
  code : ByteArray
  insns : Array EmittedInsn
  relocs : Array Reloc
  roStrings : Array (String × String)
  deriving Inhabited

/-- Encode one Rattle `X86.Instr` strictly via `X86.encode targetDialect` (proved round-trip
    sound by `X86.encodeDecodes`). Zero hand-rolled x86 byte assembly! -/
def encodeInstr (i : _root_.X86.Instr) : Except String (List Byte) :=
  match _root_.X86.encode targetDialect i with
  | some bs => .ok bs
  | none => .error s!"X86.encode returned none for instruction: {repr i}"

private def encodeBranchPlaceholder (cond? : Option Cond) (disp : Int) : _root_.X86.Instr :=
  let d := BitVec.ofInt 64 disp
  match cond? with
  | none => .branch (.jmp .b64 d)
  | some c => .branch (.jcc c .b64 d)

/-- Pre-encoded item so non-branch instructions call `X86.encode` ONCE instead of on every
    branch-relaxation pass. -/
private inductive PreItem where
  | label (id : Nat)
  | fixed (instr : _root_.X86.Instr) (bytes : List Byte) (reloc? : Option (String × RelocKind))
  | branch (cond? : Option Cond) (target : Nat)

/-- Resolve internal label offsets via monotonic fixed-point relaxation using
    `X86.encode targetDialect`, emitting the final `.text` byte stream, exact `EmittedInsn` trace,
    and relocations. Starts branches short (`rel8`) and monotonically widens (`rel32`, plus 4-byte
    `nop` padding if a forward branch lands in the exact 4-byte `rel8`/`rel32` dead zone), so
    every item's byte length is non-decreasing and relaxation always converges. -/
def emitFunc (lf : LoweredFunc) : Except String EmittedFunc := do
  -- Phase 1: pre-encode all non-branch instructions ONCE via Rattle `X86.encode`
  let mut preItems : Array PreItem := #[]
  let mut maxLbl : Nat := 0
  let mut numBranches : Nat := 0
  for item in lf.items do
    match item with
    | .label id =>
      maxLbl := max maxLbl id
      preItems := preItems.push (.label id)
    | .instr i =>
      let bs ← encodeInstr i
      preItems := preItems.push (.fixed i bs none)
    | .jmpLabel tgt =>
      numBranches := numBranches + 1
      preItems := preItems.push (.branch none tgt)
    | .jccLabel c tgt =>
      numBranches := numBranches + 1
      preItems := preItems.push (.branch (some c) tgt)
    | .callSym sym =>
      let i : _root_.X86.Instr := .branch (.call .b64 0#64)
      let bs ← encodeInstr i
      if bs.length < 5 then
        throw s!"unexpected call encoding length {bs.length}"
      preItems := preItems.push (.fixed i bs (some (sym, .plt32)))
    | .leaSym dst sym =>
      let i : _root_.X86.Instr :=
        .move (.lea .b64 dst { seg := .ds, origin := .rip, disp := 0#64, addressSize := .b64 })
      let bs ← encodeInstr i
      if bs.length < 6 then
        throw s!"unexpected lea [rip+disp32] encoding length {bs.length}"
      preItems := preItems.push (.fixed i bs (some (sym, .pc32)))

  -- Phase 2: lightweight offset-only monotonic relaxation (ZERO redundant `X86.encode` calls!)
  -- Crucially, compare `labelOffsets[tgt]` against `branchOffsets[bIdx]` from the *same* previous
  -- pass snapshot so earlier widenings cannot make a short forward branch appear backward/wide.
  let mut wideBranches : Array Bool := Array.replicate numBranches false
  let mut padBranches : Array Bool := Array.replicate numBranches false
  let mut labelOffsets : Array (Option Nat) := Array.replicate (maxLbl + 1) none
  let mut branchOffsets : Array Nat := Array.replicate numBranches 0
  let mut stable := false

  let maxPasses := max 16 (numBranches + 8)
  for pass in [0 : maxPasses] do
    let mut curOff : Nat := 0
    let mut newLabels : Array (Option Nat) := Array.replicate (maxLbl + 1) none
    let mut newBranchOffs : Array Nat := Array.replicate numBranches 0
    let mut usedPlaceholder := false
    let mut bIdx : Nat := 0

    for item in preItems do
      match item with
      | .label id =>
        newLabels := newLabels.set! id (some curOff)
      | .fixed _ bs _ =>
        curOff := curOff + bs.length
      | .branch cond? tgt =>
        newBranchOffs := newBranchOffs.set! bIdx curOff
        let longLen : Nat := if cond?.isSome then 6 else 5
        let mut emitPad := padBranches[bIdx]!
        let insLen : Nat ←
          if pass == 0 then
            usedPlaceholder := true
            pure 2
          else
            match labelOffsets.getD tgt none with
            | some targetOff =>
              let prevBrOff := branchOffsets[bIdx]!
              let shortDisp : Int := Int.ofNat targetOff - Int.ofNat (prevBrOff + 2)
              let isWide := wideBranches[bIdx]! || !(-128 <= shortDisp && shortDisp <= 127)
              if isWide then
                if !wideBranches[bIdx]! then
                  wideBranches := wideBranches.set! bIdx true
                let longDisp : Int := Int.ofNat targetOff - Int.ofNat (prevBrOff + longLen)
                if -128 <= longDisp && longDisp <= 127 then
                  if !padBranches[bIdx]! then
                    padBranches := padBranches.set! bIdx true
                  emitPad := true
                  usedPlaceholder := true
                pure longLen
              else
                pure 2
            | none =>
              throw s!"unknown branch target label L{tgt} in {lf.name}"
        curOff := curOff + insLen + (if emitPad then 4 else 0)
        bIdx := bIdx + 1

    if pass > 0 && !usedPlaceholder && newLabels == labelOffsets && newBranchOffs == branchOffsets then
      stable := true
      labelOffsets := newLabels
      branchOffsets := newBranchOffs
      break
    labelOffsets := newLabels
    branchOffsets := newBranchOffs

  if !stable then
    throw s!"label offset relaxation failed to converge for {lf.name}"

  -- Phase 3: final single-pass materialization encoding every resolved branch via Rattle `X86.encode`
  let nopInstr : _root_.X86.Instr := .move .nop
  let nopBytes ← encodeInstr nopInstr
  let mut curOff : Nat := 0
  let mut codeBytes : Array UInt8 := #[]
  let mut insns : Array EmittedInsn := #[]
  let mut relocs : Array Reloc := #[]
  let mut bIdx : Nat := 0

  for item in preItems do
    match item with
    | .label _ => pure ()
    | .fixed i bs reloc? =>
      insns := insns.push { offset := curOff, instr := i, bytes := bs }
      for b in bs do codeBytes := codeBytes.push (UInt8.ofNat b.toNat)
      if let some (sym, kind) := reloc? then
        relocs := relocs.push {
          offset := curOff + bs.length - 4
          symbol := sym
          kind
          addend := -4
        }
      curOff := curOff + bs.length
    | .branch cond? tgt =>
      let longLen : Nat := if cond?.isSome then 6 else 5
      let targetOff ← match labelOffsets.getD tgt none with
        | some o => pure o
        | none => throw s!"unknown branch target label L{tgt} in {lf.name}"
      let disp : Int :=
        if wideBranches[bIdx]! then
          Int.ofNat targetOff - Int.ofNat (curOff + longLen)
        else
          Int.ofNat targetOff - Int.ofNat (curOff + 2)
      let i := encodeBranchPlaceholder cond? disp
      let bs ← encodeInstr i
      insns := insns.push { offset := curOff, instr := i, bytes := bs }
      for b in bs do codeBytes := codeBytes.push (UInt8.ofNat b.toNat)
      curOff := curOff + bs.length
      if padBranches[bIdx]! then
        for _ in [0 : 4] do
          insns := insns.push { offset := curOff, instr := nopInstr, bytes := nopBytes }
          for b in nopBytes do codeBytes := codeBytes.push (UInt8.ofNat b.toNat)
          curOff := curOff + nopBytes.length
      bIdx := bIdx + 1

  return {
    name := lf.name
    symbol := lf.symbol
    exported := lf.exported
    secret := lf.secret
    code := ByteArray.mk codeBytes
    insns
    relocs
    roStrings := lf.roStrings
  }

/-- Compile a `LowIR.Func` all the way to `EmittedFunc` bytes via `lowerFunc` + `X86.encode`. -/
def compileFunc (fn : LowIR.Func) : Except String EmittedFunc :=
  emitFunc (lowerFunc fn)

end LeanSilicon.Target.X86_64
