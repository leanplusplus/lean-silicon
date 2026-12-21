-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Extent
public import X86.Sem.ControlFlow
public import X86.Syntax.Instr

/-! Feeding the decoder from memory, and how invalid bytes fault. -/

@[expose] public section
namespace X86.Decode
open Sem

/-- Move RIP past the next byte. The answer has it, and the bytes fetched so far from its aligned 8
bytes, latest first. They are read at once, and the answer is `none` if those in `held` have
changed. APM 2 7.6.1. -/
def nextByte (held : Bytes) : Sem (Option (Byte × Bytes)) := do
  let a ← locateCode (← regs).rip
  let block : Bytes := if Physical.aligned a 8 then [] else held
  let bytes ← fetchCode (a :: block.loc)
  modifyRegs fun r => { r with rip := r.rip + 1#64 }
  let b := bytes.headD 0#8
  pure (if bytes.drop 1 == block.map (·.2) then some (b, (a, b) :: block) else none)

/-! ## Bytes that are not an instruction -/

/-- #UD, after the fault for a missing ENDBR. #NM has the same priority. SDM 3A 7.9, Intel erratum
GNR83. -/
def rejectOpcode {α : Type} : Sem α := do
  checkEndbranch
  when ((← regs).cr0.ts || (← regs).cr0.em) (maybe (raise .deviceNotAvailable))
  ud

/-- As `rejectOpcode` without #NM, for UD0, UD1 and reserved fields. -/
def undefinedOpcode : Sem Unit := do
  checkEndbranch
  ud

def fetchAhead : (left : Nat) → Sem Unit
  | .zero => pure ()
  | .succ left => maybe do
    void (nextByte [])
    fetchAhead left

/-- Up to 32 bytes in all may be fetched, and fault first. SDM 3A 7.9; Intel erratum SPR60. -/
def tooLong {α : Type} : Sem α := do
  if ← shows .overlongFetchesOn then fetchAhead (32 - maxLength)
  else whenShown .overlongFetchesNext (void (nextByte []))
  whenShown .endbranchBeforeLength checkEndbranch
  gp

def mayBePrefix (b : Byte) : Bool :=
  b.field 4 4 == 4
    || [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3].contains b.toNat

/-- No instruction that starts this way is longer: prefixes, 3 bytes of escape and opcode (5 with
VEX, EVEX or XOP), ModRM, SIB and two 4-byte constants. SDM 2A 2.1, APM 3 1.1, APX 3.1.2. -/
def longestLength (seen : List Byte) : Nat :=
  let prefixes := (seen.takeWhile mayBePrefix).length
  let vector := [0x62, 0x8F, 0xC4].contains (seen.getD prefixes 0#8).toNat
  prefixes + (if vector then 5 else 3) + 10

def rejectWithin {α : Type} (mayOverrun : Bool) : (left : Nat) → Sem α
  | .zero => do
    when mayOverrun (maybe tooLong)
    rejectOpcode
  | .succ left => do
    match ← anyBool with
    | false => rejectOpcode
    | true => do
      void (nextByte [])
      rejectWithin mayOverrun left

/-- The length of invalid bytes is not defined, so fetching may go on and fault first. -/
def rejectAny {α : Type} (seen : List Byte) : Sem α :=
  let longest := longestLength seen
  rejectWithin (maxLength <ᵇ longest) (min longest maxLength - seen.length)

/-- Fetch what the parser wants, where it knows the length. -/
def rejectAfter {α : Type} (seen : List Byte) : Parser Unit → Sem α
  | .ret _ => rejectOpcode
  | .tooLong => tooLong
  | .next k => do
    match ← nextByte [] with
    | none => rejectOpcode
    | some x => rejectAfter (seen ++ [x.1]) (k x.1)
  | .invalid | .unmodelled | .mayReject _ _ | .reserved _ _ => rejectAny seen

def reject {α : Type} (seen : List Byte) : Sem α := do
  let d : Dialect :=
    { cpu := ← cpu, mode := (← regs).mode, apxEnabled := false, allSegments := false }
  if ← shows .invalidLengthFree then rejectAny seen else do
    let asBound ← showsIf .evexReadAsBound (!d.cpu.has .avx512f)
    rejectAfter seen (seen.foldl Parser.step (invalidLength d asBound))

/-! ## Fetching an instruction -/

/-- With AMD's address tags on, more segment prefixes may count. APM 2 2.5.2, AMD erratum 1453. -/
def dialectOf (r : Regs) : Sem Dialect := do
  let allSegments ←
    if r.efer.uaie && r.in64BitMode then shows .taggedPrefixesCount else pure false
  pure { cpu := ← cpu, mode := r.mode, apxEnabled := r.cr4.osxsave && r.xcr0.apx
         allSegments := allSegments }

def within {α : Type} (allowed : Bool) (m : Sem α) : Sem α :=
  if allowed then m else stuck .instruction

/-- Feed the parser bytes, advancing the instruction pointer past each. `none` if the code
changed meanwhile. -/
def fetch (allowed : List Byte → Option Instr → Bool) (seen : List Byte) (held : Bytes) :
    Parser Instr → Sem (Option Instr)
  | .ret i => within (allowed seen (some i)) (pure (some i))
  | .unmodelled => stuck .instruction
  | .tooLong => within (allowed seen none) tooLong
  | .invalid => within (allowed seen none) (reject seen)
  | .mayReject d rest => do
    unlessShown d (within (allowed seen none) (reject seen))
    fetch allowed seen held rest
  | .reserved d rest => do
    whenShown d (within (allowed seen none) undefinedOpcode)
    fetch allowed seen held rest
  | .next k => do
    match ← nextByte held with
    | none => pure none
    | some x => fetch allowed (seen ++ [x.1]) x.2 (k x.1)

end X86.Decode
