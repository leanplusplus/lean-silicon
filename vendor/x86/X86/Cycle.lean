-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Decoder
public import X86.Decode.Extent
public import X86.Insn.Instr
public import X86.Insn.StepTrap
public import X86.Fetch

/-! One instruction cycle: fetch bytes at the instruction pointer, decode them, and run. -/

@[expose] public section
namespace X86
open Decode Sem

/-- A virtual interrupt is both pending and enabled. SDM 3A 2.3, 3B 23.3.2 and 23.4 and APM 2 8.10
differ on when this faults, so the test is wide. -/
def virtualInterruptDue (r : Regs) : Bool :=
  r.systemFlags.vif && r.systemFlags.vip && r.inUserMode
    && (r.cr4.pvi || (r.cr4.vme && !r.in64BitMode))

def virtualInterruptChoice (r : Regs) : Choice :=
  if r.inV86Mode && !r.cr4.vme then .pviCoversV86
  else if !r.inV86Mode && !r.cr4.pvi then .vmeCoversProtectedMode
  else .vipFaults

/-- The fault for a virtual interrupt comes after a trap that is due. -/
def beforeFetch (r : Regs) : Sem Unit := do
  let trapFirst := r.trapDue && r.interruptShadow == .none
  whenShownIf (virtualInterruptChoice r) (virtualInterruptDue r && !trapFirst) gp
  checkBreakpoints

/-- Raise the single-step trap if the instruction asks for it. A load of SS postpones it. -/
def singleStep (i : Instr) (start : Regs) : Sem Unit := do
  when ((← i.stepTrap start) && (← regs).interruptShadow != .movSs) singleStepTrap

/-- Run a fetched instruction as `m`. The instruction pointer is past its last byte. -/
def Instr.runWithTrapsAs (start : Regs) (i : Instr) (m : Sem Unit) : Sem Unit := do
  modifyRegs fun r =>
    { r with rip := r.addressWidth.wrap r.rip, interruptShadow := .none, systemFlags.rf := false }
  watchingAccesses i.trapChoice m
  singleStep i start

def Instr.runWithTraps (start : Regs) (i : Instr) : Sem Unit := i.runWithTrapsAs start i.run

/-- Run what was fetched, or end the cycle with nothing done so that the next fetches again. -/
def runFetched (start : Regs) : Option Instr → Sem Unit
  | none => modifyRegs fun r => { r with rip := start.rip }
  | some i => i.runWithTraps start

/-- The encodings a machine handles, given the starting registers, the bytes fetched and the
instruction they encode, or `none` if they encode nothing. -/
abbrev InstrSet := Regs → List Byte → Option Instr → Bool

/-- One cycle, stuck on encodings outside `subset`. `run` executes what was fetched. -/
def cycleWith (run : Regs → Option Instr → Sem Unit) (subset : InstrSet) : Sem Unit := do
  let start ← regs
  beforeFetch start
  run start (← fetch (subset start) [] [] (decode (← dialectOf start)))

def cycleWithin (subset : InstrSet) : Sem Unit := cycleWith runFetched subset

def instructionCycle : Sem Unit := cycleWithin fun _ _ _ => true

end X86
