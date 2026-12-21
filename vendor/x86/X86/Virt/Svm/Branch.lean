-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.StepTrap
public import X86.Machine.Processor
public import X86.Virt.Common

/-! The four branch records, which are followed in guests and in the kernels of their hosts.
Task switches and events other than #DB make them unknown. APM 2 13.1.6 and 15.23. -/

@[expose] public section
namespace X86
open Insn Sem

def Regs.forgetBranches (r : Regs) : Regs := { r with virt.branches := [] }

abbrev Regs.followsBranches (r : Regs) : Bool := r.efer.svme && r.debug.debugCtl.lbr

def Regs.beforeEvent (r : Regs) : Regs := if r.followsBranches then r.forgetBranches else r

/-- The registers from which the work at an entry point starts. -/
def Regs.before (r : Regs) : EntryPoint → Regs
  | .instruction | .exception (.debug _) | .accepted (.diverted _) _ => r
  | _ => r.beforeEvent

namespace Virt

/-- The bits above an address may hold flags. -/
def branchRecord (x : Bits 64) : Sem (Bits 64) := do
  disturb (~~~bitsBelow (← cpu).linearBits) x

def readBranch (k : Nat) : Sem (Bits 64) := do orAny ((← regs).virt.branches.drop k).head?

def branchNumber (index : Bits 32) : Option Nat :=
  (List.range 4).find? (PlatformMsr.lastBranchAndInt.first + · == index.toNat)

/-- Recording exists, and no counter's interrupt can stop it. -/
def recordsSurely : Sem Bool := do
  pure ((← cpu).reports .lbrVirt && !(← regs).debug.debugCtl.toBits.bit 11)

def recordBranch : Sem Unit := do
  let pair ← Sem.mapM branchRecord [(← startRegs).rip, (← regs).rip]
  let sure ← recordsSurely
  setVirt fun v => { v with branches := if sure then pair ++ v.branches.drop 2 else [] }

/-- A far transfer drops the records first. -/
def recordingFar (i : Instr) (m : Sem Unit) : Sem Unit := do
  let next := (← regs).rip
  persist Regs.forgetBranches
  m
  let r ← regs
  let plain := r.rip != next && !i.switchedTask (← startRegs) r
  when (r.debug.debugCtl.lbr && !r.runsPlainly && plain) recordBranch

def recording (i : Instr) (m : Sem Unit) : Sem Unit :=
  match i.control with
  | .near f => do
    m
    when ((← f.taken) || (← showsIf .untakenBranchTraps f.conditional)) recordBranch
  | .farTransfer | .int | .syscall | .sysenter | .int1 | .uiret => recordingFar i m
  | .xbegin | .mwait | .interruptible | .retried | .cfcmov _ | .plain => m

def followingBranches (i : Instr) (m : Sem Unit) : Sem Unit := do
  let r ← regs
  if r.followsBranches then recording i m else m
  when (r.efer.svme != (← regs).efer.svme) (modifyRegs Regs.forgetBranches)

end Virt
end X86
