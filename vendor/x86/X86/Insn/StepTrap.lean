-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.Branch
public import X86.Insn.General.StringInstr
public import X86.Insn.System.WaitInstr
public import X86.Syntax.Instr

/-! Debug traps that follow an instruction. -/

@[expose] public section
namespace X86
open Insn Sem

/-- The choice under which a breakpoint on the operands is inexact. -/
def Instr.trapChoice : Instr → Choice
  | .string s => if s.single then .plainTrapsInexact else .debugTrapsInexact
  | .port _ | .cache (.clzero _ _) | .state (.fxrstor _ _) | .state (.xrstor _ _ _)
  | .move (.enqcmd _ _ _) | .system (.urdmsr _ _) | .system (.uwrmsr _ _) | .system (.ptwrite _ _)
  | .wait _ | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _ | .confidential _ => .debugTrapsInexact
  | .far .into | .far (.bound _ _ _) | .segment (.arpl _ _) => .plainTrapsInexact
  | .far _ | .flag _ | .segment _ | .cache _ | .system _ | .privileged _ => .systemTrapsInexact
  | _ => .plainTrapsInexact

/-- The kinds of instruction that stepping tells apart. -/
inductive Insn.ControlKind
  | near (i : Branch)
  /-- Far JMP, CALL or RET, IRET, ERETS or ERETU. -/
  | farTransfer
  /-- INT n, INT3 or INTO. -/
  | int
  /-- SYSCALL or SYSRET. -/
  | syscall
  /-- SYSENTER or SYSEXIT. -/
  | sysenter
  /-- It is itself a debug exception, so no held trap follows it. -/
  | int1
  | uiret
  | xbegin
  | mwait
  /-- It may stop to let an interrupt in. -/
  | interruptible
  /-- It may run again before it is done. -/
  | retried
  | cfcmov (cond : Cond)
  | plain

def Instr.control : Instr → ControlKind
  | .branch i => .near i
  | .far (.jmpFar _ _) | .far (.callFar _ _) | .far (.retFar _ _) | .far (.iret _)
  | .privileged .erets | .privileged .eretu => .farTransfer
  | .far (.int _) | .far .int3 | .far .into => .int
  | .far .syscall | .privileged (.sysret _) => .syscall
  | .far .sysenter | .privileged (.sysexit _) => .sysenter
  | .far .int1 => .int1
  | .uintr .uiret => .uiret
  | .tsx (.xbegin _) => .xbegin
  | .wait .mwait | .wait .mwaitx => .mwait
  | .segment (.movToSeg .ss _) | .segment (.popSeg _ .ss) | .privileged .wbinvd
  | .privileged .wbnoinvd | .privileged .repneWbinvd =>
    .interruptible
  | .privileged .tlbsync | .simdFloat _ | .simdCompare _ | .simdMove (.vmaskmovStore _ _ _ _ _) =>
    .retried
  | .move (.cfcmovcc cond _ _) => .cfcmov cond
  | _ => .plain

/-- Apart from LTR and VMLOAD, only a task switch changes TR. -/
def Instr.switchedTask (start now : Regs) : Instr → Bool
  | .privileged (.ltr _) | .svm (.vmload _) => false
  | _ => now.tr.selector.index != start.tr.selector.index

/-- Whether a trap follows an instruction that starts or ends with TF set: usually if it starts
so. A second load of SS, or a cache flush, that stops to let an interrupt in may or may not trap.
One that runs again traps once it is done. SDM 3B 20.3.1.4, APM 2 13.1.4, APX 4.2.8. -/
def Instr.singleStepTrap (start : Regs) (i : Instr) : Sem Bool := do
  let before := start.systemFlags.tf
  let after := (← regs).systemFlags.tf
  let restarts := (← regs).rip == start.rip
  let postponed := before && !after && start.interruptShadow == .movSs && !start.cr4.fred
  if i.switchedTask start (← regs) then do
    if (← quirk .taskSwitchEndsStep) && start.interruptShadow != .movSs then pure false
    else showsBare .taskEffectsFree
  else match i.control with
    | .int | .syscall => if postponed then shows .heldStepTraps else pure after
    | .sysenter | .int1 => pure after
    | .interruptible => if before && restarts then anyBool else pure before
    | .retried => pure (before && !restarts)
    | .xbegin => do return before && !(← showsIf .xbeginSkipsStep (start.interruptShadow != .movSs))
    | .mwait => do return before && !(← skipsDebug)
    | .cfcmov cond => if before && !cond.holds start.flags then anyBool else pure before
    | .near _ | .farTransfer | .uiret | .plain => pure before

/-- The same when only branches are stepped. System calls and their returns usually count and
INT does not, but may if it switches tasks or CR4.VME may redirect it. Entries under FRED never do.
SDM 3A 8.3.3, 3B 20.4.3, APM 2 13.1.6. -/
def Instr.branchStepTrap (start : Regs) (i : Instr) : Sem Bool :=
  let fred := start.cr4.fred && start.efer.lma
  match i.control with
  | .near f => do
    let d := if start.trapPending then Choice.untakenBranchTrapsIfHeld else .untakenBranchTraps
    if ← f.taken then pure true else showsIf d f.conditional
  | .farTransfer | .int1 => i.singleStepTrap start
  | .int => do
    if i.switchedTask start (← regs) then showsBare .taskEffectsFree
    else if start.inV86Mode && start.cr4.vme then anyBool
    else showsIf .kernelBranchStepFree (!fred)
  | .syscall | .sysenter =>
    if fred then pure false else do usually .kernelBranchStepFree (← i.singleStepTrap start)
  | .uiret | .xbegin => anyBool
  | .mwait | .interruptible | .retried | .cfcmov _ | .plain => pure false

def Instr.writesMsr : Instr → Bool
  | .privileged .wrmsr | .privileged .wrmsrns | .privileged .wrmsrlist
  | .privileged (.wrmsrnsImm _ _) => true
  | _ => false

/-- With TF set, an MSR write that flips DEBUGCTL.BTF may trap or not. -/
def Instr.stepTrap (start : Regs) (i : Instr) : Sem Bool := do
  let now ← regs
  if !start.systemFlags.tf && !now.systemFlags.tf then pure false
  else if i.writesMsr && now.debug.debugCtl.btf != start.debug.debugCtl.btf then anyBool
  else if start.debug.debugCtl.btf then i.branchStepTrap start
  else i.singleStepTrap start

end X86
