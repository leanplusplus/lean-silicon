-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Cycle
public import X86.Virt.Svm.GuestInsn
public import X86.Virt.Vmx.GuestInsn
public import X86.Virt.Vmx.Insn
public import X86.Virt.Vmx.Root

/-! The instruction cycle of guests and their hosts, and what a guest does at each entry point. -/

@[expose] public section
namespace X86
open Sem

/-- While GIF is clear, no breakpoint is enabled until the instruction starts to run. Under a
hypervisor the flag may be a virtual one, which does not do that. -/
def Virt.muteBreakpoints : Sem Unit := do
  let mute : Sem Unit := do
    persist (setDue .no)
    modifyRegs fun r => { r with debug.dr7 := .ofBits 0#64 }
  when (← regs).mutesBreakpoints do if (← cpu).has .hypervisor then maybe mute else mute

def Virt.onHost (i : Instr) : Sem Unit :=
  match i with
  | .vmx op => op.exec
  | .svm op => op.exec
  | _ => do if (← regs).virt.isBare then onSvmHost i else VmxRoot.dispatch i

/-- The meaning of an instruction where the processor does not run plainly. -/
def Virt.run (i : Instr) : Sem Unit := do
  let start ← startRegs
  when start.mutesBreakpoints (modifyRegs fun r => { r with debug := start.debug })
  when (!i.isBranchTarget (← regs)) checkEndbranch
  followingBranches i (byGuest (·.run i) (·.run i) (onHost i))
  when (start.efer.svme && start.cpl != (← regs).cpl && !i.switchedTask start (← regs))
    (Sem.forM Vmcb.afterReturn [.es, .ds, .fs, .gs])

/-- A cycle that fetches again leaves no trace. -/
def Virt.runFetched (start : Regs) : Option Instr → Sem Unit
  | none => lift (.exit .resume)
  | some i => i.runWithTrapsAs start (run i)

def Virt.cycleWithin (subset : InstrSet) : Sem Unit := do
  muteBreakpoints
  cycleWith runFetched subset

/-- Run `m` with the current registers as its initial ones. -/
def Virt.afresh (m : Sem Unit) : Sem Unit := do
  let result ← lift (m.run (← cpu) (← regs))
  modifyRegs fun _ => result

/-- A guest does what `run` says, under supervision. A diverted event goes to `arrive` instead. -/
def Virt.asGuest (run : EntryPoint → Sem Unit) : EntryPoint → Sem Unit
  | .instruction => started none (boundary none (afresh (run .instruction)))
  | .exception e => supervised none (delivering (run (.exception e)))
  | .accepted (.diverted x) stopped => started stopped do
    Delivery.afterHiddenExit
    arrive stopped x
  | .accepted e stopped => started stopped (delivering (run (.accepted e stopped)))

end X86
