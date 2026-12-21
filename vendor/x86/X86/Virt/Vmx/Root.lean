-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Msr

/-! Instructions that are restricted in VMX root operation. SDM 3C 26.8. -/

@[expose] public section
namespace X86
open Insn Sem
namespace VmxRoot
open Insn.SystemAccess

def access : SystemAccess :=
  { direct with
    writeCr := fun cr v => do
      checkFixed everyBit v cr
      direct.writeCr cr v
    changeCr0 := fun f v => do
      checkFixed everyBit (f (← regs).cr0).toBits .cr0
      direct.changeCr0 f v
    writeMsr := fun index v => do
      checkTracing index
      direct.writeMsr index v }

def dispatch (i : Instr) : Sem Unit :=
  match i with
  | .privileged k => k.runWith access
  | .confidential .tdcall => ud
  | _ => i.dispatch

end VmxRoot
end X86
