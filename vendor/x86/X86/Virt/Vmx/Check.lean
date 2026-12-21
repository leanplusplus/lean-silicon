-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.DebugReg
public import X86.Virt.Vmx.Swap

/-! What the checks of a VM entry share. No modelled state is in system management mode, in SEAM
or tracing. SDM 3C 29.2 and 29.3.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt

/-- Where the first part holds, so must all the rest. -/
abbrev EntryRules := List (Bool × List Bool)

def EntryRules.results (rules : EntryRules) : List Bool :=
  rules.flatMap fun x => x.2.map (!x.1 || ·)

def EntryRules.hold (rules : EntryRules) : Bool := rules.results.all id

def EntryRules.noWorseThan (now before : EntryRules) : Bool :=
  now.length == before.length && (now.results.zip before.results).all fun x => x.1 || !x.2

/-- A check, and the number that reports its failure. -/
structure EntryCheck where
  number : Nat
  passes : Sem Bool

namespace EntryCheck

def firstFailure : List EntryCheck → Sem (Option Nat)
  | [] => pure none
  | x :: rest => do if ← x.passes then firstFailure rest else pure (some x.number)

def anyFailure (checks : List EntryCheck) : Sem (Option Nat) := do
  let k ← anyUpTo (checks.length - 1)
  firstFailure (checks.drop k ++ checks.take k)

end EntryCheck

/-- The bits of DEBUGCTL for branch messages and for freezing counters. SDM 4 Table 2-2. -/
def tracingBits (c : CpuModel) : Sem (Bits 64) := do
  let freezes := c.modelLeaf.ecx.bit 15 && 1 <ᵇ c.counterVersion
  let inSmm ← PlatformMsr.freezesInSmm
  let stores := if c.modelLeaf.edx.bit 21 then bitsAt [6, 7, 8, 9, 10] else 0#64
  pure (stores ||| Bits.ofFlags 64 [(11, freezes), (12, freezes), (14, inSmm)])

/-- May fault if IA32_MISC_ENABLE has turned off what `v` turns on. -/
def VmcsRegister.checkSwitch (v : Bits 64) : VmcsRegister → Sem Unit
  | efer => when (Efer.known v).nxe do mayGpIf (← MsrSwitch.noExecuteOff.applies)
  | _ => pure ()

/-- Faults if the register cannot hold `v`. -/
def VmcsRegister.admit (c : CpuModel) (v : Bits 64) : VmcsRegister → Sem Unit
  | dr7 => DebugReg.checkUpperDr7 v
  | pkrs => gpIf (v >>> 32 != 0#64)
  | debugCtl => do (DebugMsr.debugCtlRule c.asReported).admit (v &&& ~~~(← tracingBits c))
  | pat => gpIf (!PagingMsr.validPat v)
  | efer => do
    (MsrRule.control (Efer.implemented c.asReported) (Efer.implemented c)).admit v
    checkSwitch v efer
  | ssp => gpIf (v.field 0 2 != 0)
  | uinv => gpIf (v >>> 8 != 0#64)
  | cet reg => reg.admit c v
  | fred reg => gpIf (!reg.valid c v)
  | platform index => do
    let rule ← orStuck (← PlatformMsr.described (Bits.ofNat 32 index))
    let bits := ((← loadableBits c).lookup index).getD (0#64, ~~~rule.reserved)
    (MsrRule.control (rule.writable ||| bits.1) bits.2).admit v
    when (index == IntelMsr.bndcfgs && !c.canonical v) do
      gpIf !(← showsIf .boundsBaseUnchecked (c.canonical (v.sshiftRight 1)))

namespace Vmcs
variable (v : Vmcs) (c : CpuModel)

def agrees (fields : List Nat) (w : Vmcs) : Bool := fields.all fun f => v.get f == w.get f

/-- What was loaded or saved before is accepted again, unless IA32_MISC_ENABLE now forbids it. -/
def loadable (left : Option Vmcs) (rows : List (VmxControl × VmcsRegister.Places)) : Sem Bool :=
  let known := fun f => left.any fun w => v.agrees [f] w && ((w.select rows).lookup f).isSome
  onFault (do
    Sem.forM (fun x => if known x.1 then x.2.checkSwitch (v.get x.1) else x.2.admit c (v.get x.1))
      (v.select rows)
    pure true) fun _ => pure false

def fits (bits field : Nat) : Bool := v.get field >>> bits == 0#64

def canonical (field : Nat) : Bool := c.canonical (v.get field)

/-- NW and CD are not loaded. Bits 61 and 62 of CR3 turn on address masking (LAM). -/
def controlRegsValid (checked : Bits 64) (cr0 cr3 cr4 : Nat) : Bool :=
  c.vmx.cr0.admits (checked &&& ~~~bitsAt [29, 30]) (v.get cr0) &&
    c.vmx.cr4.admits everyBit (v.get cr4) &&
    (!(Cr4.ofBits (v.get cr4)).cet || (Cr0.ofBits (v.get cr0)).wp) &&
    c.aligned 0 (v.get cr3 &&& ~~~c.bitsFor [(61, .lam), (62, .lam)])

/-- Every control that is allowed to differ from its default and does so is in `known`.
SDM 3D A.2. -/
def usesOnly (known : List VmxControl) : Bool :=
  c.vmx.controls.all fun x =>
    let usual := ((Default1Field.all.find? (·.field == x.1)).map (·.default1)).getD 0#64
    let named := bitsAt ((known.filter (·.field == x.1)).map (·.bit))
    !v.counts x.1 ||
      Bits.subsetOf ((v.get x.1 ^^^ usual) &&& x.2.allowed &&& ~~~x.2.required) named

end Vmcs
end X86
