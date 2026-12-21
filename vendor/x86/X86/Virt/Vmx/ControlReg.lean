-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Report

/-! Control registers in a guest. The host owns some bits of CR0 and CR4, and CR8 may live in
memory. SDM 3C 28.1.3, 28.3, 32.1.2, 32.3 and 32.7. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- SDM 3C 26.8. -/
def checkFixed (cr0Bits v : Bits 64) : ControlReg → Sem Unit
  | .cr0 => do gpIf (!(← cpu).vmx.cr0.admits cr0Bits v)
  | .cr4 => do gpIf (!(← cpu).vmx.cr4.admits everyBit v)
  | .cr2 | .cr3 | .cr8 => pure ()

namespace VmxGuest
variable (g : VmxGuest)

def guestHostMask : ControlReg → Bits 64
  | .cr0 => g.vmcs.get cr0Mask
  | .cr4 => g.vmcs.get cr4Mask
  | .cr2 | .cr3 | .cr8 => 0#64

/-- What the guest reads in the bits that the host owns. -/
def readShadow : ControlReg → Bits 64
  | .cr0 => g.vmcs.get cr0Shadow
  | .cr4 => g.vmcs.get cr4Shadow
  | .cr2 | .cr3 | .cr8 => 0#64

def seen (cr : ControlReg) (real : Bits 64) : Bits 64 :=
  selectBits (g.guestHostMask cr) (g.readShadow cr) real

def cr3TargetValues : List (Bits 64) :=
  (List.range (g.vmcs.get cr3TargetCount).toNat).map fun k => g.vmcs.get (cr3Targets + 2 * k)

def writeExits (v : Bits 64) : ControlReg → Bool
  | .cr3 => g.vmcs.has .cr3LoadExiting && !g.cr3TargetValues.contains v
  | .cr8 => g.vmcs.has .cr8LoadExiting
  | cr => g.seen cr v != v

def readExits : ControlReg → Bool
  | .cr3 => g.vmcs.has .cr3StoreExiting
  | .cr8 => g.vmcs.has .cr8StoreExiting
  | .cr0 | .cr2 | .cr4 => false

def shadowsTpr (cr : ControlReg) : Bool := cr.number == 8 && g.vmcs.has .tprShadow

def updateApic (m : Sem VmxGuest) : Sem Unit := do setGuest (← g.changingApic m)

def writeTpr (v : Bits 64) : Sem Unit := do
  gpIf (v >>> 4 != 0#64)
  let bits := if ← shows .virtualTprNarrow then 32 else 64
  g.updateApic do
    storePhysical g.vmcs.virtualTpr (Bits.zext bits (v <<< 4))
    g.virtualizeTpr
  unlessShown .cr8WriteKeepsBuffer serialize

/-- The notification of SENDUIPI goes through the virtual APIC. SDM 3C 32.7. -/
def notifyVirtually (d : Upid) : Sem Unit :=
  let low := Bits.zext 32 d.notificationVector
  g.updateApic do
    if g.vmcs.has .apicAccesses then do
      g.apic.write VirtualApic.icrHigh (d.slice 40 8 ++ 0#24)
      g.apic.write VirtualApic.icrLow low
      g.sendToOther false low (d.field 40 8)
    else do
      storePhysical (g.apic + VirtualApic.icrLow) (d.slice 32 32 ++ low)
      g.sendToOther false low (d.field 32 32)

def readCr (x : ExitReport) (cr : ControlReg) : Sem (Bits 64) := do
  when (g.readExits cr) (exitWith VmxExit.controlReg x)
  if g.shadowsTpr cr then do pure (Bits.zext 64 (← loadPhysical 8 g.vmcs.virtualTpr) >>> 4)
  else do pure (g.seen cr (cr.read (← regs)))

/-- The value with the host's bits kept. -/
def allowedValue (cr : ControlReg) (v : Bits 64) : Sem (Bits 64) := do
  let merged := selectBits (g.guestHostMask cr) (cr.read (← regs)) v
  checkFixed g.vmcs.checkedInCr0 merged cr
  pure merged

def writeCr (x : ExitReport) (cr : ControlReg) (v : Bits 64) : Sem Unit := do
  when (g.writeExits v cr) (exitWith VmxExit.controlReg x)
  if g.shadowsTpr cr then g.writeTpr v else do cr.write (← g.allowedValue cr v)

/-- CLTS and LMSW exit if they would change what the host shows. -/
def changeCr0 (x : Sem ExitReport) (f : Cr0 → Cr0) : Sem Unit := do
  let shown := Cr0.ofBits (g.readShadow .cr0)
  when (((f shown).toBits ^^^ shown.toBits) &&& g.guestHostMask .cr0 != 0#64) do
    exitWith VmxExit.controlReg (← x)
  let v ← g.allowedValue .cr0 (f (← regs).cr0).toBits
  modifyRegs fun r => { r with cr0 := .ofBits v }

def lmswReport (v : Bits 16) : RegMem .b16 → Sem ExitReport
  | .reg _ => pure (.value (Bits.zext 64 (v ++ 0x30#16)))
  | .mem a => do
    pure ⟨Bits.zext 64 (v ++ 0x70#16), some (← linearPart a 0 2 .read), [], []⟩

end VmxGuest
end X86
