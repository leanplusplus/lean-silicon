-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.ControlReg

/-! MSRs and the time-stamp counter in a guest. SDM 3C 27.6.9, 28.1.3 and 28.3, APX 6.49 and
6.69. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VirtualApic

namespace VmxGuest
variable (g : VmxGuest)

def tsc (host : Bits 64) : Bits 64 :=
  let scaled := (Bits.zext 128 host * Bits.zext 128 (g.vmcs.get tscMultiplier)).slice 48 64
  if !g.vmcs.has .tscOffsetting then host
  else (if g.vmcs.has .tscScaling then scaled else host) + g.vmcs.get tscOffset

def tscMsr : Sem (Bits 64) := do
  let tsc ← TscMsr.tsc.read
  if ← showsIf .tscMsrUnscaled (g.vmcs.has .rdtscExiting && g.vmcs.has .tscOffsetting) then
    anyOf tsc [tsc + g.vmcs.get tscOffset]
  else pure (g.tsc tsc)

/-- The register of the virtual APIC behind an MSR. SDM 3C 32.5. -/
def apicOffset (index : Bits 32) : Option Nat :=
  if g.vmcs.has .x2apicMode && ApicMsr.inRange index then some (ofMsr index) else none

/-- The bits that a write may set, and its effect. -/
def apicWrites (v : Bits 64) : List (Nat × Bits 64 × Sem VmxGuest) :=
  let toSelf := if v.field 4 4 == 0 then pure (g.owing VmxExit.apicWrite selfIpi)
    else g.virtualizeSelfIpi (v.slice 0 8)
  let toOther := g.sendToOther false (v.slice 0 32) (v.field 32 32)
  (tpr, 0xFF#64, g.virtualizeTpr) ::
    (if g.delivers then [(eoi, 0#64, g.virtualizeEoi), (selfIpi, 0xFF#64, toSelf)] else []) ++
    if g.vmcs.has .ipiVirtualization then [(icrLow, ApicMsr.icrBits, toOther)] else []

def readOwnMsr (index : Bits 32) : Sem (Bits 64) :=
  if index == TscMsr.tsc.index then g.tscMsr
  else if g.vmcs.shadowsMsr index then pure (g.vmcs.get specCtrlShadow)
  else (Msr.ofIndex index).read

/-- Under interrupt delivery, a read of the virtual PPR gives `priority`, usually without the four
bytes above it. -/
def readMsr (index : Bits 32) : Sem (Bits 64) :=
  match (g.apicOffset index).filter fun x => x == tpr || g.vmcs.has .apicRegisters with
  | some offset => do
    checkLeases
    let x ← loadPhysical 64 (g.apic + offset)
    let level := Bits.zext 64 g.priority
    if offset != ppr || !g.delivers then pure x
    else do return if ← shows .virtualPprInPage then x &&& high32 ||| level else level
  | none => g.readOwnMsr index

def writeOwnMsr (index : Bits 32) (v : Bits 64) : Sem Unit := do
  let msr := Msr.ofIndex index
  checkTracing index
  if g.vmcs.shadowsMsr index then do
    msr.write (selectBits (g.vmcs.get specCtrlMask) (← msr.read) v)
    g.setField specCtrlShadow v
  else when (index.toNat != IntelMsr.biosUpdateTrigger) (keepingTimer (msr.write v))

def writeMsr (index : Bits 32) (v : Bits 64) : Sem Unit :=
  match (g.apicWrites v).find? (some ·.1 == g.apicOffset index) with
  | some x => do
    gpIf (!Bits.subsetOf v x.2.1)
    g.updateApic do
      storePhysical (g.apic + x.1) v
      x.2.2
  | none => g.writeOwnMsr index v

/-- The bits for reads come first, then those for writes. -/
def msrExits (first : Nat) (index : Bits 32) : Sem Bool :=
  match (msrPlace [0, 0xC0000000] index).filter fun _ => g.vmcs.has .useMsrBitmaps with
  | some k => mapBit (g.vmcs.get msrBitmaps) (first + k)
  | none => pure true

def readOrExit (code : Nat) (x : ExitReport) (index : Bits 32) : Sem (Bits 64) := do
  if ← g.msrExits 0 index then exitWith code x else g.readMsr index

def exitOnWrite (code : Nat) (x : ExitReport) (index : Bits 32) : Sem Unit := do
  when (← g.msrExits 0x4000 index) (exitWith code x)

def writeOrExit (code : Nat) (x : ExitReport) (index : Bits 32) (v : Bits 64) : Sem Unit := do
  g.exitOnWrite code x index
  g.writeMsr index v

def namedMsr (index : Bits 32) (data : Gpr) : ExitReport :=
  (ExitReport.value (Bits.zext 64 index)).adding (OperandInfo.register .reg1 data)

/-- The length of these instructions is not promised. -/
def listReport (index : Bits 32) (details : VmcsFields) : Sem ExitReport := do
  pure ⟨Bits.zext 64 index, none, [], (instructionLength, ← anyWithin (bitsBelow 32)) :: details⟩

def readListed (index : Bits 32) : Sem (Bits 64) := do
  g.readOrExit VmxExit.rdmsrlist (← listReport index []) index

/-- The guest as the earlier items of an MSR list left it. -/
def latest : Sem VmxGuest := do
  match (← regs).virt.mode with
  | .vmxGuest x => pure x
  | _ => pure g

/-- A write to the virtual APIC that exits afterwards is not modelled. -/
def writeListed (index : Bits 32) (v : Bits 64) : Sem Unit := do
  g.exitOnWrite VmxExit.wrmsrlist (← listReport index [(msrData, v)]) index
  (← g.latest).writeMsr index v
  stuckUnless (← g.latest).trapExit.isNone

def requireBitmaps (code : Nat) : Sem Unit :=
  when (!g.vmcs.has .useMsrBitmaps) do exitWith code (← listReport 0#32 [])

def readUserMsr (dst : Gpr) (operand : RegImm .b64) : Sem Unit := do
  let index ← userMsr operand false
  setGpr dst (← g.readOrExit VmxExit.urdmsr (namedMsr index dst) index)

def writeUserMsr (operand : RegImm .b64) (src : Gpr) : Sem Unit := do
  let index ← userMsr operand true
  g.exitOnWrite VmxExit.uwrmsr (namedMsr index src) index
  requireUserWritable index
  g.writeMsr index (← gpr src)

end VmxGuest
end X86
