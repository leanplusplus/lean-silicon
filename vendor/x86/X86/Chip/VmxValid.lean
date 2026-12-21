-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Msr.XsaveOffsets
public import X86.Msr.VmxSupport

/-! What holds of the VMX of a real processor. SDM 3C 26.8, 27.2 and 27.4.1, 3D Appendices A
and B. -/

@[expose] public section
namespace X86
open Insn Vmcs

/-- The fields that the manual lists, and whether the processor has them. -/
def CpuModel.listedFields (c : CpuModel) : List (Nat × Bool) :=
  let moreTargets : Run := ⟨cr3Targets + 8, c.vmx.cr3TargetLimit - 4, []⟩
  ((moreTargets :: basicRuns).flatMap Run.fields).map (·, true) ++
    (optionalRuns.flatMap fun x => x.fields.map (·, x.needs.any c.vmx.allows)) ++
    [(injectedData, c.has .fred), (originalData, c.has .fred), (extendedInfo, c.has .apx)]

/-- Fields for system management mode and unused CR3 targets, which a hypervisor may omit. -/
def CpuModel.mayOmit (c : CpuModel) (field : Nat) : Bool :=
  let targets := ((List.range 4).drop c.vmx.cr3TargetLimit).map (cr3Targets + 2 * ·)
  c.has .hypervisor &&
    ([executiveVmcs, guestSmbase, ioRcx, ioRsi, ioRdi, ioRip] ++ targets).contains field

/-- A field keeps all its bits if the processor has it, and none if not. Some processors drop the
reserved bits of segment rights. -/
def CpuModel.keepsListedFields (c : CpuModel) : Bool :=
  c.listedFields.all fun x =>
    c.vmx.kept x.1 == (if x.2 then bitsBelow (width x.1) else 0#64) ||
      (Slot.all.any (guestRights · == x.1) && c.vmx.kept x.1 == definedRights) ||
      (c.mayOmit x.1 && c.vmx.kept x.1 == 0#64)

/-- Controls that load registers of a feature. -/
def swappedFeatures : List (List VmxControl × List Feature) :=
  [([.loadGuestCet, .loadHostCet], [.cetSs, .cetIbt]), ([.loadGuestPkrs, .loadHostPkrs], [.pks]),
   ([.loadUinv, .clearUinv], [.uintr]), ([.loadGuestFred, .loadHostFred, .saveFred], [.fred])]

/-- The MSRs agree with each other, with the features and with the fields. -/
def CpuModel.vmxCoherent (c : CpuModel) : Bool :=
  let x := c.vmx
  let cr0 := Cr0.ofBits x.cr0.required
  [x.basic.slice 0 32 == Bits.zext 32 x.revision, 8 <ᵇ x.regionBytes, x.regionBytes ≤ᵇ pageBytes,
   !x.narrowAddresses, x.memoryType == writeBackType.toNat, x.cr3TargetLimit ≤ᵇ 256,
   (x.cr0 :: x.cr4 :: x.controls.map (·.2)).all fun s => Bits.subsetOf s.required s.allowed,
   Default1Field.all.all fun f =>
     x.capability f.msr ==
       x.capability (if x.hasTrueMsrs then f.trueMsr else f.msr) ||| f.default1,
   Default1Field.all.all fun f => Bits.subsetOf (x.capability f.msr) (f.default1 ||| high32),
   Bits.subsetOf (x.capability VmxMsr.secondary) high32, x.allows .host64, x.allows .guest64,
   swappedFeatures.all fun y => !y.1.any x.allows || y.2.any c.has,
   cr0.pe, cr0.pg, Bits.subsetOf x.cr0.allowed (bitsBelow 32),
   (Cr4.ofBits x.cr4.required).vmxe, Bits.subsetOf x.cr4.allowed (Cr4.implemented c),
   !x.allows .unrestricted || x.savesLongMode,
   !c.has .fred || (x.freeErrorCodes && x.nestedExceptions),
   c.keepsListedFields].all id

/-- What `writer` leaves at VMCLEAR reads back. -/
structure VmxSupport.Reads (reader writer : VmxSupport) : Prop where
  size : reader.regionBytes = writer.regionBytes
  clear : ∀ v old, (reader.read (writer.inRegion (writer.write v old))).launched = false
  fields : ∀ v old field, (reader.read (writer.inRegion (writer.write v old))).get field =
    v.get field &&& writer.kept field &&& reader.kept field

structure CpuModel.ValidVmx (c : CpuModel) : Prop where
  coherent : c.vmxCoherent
  listed : ∀ field, c.vmx.hasField field → (field, true) ∈ c.listedFields
  onlyCleared : ∀ image, (c.vmx.read image).launched = false →
    ∃ v old, c.vmx.inRegion image = c.vmx.inRegion (c.vmx.write v old)
  onlyKept : ∀ image field, Bits.subsetOf ((c.vmx.read image).get field) (c.vmx.kept field)

end X86
