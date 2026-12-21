-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! Families of server processors, each named by the CPUID signature of one part. Other products
that report the same model are not members. -/

@[expose] public section
namespace X86

inductive Chip
  /-- Xeon: Skylake-SP, Cascade Lake-SP, Ice Lake-SP, Sapphire and Emerald Rapids, and Granite
  Rapids-SP or -AP. -/
  | skylake | cascadeLake | iceLake | sapphireRapids | emeraldRapids | graniteRapids
  /-- EPYC 7001, 7002, 7003, 9004 and 9005, without the parts with dense cores. -/
  | zen1 | zen2 | zen3 | zen4 | zen5
  deriving DecidableEq

def Vendor.chips : Vendor → List Chip
  | .intel => [.skylake, .cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids]
  | .amd => [.zen1, .zen2, .zen3, .zen4, .zen5]

def Chip.isIntel (c : Chip) : Bool := Vendor.intel.chips.contains c

/-- Some features that change results even if CPUID hides them. `measured` fixes only these. -/
def Vendor.chipFeatures : Vendor → List Feature
  | .intel => [.bmi1, .x87DataOnException, .x87NoSelectors]
  | .amd => [.bmi1, .x87PointersZeroed, .misalignedSse]

/-- The family, model and stepping of that part, as CPUID reports them. -/
def Chip.signature : Chip → Bits 32
  | .skylake => 0x50654#32
  | .cascadeLake => 0x50657#32
  | .iceLake => 0x606A6#32
  | .sapphireRapids => 0x806F8#32
  | .emeraldRapids => 0xC06F2#32
  | .graniteRapids => 0xA06D1#32
  | .zen1 => 0x800F12#32
  | .zen2 => 0x830F10#32
  | .zen3 => 0xA00F11#32
  | .zen4 => 0xA10F11#32
  | .zen5 => 0xB00F21#32

/-- The signature fits the family, as do those of other products with the same model. Steppings
matter only for Skylake (up to 4) and Cascade Lake (5 to 7). -/
def Chip.includes (c : Chip) (reported : Bits 32) : Bool :=
  reported >>> 4 == c.signature >>> 4 && (c != .skylake || reported.field 0 4 ≤ᵇ 4)
    && (c != .cascadeLake || [5, 6, 7].contains (reported.field 0 4))

end X86
