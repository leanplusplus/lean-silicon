-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.CheckControls

/-! Checks on the host's state, and the error that a failed entry reports. SDM 3C 29.2. -/

@[expose] public section
namespace X86
open Insn Sem Virt VmxError

namespace Vmcs
variable (v : Vmcs) (c : CpuModel)

/-- Canonical in the paging mode that an exit enters. SDM 3A 4.5.2. -/
def hostRipFits (r : Regs) : Bool :=
  Segmentation.canonical { r with cr4 := .ofBits (v.get hostCr4) } (v.get hostRip)

def hostRules (r : Regs) : EntryRules :=
  let long := v.has .host64
  let cr4 := Cr4.ofBits (v.get hostCr4)
  let efer := Efer.known (v.get hostEfer)
  [(true,
     [v.controlRegsValid c everyBit hostCr0 hostCr3 hostCr4,
      [hostSysenterEsp, hostSysenterEip, hostFsBase, hostGsBase, hostTrBase, hostGdtrBase,
       hostIdtrBase].all (v.canonical c),
      (hostTrSelector :: Seg.all.map hostSelector).all fun f => (v.get f).field 0 3 == 0,
      v.get (hostSelector .cs) != 0#64, v.get hostTrSelector != 0#64]),
   (v.has .loadHostEfer, [efer.lma == long, efer.lme == long]),
   (long, [cr4.pae, v.hostRipFits r]),
   (!long, [v.get (hostSelector .ss) != 0#64, !cr4.pcide, !cr4.fred, v.fits 32 hostRip]),
   (v.has .loadHostCet && long, [v.canonical c hostSsp]),
   (v.has .loadHostCet && !long, [v.fits 32 hostCet, v.fits 32 hostSsp])]

def sizesAgree (r : Regs) : Bool :=
  v.has .host64 == r.efer.lma && (r.efer.lma || !v.has .guest64)

/-- The error number of a check that fails. -/
def entryError (left : Option Vmcs) : Sem (Option Nat) := do
  let c ← cpu
  let r ← regs
  stuckUnless (v.usesOnly c (VmxControl.modelled ++ VmxControl.checkedOnly))
  whenShownIf .entryTrimsTpr (v.hasVirtualTpr c) (storePhysical (v.virtualTpr + 1) 0#24)
  let sizesAreHost ← showsIf .sizesAreHostState !v.sizesAgree r
  let low := v.set secondaryExitControls (v.get secondaryExitControls &&& ~~~high32)
  let narrow ← showsIf .exitControlsNarrow !v.fits 32 secondaryExitControls
  let checked := if narrow then low else v
  EntryCheck.anyFailure
    [⟨invalidControls,
      pure (checked.controlRules c ++ v.msrListRules c ++ v.injectionRules c).hold⟩,
     ⟨invalidControls, v.thresholdReached c left⟩,
     ⟨if sizesAreHost then invalidHost else invalidControls, pure (v.sizesAgree r)⟩,
     ⟨invalidHost, pure (v.hostRules c r).hold⟩,
     ⟨invalidHost, v.loadable c left VmcsRegister.loadedAtExit⟩]

end Vmcs
end X86
