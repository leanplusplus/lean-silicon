-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Privileged
public import X86.Virt.Svm.AvicAccess

/-! The MSRs that act differently once SVM is on. APM 2 15.23, 15.29.8.2 and 15.29.10. -/

@[expose] public section
namespace X86
open Insn Sem
namespace Virt

def isDoorbell (index : Bits 32) : Sem Bool := do
  pure (index.toNat == AmdMsr.doorbell && (← cpu).has .avic)

/-- The manual defines 8 bits, but tables name processors by 12, which x2AVIC needs. -/
def ringDoorbell (v : Bits 64) : Sem Unit := do
  gpIf (v >>> 32 != 0#64)
  mayGpIf (v >>> 8 != 0#64 && !(← cpu).has .x2avic)
  stuckUnless (v >>> 12 == 0#64)
  unlessShown .apicWriteKeepsBuffer (fence .drain)
  Icr.post .doorbell (.one (v.slice 0 32))

/-- The records exist where VMRUN can swap them. -/
def readBranchMsr (index : Bits 32) (k : Nat) : Sem (Bits 64) := do
  (Msr.ofIndex index).checkPresent
  mayGpIf (!(← cpu).reports .lbrVirt)
  readBranch k

/-- The doorbell and the branch records. -/
def svmMsrs : SystemAccess :=
  { SystemAccess.direct with
    readMsr := fun index => do
      gpIf (← isDoorbell index)
      if index == DebugMsr.debugCtlIndex && (← recordsSurely) then do
        pure (← regs).debug.debugCtl.toBits
      else ((branchNumber index).map (readBranchMsr index)).getD (SystemAccess.direct.readMsr index)
    writeMsr := fun index v => do
      when (branchNumber index).isSome (modifyRegs Regs.forgetBranches)
      if ← isDoorbell index then ringDoorbell v else SystemAccess.direct.writeMsr index v }

/-- The ratio 1, with 32 bits of fraction. APM 2 15.30.5. -/
def unscaled : Bits 64 := 1#64 <<< 32

/-- The product, with its 32 bits of fraction. -/
def scaledBy (ratio v : Bits 64) : Bits 128 := Bits.zext 128 v * Bits.zext 128 ratio

def tscRatio : Sem (Bits 64) := do
  let held ← if (← cpu).has .tscRatio then PlatformMsr.setting AmdMsr.tscRatio else pure none
  pure (held.getD unscaled)

/-- A guest usually sees TSC_ADJUST scaled as an unsigned number, with halves rounded up. -/
def readInGuest (index : Bits 32) : Sem (Bits 64) := do
  let v ← svmMsrs.readMsr index
  if index != TscMsr.tscAdjust.index then pure v else do
    let ratio ← tscRatio
    if ← showsIf .scaledAdjustFree (ratio != unscaled) then anyBits 64
    else pure ((scaledBy ratio v + 1#128 <<< 31).slice 32 64)

/-- A write to a scaled counter is not modelled where it moves TSC_ADJUST. -/
def writeInGuest (index : Bits 32) (v : Bits 64) : Sem Unit := do
  when (index == TscMsr.tsc.index && (← cpu).has .tscAdjust) do
    stuckUnless ((← tscRatio) == unscaled)
  svmMsrs.writeMsr index v

end Virt

def SvmGuest.msrs (g : SvmGuest) : SystemAccess :=
  { Virt.svmMsrs with
    readMsr := fun index =>
      if g.isVirtualMsr index then g.readApicMsr index else Virt.readInGuest index
    writeMsr := fun index v =>
      if g.isVirtualMsr index then g.writeApicMsr index v else Virt.writeInGuest index v }

end X86
