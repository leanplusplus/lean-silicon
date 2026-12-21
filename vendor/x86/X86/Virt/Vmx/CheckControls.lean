-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Check

/-! Checks on the controls. SDM 3C 29.2.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt

namespace Vmcs
variable (v : Vmcs) (c : CpuModel)

def settingsAllowed : Bool :=
  c.vmx.controls.all fun x => !v.counts x.1 || x.2.admits everyBit (v.get x.1)

def pages : List (VmxControl × List Nat) :=
  [(.ioBitmaps, [ioBitmapA, ioBitmapB]), (.useMsrBitmaps, [msrBitmaps]),
   (.tprShadow, [virtualApic]), (.apicAccesses, [apicAccess]), (.pml, [pmlAddress]),
   (.subPageWrites, [subPageTable]), (.eptpSwitching, [eptpList]),
   (.shadowing, [vmreadBitmap, vmwriteBitmap]), (.eptViolationVe, [veInformation]),
   (.pasidTranslation, [lowPasidDirectory, highPasidDirectory])]

/-- Any control on the left needs all those on the right. -/
def needed : List (List VmxControl × List VmxControl) :=
  [([.virtualNmis], [.nmiExiting]), ([.nmiWindow], [.virtualNmis]),
   ([.x2apicMode, .apicRegisters, .interruptDelivery, .ipiVirtualization], [.tprShadow]),
   ([.interruptDelivery], [.interruptExiting]),
   ([.postedInterrupts], [.interruptDelivery, .acknowledge]),
   ([.pml, .unrestricted, .modeBasedExecute, .subPageWrites, .tracePhysical, .pebsPhysical, .hlat,
     .pagingWrite, .pagingVerification, .eptpSwitching], [.ept]),
   ([.tracePhysical], [.loadRtitCtl, .clearRtitCtl]), ([.apicTimer], [.interruptDelivery]),
   ([.saveTimer], [.preemption])]

/-- The address is aligned, and so many bytes further on is still an address. -/
def reaches (zeros field bytes : Nat) : Bool :=
  c.aligned zeros (v.get field) && (v.get field).toNat + bytes <ᵇ 2 ^ c.physBits

def msrLists : List (Nat × Nat) :=
  [(exitMsrStore, exitMsrStoreCount), (exitMsrLoad, exitMsrLoadCount),
   (entryMsrLoad, entryMsrLoadCount)]

def msrListRules : EntryRules :=
  msrLists.map fun x =>
    (v.get x.2 != 0#64, [v.reaches c 4 x.1 (16 * (v.get x.2).toNat - 1)])

def controlRules : EntryRules :=
  [(true,
     [v.settingsAllowed c, (v.get cr3TargetCount).toNat ≤ᵇ c.vmx.cr3TargetLimit,
      (v.select pages).all fun f => c.aligned 12 (v.get f),
      !v.has .enterSmm, !v.has .endDualMonitor]),
   (v.has .tprShadow && !v.has .interruptDelivery, [v.fits 4 tprThreshold]),
   (v.has .x2apicMode, [!v.has .apicAccesses]),
   (v.has .postedInterrupts, [v.fits 8 notificationVector, c.aligned 6 (v.get postedDescriptor)]),
   (v.has .ipiVirtualization, [v.reaches c 3 pidPointerTable (8 * (v.get lastPidPointer).toNat)]),
   (v.has .enableVpid, [v.get vpid != 0#64]),
   (v.has .ept, [c.acceptsEptPointer (v.get eptPointer)]),
   (v.has .tscScaling, [v.get tscMultiplier != 0#64]),
   (v.has .hlat, [c.aligned 12 (v.get hlatPointer &&& ~~~bitsAt [3, 4])]),
   (v.has .apicTimer, [!v.has .rdtscExiting, v.fits 8 timerVector])] ++
  needed.map fun x => (x.1.any v.has, x.2.map v.has)

def injectionRules : EntryRules :=
  let e := v.injected
  let vector := e.vector.toNat
  let length := (v.get injectedLength).toNat
  let exception := v.injects [.hardwareException]
  let mayPush := exception && (!v.has .unrestricted || v.cr0.pe)
  let systemCall := v.injects [.other] && vector != 0
  let software := v.injects [.softwareInterrupt, .privilegedException, .softwareException]
  [(e.valid, [!v.injects [.reserved], Bits.subsetOf (v.get injectedEvent) 0x80002FFF#64]),
   (v.injects [.nmi], [vector == 2]),
   (exception, [vector ≤ᵇ 31]),
   (v.injectsMonitorTrap, [c.vmx.allows .monitorTrap]),
   (systemCall, [vector ≤ᵇ 2, c.has .fred, v.cr4.fred]),
   (mayPush && !c.vmx.freeErrorCodes,
     [e.hasErrorCode == [8, 10, 11, 12, 13, 14, 17].contains vector]),
   (e.valid && e.hasErrorCode, [mayPush, v.fits 16 injectedErrorCode]),
   (e.valid && e.nestedException, [exception, c.vmx.nestedExceptions]),
   (software || systemCall, [length ≤ᵇ 15, length != 0 || c.vmx.emptyInstructions])]

def hasVirtualTpr : Bool := v.has .tprShadow && c.aligned 12 (v.get virtualApic)

def thresholdReached (left : Option Vmcs) : Sem Bool := do
  let threshold := (v.get tprThreshold).field 0 4
  if threshold == 0 || !v.hasVirtualTpr c || v.has .apicAccesses || v.has .interruptDelivery
  then pure true
  else if threshold ≤ᵇ (← loadPhysical 8 v.virtualTpr).field 4 4 then pure true
  else anyBoolIf (left.any (v.agrees [tprThreshold, primaryControls, virtualApic]))

end Vmcs
end X86
