-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.VirtualApic
public import X86.Virt.Vmx.Field
public import X86.Virt.Vmx.Save

/-! A VM exit saves the guest and loads the host. SDM 3C 30.4 to 30.7. -/

@[expose] public section
namespace X86
open Sem Virt Vmcs

/-- The lease is on a VMXON region or an active VMCS, and so outlasts the guest's run. -/
def VmxRoot.makes (x : VmxRoot) (y : Lease) : Bool :=
  (x.region :: x.active.map (·.1)).any fun a => a ≤ᵇ y.start && y.start ≤ᵇ a + 8

/-- An unusable segment with any limit. -/
def anyUnusable (s : Selector) (base : Bits 64) : Sem Segment := do
  pure { Segment.null (← anyBits 2) with
    selector := s, base := base, limit := ← anyBits 32, spareBits := ← anyBits 16 }

namespace VmxGuest
variable {α : Type} (g : VmxGuest)

/-- The processor touches memory no more, so it keeps no leases and walks no tables. -/
def abort (indicator : Bits 32) : Sem α := do
  storePhysical (g.address + 4) indicator
  setLeases fun _ => []
  setMode .vmxAborted
  modifyRegs fun r => { r with cr0.pg := false }
  resume .shutdown

def selectorIn (v : Vmcs) (field : Nat) : Selector := .ofBits (Bits.zext 16 (v.get field))

def hostRegs (v : Vmcs) (r : Regs) : Regs :=
  let long := v.has .host64
  let cr4 := Cr4.ofBits (v.get hostCr4)
  let code := selectorIn v (hostSelector .cs)
  { resetDue false r with
    cr0 := { Cr0.ofBits (v.get hostCr0) with cd := r.cr0.cd, nw := r.cr0.nw }
    cr3 := .ofBits (v.get hostCr3)
    cr4 := { cr4 with pae := cr4.pae || long, pcide := cr4.pcide && long, fred := cr4.fred && long }
    efer := { r.efer with lma := long, lme := long }
    debug := { r.debug with dr7 := .ofBits 0#64, debugCtl := .ofBits 0#64 }
    sysenter := v.sysenter hostSysenterCs hostSysenterEsp hostSysenterEip
    cs := if long then .flatCode64 code ring0 else .flatCode32 code ring0
    cpl := ring0, tr := ⟨⟨selectorIn v hostTrSelector, ⟨v.get hostTrBase, 0x67#32⟩, 0x8B#16⟩, .b32⟩
    ldtr := .empty (.null ring0)
    gdtr := ⟨v.get hostGdtrBase, 0xFFFF#16⟩, idtr := ⟨v.get hostIdtrBase, 0xFFFF#16⟩
    gpr := r.gpr.set .rsp (v.get hostRsp), rip := v.get hostRip
    flags := .ofBits 0#64, systemFlags := .ofBits 0#64
    interruptShadow := .none, delivering := none, monitored := [] }

def loadHostData (v : Vmcs) (seg : Seg) : Sem Unit := do
  let s := selectorIn v (hostSelector seg)
  let given := ([(Seg.fs, hostFsBase), (.gs, hostGsBase)].lookup seg).map v.get
  if !s.isNull then setSegment seg { Segment.flatData s ring0 with base := given.getD 0#64 } else do
    let other := (← cpu).signExtend (← anyBits 64)
    let x ← anyUnusable s ((given.filter fun _ => v.has .host64).getD other)
    setSegment seg (if seg == .ss then { x with dpl := ring0 } else x)

/-- The check may be skipped if the same tables were in use. -/
def checkHostPdptes (before : Regs) : Sem Unit := do
  let r ← regs
  checkShortRoot r.paging
  let bad ← badPdptes r.paging (← pdptes r.paging)
  let same := before.paging.usesPae && before.cr3.toBits == r.cr3.toBits
  let fail := g.abort VmxAbort.pdptes
  when (bad.any (·.present)) (if same then maybe fail else fail)

def withLog (v : Vmcs) : Sem Vmcs := do
  if v.has .pml then do pure (v.set pmlIndex (← closeLog (v.get pmlAddress) (v.get pmlIndex)))
  else pure v

/-- Also ends an entry that fails. SDM 3C 29.8. -/
def loadHost (saved : Vmcs) : Sem α := do
  let v ← withLog saved
  let before ← regs
  setLeases (·.filter g.root.makes)
  writeApic fun a => { a with preemptionTimer := .stopped }
  modifyRegs (hostRegs v)
  Sem.forM (loadHostData v) [.es, .ss, .ds, .fs, .gs]
  Sem.forM v.loadPlace (v.select VmcsRegister.loadedAtExit)
  Sem.forM (VmcsRegister.write 0#64) (v.select VmcsRegister.clearedAtExit)
  setVirt fun s => { s with mode := .vmxRoot (g.root.hold g.address v), injected := none }
  leaveSpace (some (v.space (← startRegs) (← cpu).vmx.eptVpid))
  g.checkHostPdptes before
  Sem.forM (fun a => onFault (void (loadMsr a)) fun _ => g.abort VmxAbort.loadingMsrs)
    (← v.msrEntries exitMsrLoad exitMsrLoadCount)
  resume .active

def apic : VirtualApic := (g.vmcs.get virtualApic).toNat

def delivers : Bool := g.vmcs.has .interruptDelivery

def savePpr : Sem Unit := g.apic.write VirtualApic.ppr (Bits.zext 32 g.priority)

/-- The guest's own write to the virtual APIC breaks no lease. -/
def excuseWrite (during : ExitContext) : Sem Unit := when during.apicWrite.isSome (release [g.apic])

/-- FRED 11.6.3 says that a delivery cut short changes no state, unlike SDM 3C 30.1. While stepping,
blocking by STI is not restored, as the exit need not save the pending step that goes with it. -/
def mayUndoBlocking : Sem Unit := do
  let start ← startRegs
  when (start.interruptShadow == .sti && !start.stepsInstructions)
    (maybe (modifyRegs fun r => { r with interruptShadow := .sti }))
  maybe (modifyRegs fun r => { r with nmiBlocked := start.nmiBlocked })

/-- After a time-out that reports the guest as lost, the guest fields that the exit writes and the
general registers hold any value. SDM 3C 30.2.1. -/
def loseGuest (fields : VmcsFields) : Sem VmcsFields := do
  Sem.forM (fun k => do setGpr (.ofNumber k) (← anyBits 64)) (List.range 32)
  anyFields ((fields.map (·.1)).filter holdsGuest)

/-- An instruction that exits clears RF. A delivery or #MF ends the delay after STI or MOV SS. -/
def exit (x : VmxExit) (during : ExitContext) : Sem α := do
  g.excuseWrite during
  checkLeases
  when g.delivers g.savePpr
  when x.nextRip.isSome clearResumeFlag
  let delivering := during.event.isSome || (← regs).delivering.isSome
  when (delivering || x.byVector VectorOf.x87Error)
    (modifyRegs fun r => { r with interruptShadow := .none })
  when (delivering && (← regs).cr4.fred) mayUndoBlocking
  when (!(← regs).in64BitMode) (usuallyKeepUpperHalves .exitLosesUpperHalves)
  mayDropUpperRsp
  let kept := (← cpu).vmx.kept
  let fields := (← g.report x during) ++ (← g.guestState x during) ++ x.details
  let lost ← if (g.vmcs.setAll fields).lostGuest then loseGuest fields else pure []
  let v := g.vmcs.setAll ((fields ++ lost).map fun f => (f.1, f.2 &&& kept f.1))
  Sem.forM (fun a => onFault (v.storeMsr a) fun _ => g.abort VmxAbort.storingMsrs)
    (← v.msrEntries exitMsrStore exitMsrStoreCount)
  when ((← regs).efer.lma && !v.has .host64) do
    g.abort (← anyOf VmxAbort.pdptes [VmxAbort.leavingLongMode])
  modifyRegs fun r =>
    { r with nmiBlocked := x.byVector VectorOf.nmi || (r.nmiBlocked && !v.has .virtualNmis) }
  let left := (g.address, v) :: g.root.left.filter (·.1 != g.address)
  { g with root.left := left }.loadHost v

end VmxGuest
end X86
