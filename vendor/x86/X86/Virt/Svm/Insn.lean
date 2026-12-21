-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Privileged
public import X86.Insn.System.VirtualMachine
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Check
public import X86.Virt.Svm.Exit

/-! The SVM instructions. APM 2 15.5 and 15.17. -/

@[expose] public section
namespace X86
open Insn Sem Virt

/-- A startup signal that came while INIT was held back may be lost. -/
def setGif : Sem Unit := do
  when (!(← regs).virt.gif) (maybe (writeApic fun a =>
    if a.initPending then { a with sipiVector := none } else a))
  setVirt fun v => { v with gif := true }

namespace Vmcb

def address (size : Size16Up) : Sem PAddr := do
  let a ← implicitAddress size
  gpIf (!(← cpu).aligned 12 a)
  pure a.toNat

/-- The parts of a page, as offset and size, that VMRUN may use: all but the fields of VMSAVE. -/
def vmrunParts : List (Nat × Nat) :=
  [(0, Save.fs), (Save.gdtr, 16), (Save.idtr, 16), (Save.tr + 16, Save.star - (Save.tr + 16)),
   (Save.cr2, pageBytes - Save.cr2)]

/-- One part is leased. Some run picks the part that software goes on to change. -/
def leaseBlock (a : PAddr) : Sem Unit := do
  let x ← anyOf (0, hostArea) ((Save.es, Save.fs - Save.es) :: vmrunParts.drop 1)
  lease (a + x.1) x.2

/-- The area stays the processor's until its address is written again, as it may skip saving
what has not changed. -/
def saveHost (area : PAddr) : Sem Unit := do
  checkLeases
  when (← regs).virt.leases.isEmpty do
    if ← shows .wholeSaveArea then occupy area pageBytes
    else Sem.forM (fun x => occupy (area + x.1) x.2) vmrunParts

/-- An exit writes these even if the guest has not changed them. -/
def alwaysWritten : List Nat :=
  [attrib Save.cs, Save.cpl, Save.rflags, Save.rip, Save.rsp, Save.ssp, Save.isstAddr,
   Save.debugCtl, Save.specCtrl] ++ branchFields

def adjustments (raw : Vmcb) (loaded : List Slot) : List (Nat × Bits 64) :=
  (loaded.filter fun x => raw.fill [x] != raw && !alwaysWritten.contains x.offset).map
    fun x => (x.offset, x.value)

/-- Compares with the last exit of a guest with this ASID, if it ran. -/
def checkFlushed (v : Vmcb) (cached : List (PAddr × Vmcb)) : Sem Unit := do
  let last := cached.find? fun x => x.2.guestAsid == v.guestAsid
  let ran := last.filter fun x => (x.2.word exitCode).toNat != SvmExit.invalid
  let needs := fun d => do misusedIf (← showsIf d (← ask (.virt (.caches v.guestAsid))))
  let wp := fun (x : Vmcb) => (Cr0.ofBits (x.word Save.cr0)).wp
  when (!ran.any fun x => v.samePaging x.2) (needs .controlsNeedFlush)
  when (ran.any fun x => wp v != wp x.2) (needs .writeProtectNeedsFlush)

/-- With xAVIC, the page of any sibling that ran here since a flush may still be reached.
APM 2 15.29.4.3 names only the last one. -/
def checkSiblings (v : Vmcb) : Sem Unit := do
  let own : AvicPages := ⟨v.frame physicalTable, v.frame nestedCr3, (v.word backingPage).toNat⟩
  let others := (← regs).virt.entered.filter fun x =>
    x != own && v.tlbCommand != 1 && (v.tlbCommand != 3 || !x.sameGuest own)
  let stale := others.any fun x => x.sameGuest own && x.backing != own.backing
  misusedIf (← showsIf .apicPageIgnoresAsid (v.xAvic && stale))
  setVirt fun s => { s with entered := own :: others }

/-- What VMRUN delivers itself runs in the host's interrupt shadow, the guest's or none. -/
def leakInterruptShadow : Sem Unit := do
  let host := if (← startRegs).interruptShadow == .none then InterruptShadow.none else .sti
  let shadow ← if ← shows .hostShadowEnds then do
    anyOf .none [(← regs).interruptShadow] else pure host
  modifyRegs fun r => { r with interruptShadow := shadow }

/-- The guest's shadow acts as after STI or MOV SS. -/
def startGuest : Sem Unit := do
  trimStack
  when ((← regs).interruptShadow == .sti) do
    whenShown .guestInterruptShadowHoldsTraps
      (modifyRegs fun r => { r with interruptShadow := .movSs })

/-- What the change of mode may lose. -/
def changeMode (guest : Regs) : Sem Unit := do
  when (guest.efer.lma && !(← regs).in64BitMode) (usuallyKeepUpperHalves .legacyUpperHalvesLost)
  leaveLongModeUnless guest.efer.lma

def loadGuest (guest : Regs) : Sem Unit := do
  changeMode guest
  Sem.forM (fun x => setGpr x (guest.gpr.get x)) [.rax, .rsp]
  modifyRegs fun r => { guest with gpr := r.gpr, vec := r.vec }

/-- Usually CR2 and DR6 are loaded just before the event is checked, and the mode stays. AVIC may
have written PPR by then. -/
def failVmrun (g : SvmGuest) (host guest : Regs) : Sem Unit := do
  Sem.forM renew ((← regs).virt.leases.filter (·.occupied))
  let late ← g.vmcb.refusedForEvent host guest
  let odd ← shows .refusedVmrunLoadsFree
  when odd (changeMode guest)
  when (late != odd) (modifyRegs fun r => { r with cr2 := guest.cr2, debug := guest.debug })
  when (late && g.vmcb.flag avicEnable) (maybe (g.refreshPpr g.vmcb.vTpr))
  g.exit (.plain SvmExit.invalid) (.start .active)

/-- A save area at address 0 may be refused. Exits for system management are not modelled. The
guest's stores follow the host's non-temporal stores (APM 2 15.25.8). In 64-bit mode a pending event
may come before the #GP for the guest's bad RIP (15.5.1, Table 8-9). -/
def execVmrun (a : PAddr) : Sem Unit := do
  stuckIf (← regs).virt.saveAreaUnknown
  let saveArea ← orStuck (← PlatformMsr.setting AmdMsr.vmHsavePa)
  mayGpIf (saveArea == 0#64)
  saveHost saveArea.toNat
  misusedIf (saveArea.toNat == a)
  leaseBlock a
  let raw : Vmcb ← loadPhysical 16384 a
  let v ← inForce raw
  let c ← cpu
  let host ← regs
  stuckUnless (!host.virt.pastUnknown || v.flushes == some [.allAsids])
  let spare ← showsIf .spareCleanBitsCount v.spareClean
  misusedIf (c.has .vmcbClean && !v.matchesCache spare (host.virt.vmcbCache.lookup a))
  let early ← anyBoolIf (c.has .hypervisor && [SvmExit.intr, SvmExit.nmi].any v.intercepts)
  let g : SvmGuest :=
    { address := a, saveArea := saveArea.toNat, vmcb := v, host := fill 0#16384 (← v.exchanged)
      owesEvent := v.injected.valid, exitsEarly := early, pauses := v.pauseCount, adjusted := []
      seen := none, offered := none, level := 0#8, busy := 0#4 }
  setGif
  g.setGuest
  let guest ← trimDr6 (v.guestRegs c (← regs))
  when (← v.refuses host guest) (failVmrun g host guest)
  stuckIf host.trapPending
  stuckUnless (v.runnable c guest && !(← showsIf .oddVmcb (v.contradicts guest)))
  when (v.intercepts SvmExit.smi && !c.has .hypervisor) do
    stuckUnless (← MsrSwitch.smmLocked.applies)
  loadGuest guest
  v.restoreSpeculation
  when v.swapsBranches do
    trimDebugCtl
    v.restoreBranches
  trimCr0
  let loaded ← v.exchanged
  let bad := (← attempt (checkTarget guest.rip)).isLeft
  let owes := g.owesEvent || (bad && !(← anyBoolIf (bad && guest.in64BitMode)))
  if owes then leakInterruptShadow else startGuest
  { g with owesEvent := owes, adjusted := raw.adjustments loaded }.setGuest
  Sem.forM flush ((v.knownFlushes c).getD [])
  forgetPast
  v.checkFlushed host.virt.vmcbCache
  v.checkSiblings
  misusedIf (v.logs && [a, saveArea.toNat].contains (v.word pmlBase).toNat)
  when v.logs (openLog (v.word pmlBase) v.logIndex)
  fence (.buffered .sfence)
  enterSpace (v.space host)
  when (v.flag avicEnable) (g.answerDoorbell true)
  resume .active

end Vmcb

/-- `place` gives the real address of the block. -/
def Insn.SvmOp.runAt (place : PAddr → AccessKind → Sem PAddr) (op : SvmOp) : Sem Unit := do
  op.require
  match op with
  | .vmrun size => do Vmcb.execVmrun (← Vmcb.address size)
  | .vmload size => do Vmcb.execVmload (← place (← Vmcb.address size) .read)
  | .vmsave size => do Vmcb.execVmsave (← place (← Vmcb.address size) .write)
  | .stgi => setGif
  | .clgi => setVirt fun v => { v with gif := false }
  | .vmmcall | .skinit => stuck .system

def Insn.SvmOp.exec (op : SvmOp) : Sem Unit := op.runAt fun a _ => pure a

end X86
