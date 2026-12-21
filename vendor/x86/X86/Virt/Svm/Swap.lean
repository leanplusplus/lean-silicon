-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Msr.DebugMsr
public import X86.Insn.System.DebugReg
public import X86.Virt.Svm.Branch
public import X86.Virt.Svm.Slot

/-! The registers that a VMCB holds. APM 2 15.5, 15.23, 15.25.4 and 15.37. -/

@[expose] public section
namespace X86
open Insn Sem
namespace Vmcb
open Virt

def slotsIf (b : Bool) (xs : List Slot) : List Slot := if b then xs else []

def speculation : Sem (List Slot) := do
  if !(← cpu).has .specCtrlVirt then pure [] else do
    pure (words [(Save.specCtrl, ← orAny (← PlatformMsr.setting specCtrl))])

def branchFields : List Nat := (List.range 4).map (Save.brFrom + 8 * ·)

def branchSlots (v : Vmcb) : Sem (List Slot) := do
  if !v.swapsBranches then pure [] else do
    let records ← Sem.mapM readBranch (List.range 4)
    pure (words ((Save.debugCtl, (← regs).debug.debugCtl.toBits) :: branchFields.zip records))

/-- The registers that VMRUN and #VMEXIT exchange under the controls `v`. -/
def exchanged (v : Vmcb) : Sem (List Slot) := do
  let r ← regs
  pure (segmentSlots Save.cs (system r.cs) (codeAttributes r) ++
    [(Save.es, r.es), (Save.ss, r.ss), (Save.ds, r.ds)].flatMap dataSlots ++
    tableSlots Save.gdtr r.gdtr ++ tableSlots Save.idtr r.idtr ++
    ⟨Save.cpl, 1, r.cpl.zext 64⟩ :: words
      [(Save.efer, r.efer.toBits), (Save.cr0, r.cr0.toBits), (Save.cr2, r.cr2),
       (Save.cr3, r.cr3.toBits), (Save.cr4, r.cr4.toBits), (Save.dr6, r.debug.dr6.toBits),
       (Save.dr7, r.debug.dr7.toBits), (Save.rflags, r.rflags), (Save.rip, r.rip),
       (Save.rsp, r.gpr.get .rsp), (Save.rax, r.gpr.get .rax)] ++
    slotsIf ((← cpu).has .cetSs) (words [(Save.sCet, r.cet.kernel.toBits), (Save.ssp, r.ssp),
      (Save.isstAddr, r.cet.isstAddr)]) ++
    slotsIf v.nests (words [(Save.pat, r.pat)]) ++ (← v.branchSlots) ++ (← speculation))

/-- The places of the stack of branch records. Older processors may keep samples of branches in any
later word but SPEC_CTRL. Neither is modelled, so an exit scrambles them. -/
def branchStackSlots (c : CpuModel) : List Slot :=
  let places := fun first count => words ((List.range count).map (first + 8 * ·, 0#64))
  let later := places Save.debugExtnCtl ((pageBytes - Save.debugExtnCtl) / 8)
  if c.has .lbrStack then places Save.debugExtnCtl 1 ++ places Save.branchStack 33
  else later.filter (·.offset != Save.specCtrl)

/-- A record whose seven top bits are equal usually stays whole. -/
def loadedBranch (x : Bits 64) : Sem (Bits 64) := do
  let plain := x.field 57 7 == 0 || x.field 57 7 == 127
  if plain && !(← showsIf .svmReportsFree plain) then pure x else branchRecord x

def restoreBranches (s : Vmcb) : Sem Unit := do
  let records ← Sem.mapM (fun field => loadedBranch (s.word field)) branchFields
  setVirt fun v => { v with branches := records }

def restoreCet (s : Vmcb) (c : CpuModel) (r : Regs) : Regs :=
  { r with
    ssp := c.signExtend (s.word Save.ssp)
    cet.kernel := .ofBits (s.word Save.sCet), cet.isstAddr := c.signExtend (s.word Save.isstAddr) }

/-- Load from `s` what both directions load under the controls `v`. -/
def restore (v s : Vmcb) (c : CpuModel) (old : Regs) : Regs :=
  let r := if c.has .cetSs then s.restoreCet c old else old
  let branches := if v.swapsBranches then .ofBits (s.word Save.debugCtl) else r.debug.debugCtl
  { resetDue false r with
    es := s.readData c Save.es, cs := s.readSegment c Save.cs, ss := s.readData c Save.ss
    ds := s.readData c Save.ds, gdtr := s.readTable c Save.gdtr, idtr := s.readTable c Save.idtr
    cr0 := { Cr0.ofBits (s.word Save.cr0) with spare := s.word Save.cr0 &&& Cr0.unused }
    efer := .known (s.word Save.efer), cr3 := .ofBits (s.word Save.cr3)
    cr4 := .ofBits (s.word Save.cr4), pat := if v.nests then s.word Save.pat else r.pat
    flags := .ofBits (s.word Save.rflags), systemFlags := .ofBits (s.word Save.rflags)
    rip := s.word Save.rip, cpl := s.slice (8 * Save.cpl) 2
    gpr := (r.gpr.set .rsp (s.word Save.rsp)).set .rax (s.word Save.rax)
    debug := { r.debug with debugCtl := branches }
    interruptShadow := .none, delivering := none, monitored := [] }

/-- LMA follows LME and PG, and VM counts only where it can. -/
def guestRegs (v : Vmcb) (c : CpuModel) (r : Regs) : Regs :=
  let s := v.restore v c r
  let long := s.efer.lme && s.cr0.pg
  let control := { Dr7.ofBits (v.word Save.dr7) with rtm := false }
  let vm := s.systemFlags.vm && s.cr0.pe && !long
  { s with
    efer.lma := long, systemFlags.vm := vm
    cr2 := v.word Save.cr2, cpl := if !s.cr0.pe then ring0 else if vm then ring3 else s.cpl
    debug := DebugReg.dr6.assign c (v.word Save.dr6) { s.debug with dr7 := control }
    interruptShadow := if (v.word interruptShadow).bit 0 then .sti else .none }

/-- Bit 11 of DR6 may stay set while bus locks do not trap, as after MOV. -/
def trimDr6 (r : Regs) : Sem Regs :=
  if r.debug.dr6.noBusLock || r.debug.debugCtl.bld then pure r else
    anyOf r [{ r with debug.dr6.noBusLock := true }]

/-- The upper half of RSP is usually cleared if the guest's code and stack have 32 bits, even if
the stack is absent. With 16-bit code it may be. -/
def trimStack : Sem Unit := do
  let r ← regs
  when (!r.in64BitMode && (heldRights r.ss).bit 14) do
    if r.cs.codeSize == .code32 then unlessShown .svmEffectsFree clearUpperRsp
    else maybe clearUpperRsp

/-- The register may lack some of the bits that were loaded. -/
def trimDebugCtl : Sem Unit := do
  let x := (← regs).debug.debugCtl.toBits
  let kept ← disturb (x &&& ~~~(DebugMsr.debugCtlRule (← cpu).asReported).writable) x
  modifyRegs fun r => { r with debug.debugCtl := .ofBits kept }

def trimCr0 : Sem Unit := do
  let spare := (← regs).cr0.spare
  let kept ← disturb spare spare
  modifyRegs fun r => { r with cr0.spare := kept }

/-- VMRUN and VMLOAD can load attributes that no instruction would. A return to an outer level may
keep or drop such a segment by its level and type alone. -/
def afterReturn (seg : Seg) : Sem Unit := do
  let old := (← startRegs).segment seg
  let x := heldRights old
  let r ← regs
  when (!(old.readable && x.bit 4) && Bits.ult (← startRegs).cpl r.cpl && !r.inV86Mode) do
    if Bits.ule r.cpl (x.slice 5 2) || x.field 2 2 == 3 then maybe (setSegment seg old)
    else when (old.usable && (r.segment seg).selector.isNull) (maybe (dropSegment seg))

def hasBadPdpte (r : Paging) : Sem Bool := do pure !(← badPdptes r (← pdptes r)).isEmpty

def restoreSpeculation (s : Vmcb) : Sem Unit := do
  when ((← cpu).has .specCtrlVirt)
    (askPlatform (.writeMsr (Bits.ofNat 32 specCtrl) (s.word Save.specCtrl)))

/-- The MSRs that VMLOAD and VMSAVE move, in the order of the block. -/
def syscallMsrs : List (SyscallMsr × Nat) :=
  [SyscallMsr.star, .lstar, .cstar, .fmask, .kernelGsBase, .sysenterCs, .sysenterEsp,
   .sysenterEip].zipIdx

def vmsaveSlots (r : Regs) : List Slot :=
  [(Save.fs, r.fs), (Save.gs, r.gs)].flatMap dataSlots ++
    segmentSlots Save.ldtr r.ldtr (pack r.ldtr.accessRights) ++
    segmentSlots Save.tr r.tr.toSystemSegment (pack r.tr.accessRights) ++
    words (syscallMsrs.map fun x => (Save.star + 8 * x.2, x.1.read r))

def execVmsave (a : PAddr) : Sem Unit := do
  let r ← regs
  storeSlots a (← Sem.mapM unobserved (vmsaveSlots
    { r with fs := ← savedSegment .fs, gs := ← savedSegment .gs, ldtr := ← savedTable r.ldtr }))

/-- The part of a value that the register holds. -/
def held (c : CpuModel) (x : Bits 64) : SyscallMsr → Bits 64
  | .lstar | .cstar | .kernelGsBase => c.signExtend x
  | .star => x
  | _ => x &&& ~~~high32

/-- A segment that VMLOAD takes has a type that its register cannot hold. -/
def mistyped (v : Vmcb) : Bool :=
  let table := v.descriptor Save.ldtr
  let task := v.descriptor Save.tr
  v.namesSystem Save.fs || v.namesSystem Save.gs ||
    (table.present && table.type != Descriptor.localTable) ||
    (task.present && task.type ||| 10#5 != Descriptor.busyTask)

/-- Types that expand down are not modelled in LDTR and TR. -/
def execVmload (a : PAddr) : Sem Unit := do
  let v ← loadLike a (vmsaveSlots (← regs))
  let c ← cpu
  stuckIf (← showsIf .oddVmcb v.mistyped)
  stuckUnless ([Save.ldtr, Save.tr].all fun x =>
    !(v.descriptor x).present || (v.descriptor x).type.field 2 2 != 1)
  let table := v.readSystem c Save.ldtr
  modifyRegs fun r =>
    { r with fs := v.readData c Save.fs, gs := v.readData c Save.gs
             ldtr := if (v.descriptor Save.ldtr).present then table else .empty table.selector
             tr := ⟨v.readSystem c Save.tr, (v.descriptor Save.tr).systemSize⟩ }
  Sem.forM (fun x => x.1.write (held c (v.word (Save.star + 8 * x.2)) x.1)) syscallMsrs

end Vmcb

namespace SvmGuest

def setGuest (g : SvmGuest) : Sem Unit := Virt.setMode (.svmGuest g)

def change (f : SvmGuest → SvmGuest) (r : Regs) : Regs :=
  match r.virt.mode with
  | .svmGuest x => { r with virt.mode := .svmGuest (f x) }
  | _ => r

def setControls (f : Vmcb → Vmcb) : Sem Unit :=
  modifyRegs (change fun x => { x with vmcb := f x.vmcb })

def page (g : SvmGuest) (field : Nat) : Bits 64 := g.vmcb.word field &&& ~~~0xFFF#64

end SvmGuest
end X86
