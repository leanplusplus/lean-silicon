-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Check

/-! Checks on the guest's state. SDM 3C 29.3.1 and 29.8. -/

@[expose] public section
namespace X86
open Insn Sem Virt PendingDebug

namespace SegmentFields
variable (s : SegmentFields)

/-- Present, with no reserved bit and a limit that fits the granularity. -/
def wellFormed : Bool :=
  s.present && Bits.subsetOf s.rights Vmcs.definedRights &&
    if s.granular then s.limit.field 0 12 == 0xFFF else s.limit.field 20 12 == 0

def like8086 : Bool := s.base == s.selector <<< 4 && s.limit == 0xFFFF#64 && s.rights == 0xF3#64

end SegmentFields

namespace Vmcs
variable (v : Vmcs) (c : CpuModel)

/-- The bits above the widest address are equal, which is less than canonical. -/
def evenAbove (field : Nat) : Bool := c.canonical ((v.get field).sshiftRight 1)

def registerRules : EntryRules :=
  let long := v.has .guest64
  [(true,
     [v.controlRegsValid c v.checkedInCr0 guestCr0 guestCr3 guestCr4,
      [guestSysenterEsp, guestSysenterEip, guestGdtrBase, guestIdtrBase].all (v.canonical c),
      v.fits 16 guestGdtrLimit, v.fits 16 guestIdtrLimit,
      if long && v.cs.long then v.evenAbove c guestRip else v.fits 32 guestRip,
      v.get guestRflags &&& ~~~0x3F7FD5#64 == 2#64]),
   (v.cr0.pg, [v.cr0.pe]),
   (long, [v.cr0.pg, v.cr4.pae]),
   (!long, [!v.cr4.pcide, !v.cr4.fred]),
   (v.flags.vm, [!long, v.cr0.pe]),
   (v.injects [.external], [v.flags.ie]),
   (v.has .loadGuestCet, [v.evenAbove c guestSsp])]

def eferRules : EntryRules :=
  let efer := Efer.known (v.get guestEfer)
  [(v.has .loadGuestEfer, [efer.lma == v.has .guest64, !v.cr0.pg || efer.lme == efer.lma])]

def systemSegmentRules : EntryRules :=
  let ldtr := v.segmentFields .ldtr
  let tr := v.segmentFields .tr
  [(true, [tr.usable, tr.isBusyTask32 || (tr.isBusyTask16 && !v.has .guest64)]),
   (ldtr.usable, [ldtr.isLocalTable])] ++
  [ldtr, tr].map fun s => (s.usable, [!s.isLocal, c.canonical s.base, s.isSystem, s.wellFormed])

def baseRules : EntryRules :=
  (true, v.fits 32 (guestBase .cs) :: [guestBase .fs, guestBase .gs].map (v.canonical c)) ::
  [Slot.es, .ss, .ds].map fun k => ((v.segmentFields k).usable, [v.fits 32 (guestBase k)])

def dataRules (s : SegmentFields) : EntryRules :=
  [(s.usable, [s.accessed, s.readable, !s.isSystem, s.wellFormed]),
   (s.usable && !v.has .unrestricted && s.type ≤ᵇ 11, [s.rpl ≤ᵇ s.dpl])]

def protectedRules : EntryRules :=
  let cs := v.cs
  let ss := v.ss
  [(true,
     [cs.isWritableData || cs.isNonconformingCode || cs.isConformingCode, !cs.isSystem,
      cs.wellFormed]),
   (cs.isWritableData, [v.has .unrestricted, cs.dpl == 0, ss.dpl == 0]),
   (cs.isNonconformingCode, [cs.dpl == ss.dpl]),
   (cs.isConformingCode, [cs.dpl ≤ᵇ ss.dpl]),
   (v.has .guest64 && cs.long, [!cs.big]),
   (ss.usable, [ss.isWritableData || ss.isWritableDown, !ss.isSystem, ss.wellFormed]),
   (!v.has .unrestricted, [ss.rpl == cs.rpl, ss.dpl == ss.rpl]),
   (!v.cr0.pe, [ss.dpl == 0]),
   (v.cr4.fred && ss.dpl == 0, [cs.long]),
   (v.cr4.fred && ss.dpl != 0, [ss.dpl == 3, v.flags.iopl == ring0, !v.blockedBySti])] ++
  [Slot.es, .ds, .fs, .gs].flatMap fun k => v.dataRules (v.segmentFields k)

def segmentRules : EntryRules :=
  v.systemSegmentRules c ++ v.baseRules c ++
    if v.flags.vm then [(true, Seg.all.map fun s => (v.segmentFields (.ofSeg s)).like8086)]
    else v.protectedRules

def activityRules : EntryRules :=
  let injecting := v.injected.valid
  let urgent := v.injects [.nmi] || v.injectsException VectorOf.machineCheck
  [(true, [c.vmx.hasActivity (v.get activityState).toNat]),
   (!v.inState .active, [!v.blockedBySti, !v.blockedByMovSs]),
   (v.inState .halted, [v.ss.dpl == 0]),
   (v.inState .halted && injecting,
     [urgent || v.injects [.external] || v.injectsException VectorOf.debug ||
        v.injectsMonitorTrap]),
   (v.inState .shutdown && injecting, [urgent]),
   (v.inState .waitForSipi, [!injecting])]

def blockingRules (hidden : Bool) : EntryRules :=
  [(true, [v.fits 5 interruptibility, !v.blockedBySmi]),
   (v.blockedBySti, [!v.blockedByMovSs, v.flags.ie, !v.injects [.external]]),
   (v.blockedByMovSs, [!v.injects [.external, .nmi], !v.leftEnclave]),
   (v.blockedByNmi, [!(v.has .virtualNmis && v.injects [.nmi])]),
   (v.leftEnclave, [c.reports .sgxPresent || hidden])]

/-- The DEBUGCTL that counts is the `host`'s, unless the entry loads the field. -/
def pendingDebugRules (host : DebugCtl) (hidden : Bool) : EntryRules :=
  let x := v.get pendingDebug
  let always := hits ||| bitsAt [enabled, singleStep, transaction]
  let control := if v.has .loadDebug then DebugCtl.ofBits (v.get guestDebugCtl) else host
  let steps := v.flags.tf && !control.btf
  [(true, [Bits.subsetOf x (always ||| c.bitsFor [(busLock, .busLockDetect)])]),
   (v.blockedBySti || v.blockedByMovSs || v.inState .halted, [v.pends singleStep == steps]),
   (v.pends transaction,
    [x == bitsAt [enabled, transaction], c.reports .rtm || hidden, !v.blockedByMovSs])]

def eventRules (host : DebugCtl) (hidden : Bool) : EntryRules :=
  v.activityRules c ++ v.blockingRules c hidden ++ v.pendingDebugRules c host hidden

def segmentNumbers : List Nat :=
  Slot.all.flatMap fun k => [guestSelector k, guestBase k, guestLimit k, guestRights k]

/-- Rules that already failed at the exit may be skipped while their `fields` are unchanged. -/
def accepts (left : Option Vmcs) (fields : List Nat) (rules : Vmcs → EntryRules) : Sem Bool :=
  if (rules v).hold then pure true
  else anyBoolIf (left.any fun w => v.agrees fields w && (rules v).noWorseThan (rules w))

def segmentsAccepted (left : Option Vmcs) : Sem Bool :=
  v.accepts left segmentNumbers (·.segmentRules c)

/-- A hypervisor may hide enclaves and transactions. -/
def eventsAccepted (left : Option Vmcs) : Sem Bool := do
  let host := (← regs).debug.debugCtl
  let hidden ← anyBoolIf (c.has .hypervisor && (v.leftEnclave || v.pends transaction))
  v.accepts left [activityState, interruptibility, pendingDebug] (·.eventRules c host hidden)

def eferAccepted (left : Option Vmcs) : Sem Bool :=
  v.accepts left [entryControls, guestEfer, guestCr0, guestCr3] (·.eferRules)

def ripFitsPaging : Sem Bool := do
  let guest := { (← regs) with cr4 := v.cr4 }
  let fits := Segmentation.canonical guest ((v.get guestRip).sshiftRight 1)
  pure (fits || (← showsIf .guestRipWide !fits))

def linkValid (current : PAddr) : Sem Bool := do
  let link := v.get linkPointer
  if link == everyBit then pure true
  else if !c.aligned 12 link || link.toNat == current then pure false
  else pure ((← loadPhysical 32 link.toNat) == Bits.ofBool 1 (v.has .shadowing) ++ c.vmx.revision)

/-- Entries that the host already uses need not be checked. -/
def pdptesValid : Sem Bool := do
  let r := (← regs).paging
  let guest :=
    { r with cr0 := v.cr0, cr3 := .ofBits (v.get guestCr3), cr4 := v.cr4
             efer.lma := v.has .guest64 }
  let skipped ← anyBoolIf (r.usesPae && r.cr3.toBits == v.get guestCr3)
  let top ←
    if !guest.usesPae then pure []
    else if v.has .ept then pure (guestPdptes.map v.get)
    else if skipped then pure []
    else parAll ((List.range 4).map fun k => loadPhysical 64 (Walk.topTable guest + 8 * k))
  let c ← cpu
  pure (!top.any fun e => PageEntry.present e && PageEntry.hasReservedBit e c guest .paePdpt)

end Vmcs

/-- The exit qualification of a check that fails. After an exit that lost the guest no check is
skipped, and a failure is misuse. -/
def VmxGuest.guestFailure (g : VmxGuest) : Sem (Option Nat) := do
  let v := g.vmcs
  let c ← cpu
  let last := g.root.left.lookup g.address
  let left := last.filter (!·.lostGuest)
  let failure ← EntryCheck.anyFailure
    [⟨EntryFailure.general, pure (v.registerRules c).hold⟩,
     ⟨EntryFailure.general, v.eferAccepted left⟩,
     ⟨EntryFailure.general, v.segmentsAccepted c left⟩,
     ⟨EntryFailure.general, v.eventsAccepted c left⟩,
     ⟨EntryFailure.general, v.loadable c left VmcsRegister.loadedAtEntry⟩,
     ⟨EntryFailure.general, v.ripFitsPaging⟩,
     ⟨EntryFailure.link, v.linkValid c g.address⟩,
     ⟨EntryFailure.nmiAfterSti, pure !(v.injects [.nmi] && v.blockedBySti)⟩,
     ⟨EntryFailure.pdptes, v.pdptesValid⟩]
  misusedIf (failure.isSome && last.any Vmcs.lostGuest)
  stuckUnless (failure.isSome || v.usesOnly c VmxControl.modelled)
  pure failure

end X86
