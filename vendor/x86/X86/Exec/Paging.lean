-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.ReadAhead
public import X86.Machine.Accept

/-! Executable versions of the paging and interrupt rules. An oracle names the rule and the
positions, among the walks usable for the address, of those it uses; `e` is the entry read. -/

@[expose] public section
namespace X86

inductive FillOracle
  | extend (table : Nat) (la : Bits 64)
  | setAccessed (table : Nat) (la : Bits 64)

inductive TranslateOracle
  | noWalk
  | cached (walk : Nat)
  | setDirty (table : Nat)
  | fault (table : Nat)
  | outsideRam (table : Nat) (other : Bits 64)
  /-- In a guest: a page fault and where its read lands, or an answer of the second table. -/
  | placed (first : TranslateOracle) (place : Nat)
  | nested (need : Nat) (second : TranslateOracle)
  | markRefused (table through : Nat)
  | logFull (walk : Nat)
  | largeApic
  | wideTable

variable {α : Type}

@[inline] def guardThen (b : Bool) (a : α) : Option α := if b then some a else none

def WalkResult.table? : WalkResult → Option PhysFrame
  | .table frame => some frame
  | _ => none

def WalkResult.page? : WalkResult → Option Page
  | .page leaf => some leaf
  | _ => none

def Tlb.fill (p : Profile) (cpu : CpuModel) (r : Paging) (t : Tlb) (e : PageEntry) :
    FillOracle → Option (MemEvent × Tlb)
  | .extend k la => do
    let w ← (t.lookup r la)[k]?
    let table ← w.result.table?
    guardThen (!(w.next cpu r la e).failed || (p.allows .earlyWalkFault || w.level == .paePdpt))
      (read (faults := false) (w.entry table la) e, w.next cpu r la e :: t)
  | .setAccessed k la => do
    let w ← (t.lookup r la)[k]?
    let table ← w.result.table?
    guardThen (!(w.next cpu r la e).failed && w.permissions.accessed
        && !(w.next cpu r la e).permissions.accessed)
      (markEvent (w.entry table la) e PageEntry.setAccessed, w.next cpu r la e.setAccessed :: t)

def Tlb.consult (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
    (acc : Access) (t : Tlb) (w : Walk) : Option (Translation × Tlb) :=
  match w.faultCause r acc, w.result with
  | some cause, _ =>
    guardThen (if w.failed then acc.isFetch || w.pinned r
        else p.allows .spuriousPageFault && w.keeps (Walk.part r la acc))
      (.pageFault cause, t.noteFault r la acc)
  | none, .page page =>
    guardThen (w.keeps (Walk.part r la acc) && w.permits r acc
        && (page.dirty || !acc.needsDirty || staysClean cpu page))
      (w.address page isRam la, t)
  | none, .table table => guardThen (!(table.writeBack && isRam table.base)) (.unmodelled, t)
  | none, .failed _ => none

def Tlb.translate (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
    (acc : Access) (t : Tlb) (e : PageEntry) :
    TranslateOracle → Option (Option MemEvent × Translation × Tlb)
  | .noWalk => guardThen (!r.cr0.pg) (none, unpagedAddress isRam r la, t)
  | .cached k => do
    let w ← (t.lookup r la)[k]?
    let y ← consult p cpu isRam r la acc t w
    pure (none, y.1, y.2)
  | .setDirty k => do
    let w ← (t.lookup r la)[k]?
    let table ← w.result.table?
    let page ← (w.next cpu r la e.setDirty).result.page?
    guardThen (acc.needsDirty && !e.dirty && (w.next cpu r la e.setDirty).permits r acc)
      (some (markEvent (w.entry table la) e PageEntry.setDirty),
        (w.next cpu r la e.setDirty).address page isRam la, w.next cpu r la e.setDirty :: t)
  | .fault k => do
    let w ← (t.lookup r la)[k]?
    let table ← w.result.table?
    let cause ← (w.next cpu r la e).faultCause r acc
    pure (some (read (!acc.isFetch) (w.entry table la) e), .pageFault cause, t.noteFault r la acc)
  | .outsideRam k other => do
    let w ← (t.lookup r other)[k]?
    let table ← w.result.table?
    guardThen (!(table.writeBack && isRam table.base)) (none, .unmodelled, t)
  | .placed _ _ | .nested _ _ | .markRefused _ _ | .logFull _ | .largeApic | .wideTable => none

def Tlb.setDirty (p : Profile) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (t : Tlb)
    (e : PageEntry) (j k : Nat) : Option (MemEvent × Tlb) := do
  let old ← (t.lookup r la)[j]?
  let page ← old.result.page?
  let w ← (t.lookup r la)[k]?
  let table ← w.result.table?
  let now ← (w.next cpu r la e).result.page?
  guardThen (p.allows (marking (w.next cpu r la e.setDirty) r acc)
      && acc.needsDirty && (old.faultCause r acc).isNone
      && old.keeps (Walk.part r la acc) && !(page.dirty && old.permissions.accessed)
      && w.permissions.accessed && markable cpu r acc e)
    (markEvent (w.entry table la) e PageEntry.setDirty, t.afterSetDirty old page w.level now)

inductive AcceptOracle
  | init | ignoredInit | sipi | nmi | extInt | vector | user
  | earlier (vector : Bits 8)
  | diverted (x : Arrival)

def accept (p : Profile) (r : Regs) (a : Apic) : AcceptOracle → Option (Accepted × Apic)
  | .init => guardThen (r.takes a .init && a.initPending) (.init, a.afterInit)
  | .ignoredInit =>
    guardThen (r.takes a .init && r.virt.isBare && r.nmiBlocked && a.initPending)
      (.ignoredInit, { a with initPending := false })
  | .sipi => do guardThen (r.takes a .sipi && !a.initPending) (.sipi (← a.sipiVector), a)
  | .nmi => guardThen (r.takesNmi a && a.nmiPending) (.deliver (.nmi a.nmiSources), a.afterNmi)
  | .extInt => do
    let vector ← a.extIntPending
    guardThen (r.takesInterrupts a) (.deliver (.external vector), { a with extIntPending := none })
  | .vector =>
    if a.deliverable.all r.masks then
      guardThen (r.takesInterrupts a && a.raced)
        (.deliver (.external a.spuriousVector), { a with priorityRaced := false })
    else do
      let vector ← a.deliverable
      guardThen (r.takesInterrupts a) (.deliver (.external vector), a.dispatch vector)
  | .user => guardThen (r.takesUser a && r.uintr.pending) (.user, a)
  | .earlier vector => do
    let top ← a.deliverable
    guardThen (p.allows .earlierVectorFirst && r.takesInterrupts a && !r.masks top
        && priorityClass vector == priorityClass top && (a.irr &&& a.offered).bit vector.toNat)
      (.deliver (.external vector), a.dispatch vector)
  | .diverted x => guardThen (r.diverts a x) (.diverted x, a)

end X86
