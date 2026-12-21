-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Paging
public import X86.Machine.Guest.GuestPaging

/-! Executable versions of the paging rules for guests. -/

@[expose] public section
namespace X86

inductive DirtyOracle
  | mark (table : Nat)
  | apart (old table : Nat)

inductive GuestFillOracle
  | guest (first : FillOracle) (place : Nat)
  | extend (table : Nat) (a : PAddr)
  | setAccessed (table : Nat) (a : PAddr)
  | tableDirty (q : Lookup) (need : Nat) (dirty : DirtyOracle)

inductive GuestDirtyOracle
  | guest (first : TranslateOracle) (place : Nat)
  | apart (old table place : Nat)
  | nested (need : Nat) (dirty : DirtyOracle)

def GuestDirtyOracle.isNested : GuestDirtyOracle → Bool
  | .nested _ _ => true
  | _ => false

namespace GuestTlb
variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb)
  (e : PageEntry)

def unwalked (x : GuestAccess) : Option NestedWalk → Option Translation
  | none => some (unnestedAddress isRam r x)
  | some root => guardThen (!root.covers x.address) (NestedWalk.beyond x)

def consult (site : GuestUse) (x : GuestAccess) (w : NestedWalk) : Option Translation :=
  match w.faultCause x site, w.result with
  | some cause, _ =>
    guardThen ((w.failed && site.code) || (!w.failed && p.allows .spuriousPageFault))
      (w.fault x cause)
  | none, .table table =>
    guardThen (!table.holdsNested isRam r) (w.fault x .misplaced)
  | none, _ => (w.serves x).bind fun page =>
    guardThen (!w.settled.contains site || p.allows .nestedFaultKeepsPage)
      (w.address page isRam r x)

def resolve (site : GuestUse) (x : GuestAccess) :
    TranslateOracle → Option (Option MemEvent × Translation)
  | .noWalk => do pure (none, ← unwalked isRam r x (NestedWalk.root r))
  | .cached k => do
    let w ← (g.lookup r x.address)[k]?
    pure (none, ← consult p isRam r site x w)
  | .fault k => do
    let w ← (g.lookup r x.address)[k]?
    let table ← w.result.table?
    let cause ← g.faultCause r (w.next cpu r x.address e) x site
    pure (some (Tlb.read (!site.code) (w.entry table x.address) e),
      (w.next cpu r x.address e).fault x cause)
  | .logFull k => do
    let w ← (g.lookup r x.address)[k]?
    guardThen (g.logFull r && w.lacksFlag x) (none, w.fault x .logFull)
  | .largeApic => guardThen (g.largeOnApic r x) (none, allowedBut x .apicPage)
  | .wideTable => guardThen (g.marksBeyond r site x) (none, .unmodelled)
  | .setDirty _ | .outsideRam _ _ | .placed _ _ | .nested _ _ | .markRefused _ _ => none

def translate (q : Lookup) : TranslateOracle → Option (Option MemEvent × Translation × GuestTlb)
  | .placed first k => do
    let x ← q.linear?
    let y ← Tlb.translate p cpu isRam r x.1 x.2 (g.walks r) e first
    let m ← (g.placesOf r (g.nestedAccesses cpu r q) y.1)[k]?
    guardThen y.2.1.isPageFault (m, y.2.1, g.setWalks r y.2.2)
  | .nested j second => do
    let x ← (g.nestedAccesses cpu r q)[j]?
    let y ← resolve p cpu isRam r g e (q.site r x.target.address) x.target second
    guardThen (x.final || !y.2.reachesPage) (y.1, y.2, g)
  | .markRefused j k => do
    let x ← q.linear?
    let w ← ((g.walks r).lookup r x.1)[j]?
    let table ← w.result.table?
    let a := w.entryAddress table x.1
    let v ← (g.lookup r a)[k]?
    let page ← v.serves (.ofTable r a (marks := false) writeBackType)
    let cause ← v.faultCause (.ofTable r a (marks := true) writeBackType) (q.site r a)
    guardThen (g.mustWrite cpu r x.1 x.2 w e)
      (some ((Tlb.read (!x.2.isFetch) (w.entry table x.1) e).moved (v.target page)),
        v.fault (.ofTable r a (marks := true) writeBackType) cause, g)
  | .noWalk | .cached _ | .setDirty _ | .fault _ | .outsideRam _ _ | .logFull _ | .largeApic
  | .wideTable => none

def setNestedDirty (x : GuestAccess) : DirtyOracle → Option (MemEvent × GuestTlb)
  | .mark k => do
    let w ← (g.lookup r x.address)[k]?
    let table ← w.result.table?
    let page ← (w.next cpu r x.address e).result.page?
    guardThen (g.marksBelow r w && x.access.stores && !page.dirty
        && (w.next cpu r x.address e).setsDirty x)
      (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty,
        (g.logging r x page).add ((w.next cpu r x.address e).dirtied page))
  | .apart j k => do
    let old ← (g.lookup r x.address)[j]?
    let page ← old.result.page?
    let w ← (g.lookup r x.address)[k]?
    let table ← w.result.table?
    let now ← (w.next cpu r x.address e).result.page?
    guardThen
      (p.allows .refusingEntryMarked && old.allows x && !(page.dirty && old.permissions.accessed)
        && g.marksBelow r w && x.access.stores)
      (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty, g.logging r x now)

def fill : GuestFillOracle → Option (MemEvent × GuestTlb)
  | .guest first k => do
    let y ← Tlb.fill p cpu r (g.walks r) e first
    pure (← (g.places r y.1)[k]?, g.setWalks r y.2)
  | .extend k a => do
    let w ← (g.lookup r a)[k]?
    let table ← w.result.table?
    guardThen (!(w.next cpu r a e).failed || p.allows .earlyWalkFault)
      (Tlb.read (faults := false) (w.entry table a) e, g.add (w.next cpu r a e))
  | .setAccessed k a => do
    let w ← (g.lookup r a)[k]?
    let table ← w.result.table?
    guardThen (!(w.next cpu r a e).failed && g.accessesBelow r w
        && !(w.next cpu r a e).permissions.accessed)
      (Tlb.markEvent (w.entry table a) e w.owner.setAccessed, g.add (w.next cpu r a e).accessed)
  | .tableDirty q j k => do
    let x ← (g.uses cpu r q)[j]?
    let y ← setNestedDirty p cpu r g e x k
    guardThen x.purpose.isTable y

def setDirty (q : Lookup) : GuestDirtyOracle → Option (MemEvent × GuestTlb)
  | .guest first k => do
    let x ← q.linear?
    let y ← Tlb.translate p cpu (fun _ => true) r x.1 x.2 (g.walks r) e first
    let m ← (g.places r (← y.1))[k]?
    guardThen (!y.2.1.isPageFault) (m, g.setWalks r y.2.2)
  | .apart i j k => do
    let x ← q.linear?
    let y ← Tlb.setDirty p cpu r x.1 x.2 (g.walks r) e i j
    pure (← (g.places r y.1)[k]?, g.setWalks r y.2)
  | .nested j k => do setNestedDirty p cpu r g e (← (g.uses cpu r q)[j]?) k

end GuestTlb

end X86
