-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestTlb

/-! The paging rules for guests. -/

@[expose] public section
namespace X86
namespace GuestTlb

def allowedBut (x : GuestAccess) (cause : NestedFaultCause) : Translation :=
  .pageFault (.nested
    { target := x, cause := cause, shadow := false, suppressVe := none
      readable := true, writable := true, executable := true, user := true })

/-- The answer without a second table. A large page may miss the APIC-access page, and no table may
lie on it. SDM 3C 32.4.5 and 32.4.6.2. -/
def unnestedAddress (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) : Translation :=
  if r.onApicAccessPage x.address && x.purpose != .largePage then
    allowedBut x (if x.purpose.isPage then .apicPage else .misplaced)
  else if !r.cr0.cd && x.type == writeBackType && isRam x.address then .ok x.address
  else .unmodelled

def largeOnApic (r : Paging) (g : GuestTlb) (x : GuestAccess) : Bool :=
  (x.purpose == .largePage && r.onApicAccessPage x.address) ||
    (g.lookup r x.address).any fun w =>
      w.level != .pt && (w.serves x).isSome && w.endsOn r.apicPage x.address

/-- A page found earlier lacks a flag, and the path now leads through a table whose address is too
wide for EPT: not even the root covers it. -/
def marksBeyond (r : Paging) (g : GuestTlb) (site : GuestUse) (x : GuestAccess) : Bool :=
  r.usesEpt && x.purpose.isTable && (g.lookup r x.address).isEmpty &&
    site.linear.any fun page =>
      ((g.walks r).lookup r (Bits.ofNat 64 (page * pageBytes))).any (·.lacksFlag)

variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb)
    (site : GuestUse) (x : GuestAccess) in
/-- Answers of the second table. -/
inductive Resolve : Option MemEvent → Translation → Prop
  | unnested (off : NestedWalk.root r = none) : Resolve none (unnestedAddress isRam r x)
  | beyond (root : NestedWalk)
      (on : NestedWalk.root r = some root) (wide : root.covers x.address = false) :
      Resolve none (NestedWalk.beyond x)
  | misplacedTable (w : NestedWalk) (table : PhysFrame)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (outside : table.holdsNested isRam r = false) :
      Resolve none (w.fault x .misplaced)
  | hit (w : NestedWalk) (page : Page)
      (held : w ∈ g.lookup r x.address) (serves : w.serves x = some page)
      (kept : !w.settled.contains site || p.allows .nestedFaultKeepsPage) :
      Resolve none (w.address page isRam r x)
  | fault (w : NestedWalk) (table : PhysFrame) (e : PageEntry) (cause : NestedFaultCause)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (refused : g.faultCause r (w.next cpu r x.address e) x site = some cause) :
      Resolve (some (Tlb.read (!site.code) (w.entry table x.address) e))
        ((w.next cpu r x.address e).fault x cause)
  | stale (w : NestedWalk) (cause : NestedFaultCause)
      (allowed : (w.failed && site.code) || (!w.failed && p.allows .spuriousPageFault))
      (held : w ∈ g.lookup r x.address) (refused : w.faultCause x site = some cause) :
      Resolve none (w.fault x cause)
  | logFull (w : NestedWalk)
      (held : w ∈ g.lookup r x.address) (full : g.logFull r && w.lacksFlag x) :
      Resolve none (w.fault x .logFull)
  /-- A large page may also reach the APIC-access page. SDM 3C 32.4.5. -/
  | largeApic (reaches : g.largeOnApic r x) : Resolve none (allowedBut x .apicPage)
  /-- The walk that sets flags may cut a table's address that is too wide for EPT, which is not
  modelled. -/
  | wideTable (marks : g.marksBeyond r site x) : Resolve none .unmodelled

variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (g : GuestTlb) in
/-- Answers to a lookup: a fault in the guest's own tables, or an answer of the second table.
SDM 3C 31.3.3.3, APM 2 15.25.6. -/
inductive Translate : Lookup → Option MemEvent → Translation → GuestTlb → Prop
  | pageFault {la : Bits 64} {acc : Access} {e e' : Option MemEvent} {cause : PageFaultCause}
      {t : Tlb} (first : Tlb.Translate p cpu isRam r la acc (g.walks r) e (.pageFault cause) t)
      (placed : e' ∈ g.placesOf r (g.nestedAccesses cpu r (.linear la acc)) e) :
      Translate (.linear la acc) e' (.pageFault cause) (g.setWalks r t)
  | nested {q : Lookup} {e : Option MemEvent} {a : Translation} (x : NestedAccess)
      (needed : x ∈ g.nestedAccesses cpu r q)
      (second : Resolve p cpu isRam r g (q.site r x.target.address) x.target e a)
      (ends : x.final || !a.reachesPage) : Translate q e a g
  /-- The second table refuses the write of a flag to the guest's table. -/
  | markRefused {la : Bits 64} {acc : Access} (w : Walk) (table : PhysFrame) (e : PageEntry)
      (v : NestedWalk) (page : Page) (a : PAddr) (cause : NestedFaultCause)
      (held : w ∈ (g.walks r).lookup r la) (reached : w.result = .table table)
      (must : g.mustWrite cpu r la acc w e)
      (entry : a = w.entryAddress table la) (through : v ∈ g.lookup r a)
      (reads : v.serves (.ofTable r a (marks := false) writeBackType) = some page)
      (refused : v.faultCause (.ofTable r a (marks := true) writeBackType)
        (Lookup.site (.linear la acc) r a) = some cause) :
      Translate (.linear la acc)
        (some ((Tlb.read (!acc.isFetch) (w.entry table la) e).moved (v.target page)))
        (v.fault (.ofTable r a (marks := true) writeBackType) cause) g

variable (p : Profile) (cpu : CpuModel) (r : Paging) (g : GuestTlb) (x : GuestAccess) in
/-- Marking a page of the second table dirty, in a step before the write. `apart` is the race of
SDM 3A 5.8, first note (3C 31.3.5 has the same flags); the write does not go through. -/
inductive SetNestedDirty : MemEvent → GuestTlb → Prop
  | mark (w : NestedWalk) (table : PhysFrame) (page : Page) (e : PageEntry)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (above : g.marksBelow r w) (write : x.access.stores)
      (leaf : (w.next cpu r x.address e).result = .page page) (clean : page.dirty = false)
      (allows : (w.next cpu r x.address e).setsDirty x) :
      SetNestedDirty (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty)
        ((g.logging r x page).add ((w.next cpu r x.address e).dirtied page))
  | apart (old w : NestedWalk) (table : PhysFrame) (page now : Page) (e : PageEntry)
      (allowed : p.allows .refusingEntryMarked)
      (oldHeld : old ∈ g.lookup r x.address) (oldReached : old.result = .page page)
      (allows : old.allows x) (unmarked : (page.dirty && old.permissions.accessed) = false)
      (held : w ∈ g.lookup r x.address) (reached : w.result = .table table)
      (above : g.marksBelow r w) (write : x.access.stores)
      (leaf : (w.next cpu r x.address e).result = .page now) :
      SetNestedDirty (Tlb.markEvent (w.entry table x.address) e w.owner.setDirty)
        (g.logging r x now)

variable (p : Profile) (cpu : CpuModel) (r : Paging) (g : GuestTlb) in
/-- What the walker may do at any time while the guest runs. -/
inductive Fill : MemEvent → GuestTlb → Prop
  | guest {e e' : MemEvent} {t : Tlb}
      (first : Tlb.Fill p cpu r (g.walks r) e t) (placed : e' ∈ g.places r e) :
      Fill e' (g.setWalks r t)
  | extend (w : NestedWalk) (table : PhysFrame) (a : PAddr) (e : PageEntry)
      (held : w ∈ g.lookup r a) (reached : w.result = .table table)
      (valid : !(w.next cpu r a e).failed || p.allows .earlyWalkFault) :
      Fill (Tlb.read (faults := false) (w.entry table a) e) (g.add (w.next cpu r a e))
  | setAccessed (w : NestedWalk) (table : PhysFrame) (a : PAddr) (e : PageEntry)
      (held : w ∈ g.lookup r a) (reached : w.result = .table table)
      (valid : (w.next cpu r a e).failed = false) (above : g.accessesBelow r w)
      (clear : (w.next cpu r a e).permissions.accessed = false) :
      Fill (Tlb.markEvent (w.entry table a) e w.owner.setAccessed)
        (g.add (w.next cpu r a e).accessed)
  | tableDirty {e : MemEvent} {g' : GuestTlb} (q : Lookup) (x : GuestAccess)
      (used : x ∈ g.uses cpu r q) (table : x.purpose.isTable)
      (dirty : SetNestedDirty p cpu r g x e g') : Fill e g'

variable (p : Profile) (cpu : CpuModel) (r : Paging) (g : GuestTlb) in
/-- Dirty flags set while a write waits for its translation, in the second table if `nested`. -/
inductive SetDirty : Lookup → (nested : Bool) → MemEvent → GuestTlb → Prop
  | guest {la : Bits 64} {acc : Access} {e e' : MemEvent} {a : Translation} {t : Tlb}
      (first : Tlb.Translate p cpu (fun _ => true) r la acc (g.walks r) (some e) a t)
      (placed : e' ∈ g.places r e) (passed : a.isPageFault = false) :
      SetDirty (.linear la acc) false e' (g.setWalks r t)
  | apart {la : Bits 64} {acc : Access} {e e' : MemEvent} {t : Tlb}
      (first : Tlb.SetDirty p cpu r la acc (g.walks r) e t) (placed : e' ∈ g.places r e) :
      SetDirty (.linear la acc) false e' (g.setWalks r t)
  | nested {q : Lookup} {e : MemEvent} {g' : GuestTlb} (x : GuestAccess)
      (used : x ∈ g.uses cpu r q) (dirty : SetNestedDirty p cpu r g x e g') : SetDirty q true e g'

end GuestTlb
end X86
