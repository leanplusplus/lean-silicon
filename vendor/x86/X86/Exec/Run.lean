-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Outcome
public import X86.Exec.Interp

/-! Running a machine. A schedule proposes actions, best first, and the first legal one is taken.
`scheduleBy` turns a stream of `Pick`s into a schedule. It leaves out devices, `readAhead`, early
dirty flags, fetches that use or keep prefetched bytes, `outsideRam`, `largeApic`, `wideTable`,
`logFull`, guest walks that no access waits for, skipped or split shootdowns, lost startup signals
and ignored INITs. -/

@[expose] public section
namespace X86
variable {n : Nat}

abbrev Schedule (n : Nat) := (step : Nat) → X86Machine n → List (Action n)

/-- What the scheduler decides in one step. -/
structure Pick where
  processor : Nat
  /-- Try this background action first. -/
  background : Option Nat
  /-- Answers `any`, `choice`, `random` and port input, and aims other actions. -/
  value : Nat

namespace Interp
variable (isa : Isa) (cfg : Config n)

/-- Take up to `fuel` steps, numbered from `step`. Stop early at a final outcome, or if no proposed
action is legal. -/
def run (schedule : Schedule n) (step : Nat) :
    (fuel : Nat) → X86Machine n → X86Machine n
  | .zero, s => s
  | .succ fuel, s =>
    if s.outcome != .running then s else
    match (schedule step s).findSome? (next isa cfg s) with
    | some y => run schedule (step + 1) fuel y.2
    | none => s

variable (s : X86Machine n) (i : Fin n)

def oracle (number : Nat) (flag : Bool) : Oracle :=
  { number := number, flag := flag, code := none, register := none, entry := 0#64
    lookup := .noWalk }

def lookUp (e : PageEntry) (choice : TranslateOracle) : Action n :=
  .processor i (.execute { oracle 0 false with entry := e, lookup := choice }) 0

/-- The held tables for `la`, by position, each with the address of its entry. -/
def tables (la : Bits 64) : List (Walk × Nat × PAddr) :=
  let c := s.processors.get i
  (c.tlb.lookup c.regs.paging la).zipIdx.filterMap fun x => x.1.result.table?.map fun table =>
    (x.1, x.2, x.1.entryAddress table la)

def entry (memory : Contents) (a : PAddr) : PageEntry := memory.read 64 (List.range' a 8)

def deeper (x y : Walk × Nat × PAddr) : Walk × Nat × PAddr :=
  if y.1.shift <ᵇ x.1.shift then y else x

/-- Continue from the lowest table reached through marked entries. -/
def walkOn (la : Bits 64) : List (Action n) :=
  match (tables s i la).filter (·.1.permissions.accessed) with
  | [] => []
  | first :: rest =>
    let x := (rest.foldl deeper first).2
    let e := entry (s.mem.view (.processor i)) x.2
    [lookUp i e (.setDirty x.1), lookUp i e (.fault x.1), .propagate (.processor i) 0,
     .processor i (.walk e (.setAccessed x.1 la)) 0, .processor i (.walk e (.extend x.1 la)) 0]

def lowest {α : Type} (shift : α → Nat) (xs : List α) : List α :=
  xs.filter fun x => xs.all fun y => shift x ≤ᵇ shift y

/-- Answer need `j` of a guest, or continue in the second table. -/
def resolveOn (x : GuestAccess) (j : Nat) : List (Action n) :=
  let c := s.processors.get i
  let held := (c.guestTlb.lookup c.regs.paging x.address).zipIdx
  let tables := held.filter fun y =>
    y.1.permissions.accessed && y.1.result.table?.isSome && y.1.settled.isEmpty
  lookUp i 0#64 (.nested j .noWalk) :: held.map (fun y => lookUp i 0#64 (.nested j (.cached y.2)))
    ++ (lowest (·.1.shift) tables).flatMap fun y => y.1.result.table?.toList.flatMap fun table =>
      let e := entry (s.mem.view (.processor i)) ((y.1.entry table x.address).headD 0)
      [lookUp i e (.nested j (.fault y.2)), .propagate (.processor i) 0,
       .processor i (.guestSetDirty e (.nested j (.mark y.2))) 0,
       .processor i (.guestWalk e (.setAccessed y.2 x.address)) 0,
       .processor i (.guestWalk e (.extend y.2 x.address)) 0]

/-- Where a guest's table entry is, if a held walk says so. -/
def served (x : GuestAccess) : Option PAddr :=
  let c := s.processors.get i
  if c.regs.paging.nested.isNone then some x.address else
    (c.guestTlb.lookup c.regs.paging x.address).findSome? fun w =>
      (w.serves x).map (w.target · x.address)

def guestWalkOn (needs : List (NestedAccess × Nat)) (la : Bits 64) (acc : Access) :
    List (Action n) :=
  let c := s.processors.get i
  let held := ((c.guestTlb.walks c.regs.paging).lookup c.regs.paging la).zipIdx
  let tables := held.filter fun y => y.1.permissions.accessed && y.1.result.table?.isSome
  held.map (fun y => lookUp i 0#64 (.placed (.cached y.2) 0)) ++
    (lowest (·.1.shift) tables).flatMap fun y => y.1.result.table?.toList.flatMap fun table =>
      (needs.filter (·.1.target.address == y.1.entryAddress table la)).flatMap fun x =>
        ((served s i x.1.target).toList.flatMap fun a =>
          let e := entry (s.mem.view (.processor i)) a
          [.processor i (.guestSetDirty e (.guest (.setDirty y.2) 0)) 0,
           lookUp i e (.placed (.fault y.2) 0),
           .propagate (.processor i) 0,
           .processor i (.guestWalk e (.guest (.setAccessed y.2 la) 0)) 0,
           if (y.1.next (cfg.cpu i) c.regs.paging la e).unmarked c.regs.paging acc
           then lookUp i e (.markRefused y.2 1)
           else .processor i (.guestWalk e (.guest (.extend y.2 la) 0)) 0])
        ++ resolveOn s i x.1.target x.2

/-- A page that may stay clean is marked first. -/
def guestLookUp (q : Lookup) : List (Action n) :=
  let c := s.processors.get i
  let needs := (c.guestTlb.nestedAccesses (cfg.cpu i) c.regs.paging q).zipIdx
  let marked := !c.regs.paging.cr0.pg || q.linear?.all fun x =>
    ((c.guestTlb.walks c.regs.paging).lookup c.regs.paging x.1).any fun w =>
      w.result.page?.isSome && !w.unmarked c.regs.paging x.2
  (needs.filter (·.1.final && marked)).flatMap (fun x => resolveOn s i x.1.target x.2)
    ++ q.linear?.toList.flatMap fun x => guestWalkOn cfg s i needs x.1 x.2

def oneOf {α : Type} (xs : List α) (k : Nat) : Option α := xs[k % xs.length]?

/-- An odd `value` draws `value / 2`; an even one finds no random number ready. -/
def draw (value : Nat) : Option (Bits 64) := guardThen (value % 2 == 1) (Bits.ofNat 64 (value / 2))

def respond (value : Nat) : Req → List (Action n)
  | .any bound => [.processor i (.execute (oracle (value % (bound + 1)) false)) 0]
  | .choice d => [.processor i (.execute (oracle 0 ((cfg.profile d).pick (value % 2 == 1)))) 0]
  | .translate la acc =>
    let c := s.processors.get i
    if c.regs.virt.inGuest then guestLookUp cfg s i (.linear la acc) else
    let usable := (c.tlb.lookup c.regs.paging la).zipIdx.filter fun x =>
      (Tlb.consult cfg.profile (cfg.cpu i) cfg.isRam c.regs.paging la acc c.tlb x.1).isSome
    match oneOf usable value with
    | some x => [lookUp i 0#64 (.cached x.2)]
    | none => lookUp i 0#64 .noWalk :: walkOn s i la
  | .translatePhysical a kind => guestLookUp cfg s i (.physical a kind)
  | .platform .random => [.processor i (.execute { oracle 0 false with register := draw value }) 0]
  | q => [.processor i (.execute (complete cfg s i (oracle value false) q)) 0]

def receives : List (Action n) :=
  (s.platform.inFlight.zipIdx.filter (·.1.1 == i)).map fun x => .processor i (.receive x.1.2) x.2

def shootdowns (keepCode : Bool) : List (Action n) :=
  (s.platform.shootdowns.zipIdx.filter (·.1.target == i)).map fun x => .shootdown x.2 keepCode

/-- One time in four take a shootdown, or drain a store that holds it up. -/
def shootdownSometimes (value : Nat) : List (Action n) :=
  if value % 4 != 0 || (shootdowns s i false).isEmpty then []
  else shootdowns s i false ++ [.propagate (.processor i) 0]

/-- Keep the buffer and the held walks to about 16 entries. -/
def makeRoom : List (Action n) :=
  (if 16 <ᵇ (s.mem.buffer.get (.processor i)).length then [.propagate (.processor i) 0] else [])
    ++ [.processor i (.evict 16) 0]

def interrupt (a : AcceptOracle) : Action n := .processor i (.interrupt a) 0

/-- Some vector in the class of the highest request. -/
def rival (value : Nat) : Bits 8 :=
  priorityClass ((s.processors.get i).apic.deliverable.getD 0#8) ++ Bits.ofNat 4 value

/-- The events to try, most urgent first. -/
def events (value : Nat) : List AcceptOracle :=
  let rivals := if cfg.profile.allows .earlierVectorFirst then [rival s i value] else []
  [.init, .sipi, .nmi, .extInt] ++ rivals.map .earlier ++ [.vector, .user]

/-- What only a guest needs between instructions. -/
def tendGuest : List (Action n) :=
  if !(s.processors.get i).regs.virt.inGuest then [] else
    [.processor i (.evictLinear 16) 0, .processor i (.evictNested 32) 0] ++
      Arrival.all.map fun x => interrupt i (.diverted x)

def chooseTimer (value : Nat) : Action n :=
  let running := (s.processors.get i).apic.preemptionTimer != .stopped
  .timer i (if running && value % 4 <ᵇ 2 then .preemption else .apic)

/-- Move processor `i` forward, or else its buffer, its messages or its clock. -/
def progress (value : Nat) : List (Action n) :=
  let work : List (Action n) :=
    match (s.processors.get i).status with
    | .running _ (.ask q _) => respond cfg s i value q
    | _ =>
      makeRoom s i ++ shootdownSometimes s i value ++ (events cfg s i value).map (interrupt i) ++
        tendGuest s i ++ [.processor i (.execute (oracle 0 false)) 0]
  work ++ .propagate (.processor i) 0 :: receives s i ++
    [if value % 2 == 0 then .tick i else chooseTimer s i value]

def walks (memory : Contents) (la : Bits 64) : List (Action n) :=
  (oneOf (tables s i la) la.toNat).toList.flatMap fun x =>
    let e := entry memory x.2.2
    [.processor i (.walk e (.extend x.2.1 la)) 0, .processor i (.walk e (.setAccessed x.2.1 la)) 0]

/-- Look at one lease, or write a byte of it. -/
def leaseUses (value : Nat) : List (Action n) :=
  (oneOf (s.processors.get i).leases value).toList.flatMap fun x =>
    let now := x.seen.loc.map fun a => (a, (s.mem.view (.processor i)).get a)
    let a := x.start + value / 256 % x.size
    let change : ByteUpdate := ⟨a, s.mem.contents.get a, Bits.ofNat 8 value⟩
    [.processor i (.lease (.load now)) 0, .processor i (.lease (.rmw .implicit [change])) 0]

/-- Steps around processor `i` that may come before its `progress`. At most 64 bytes are
prefetched. -/
def background (value : Nat) : List (Action n) :=
  let slot := value % (s.mem.buffer.get (.processor i)).length
  let la := Bits.ofNat 64 value
  [.propagate (.processor i) 0, .propagate (.processor i) slot,
   .repeatStore (.processor i) slot,
   .processor i (.evict (value % (s.processors.get i).tlb.length)) 0,
   .processor i (.execute (oracle 0 false)) 0,
   .tick i, chooseTimer s i value] ++ receives s i ++ shootdowns s i (value % 2 == 1)
    ++ leaseUses s i value
    ++ walks s i (s.mem.view (.processor i)) la ++ walks s i s.mem.contents la
    ++ if (s.mem.prefetched.get (.processor i)).length <ᵇ 64 then [.processor i (.prefetch value) 0]
      else []

def scheduleBy (picks : Nat → Pick) : Schedule n := fun step s =>
  let pick := picks step
  match oneOf (List.finRange n) pick.processor with
  | none => []
  | some i =>
    (pick.background.bind fun k => oneOf (background s i pick.value) k).toList
      ++ progress cfg s i pick.value

end Interp
end X86
