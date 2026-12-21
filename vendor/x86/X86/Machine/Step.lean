-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Label
public import X86.Machine.Shootdown
public import X86.Machine.Timers

/-! Every step the machine can take. A processor starts an instruction, answers its requests one at
a time, and installs the new registers. Where an answer comes from outside, the processor's rule
allows any value and names it in its event; the step happens only if memory or the platform serves
that event. Processors, memory and devices interleave arbitrarily. Paging reads the saved registers,
so a change to its controls counts once it is saved. The memory system `M` is a parameter, which
`machine` sets to `x86Memory`. -/

@[expose] public section
namespace X86

/-! ## How each request is answered -/

namespace Processor
variable (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool)

/-- Processor `c` answers a request, with the event it shows and its state after. -/
inductive Answer (c : Processor) : (q : Req) → q.Ans → ProcessorEvent → Processor → Prop
  | any {bound v : Nat} (within : v ≤ bound) : Answer c (.any bound) v .tau c
  | choice {d : Choice} {b : Bool} (ok : (p d).admits b) :
      Answer c (.choice d) b .tau c
  | translate {la : Bits 64} {acc : Access} {e : Option MemEvent} {a : Translation} {m : Mmu}
      (answer : c.mmu.Translate p cpu isRam c.regs.paging (.linear la acc) e a m) :
      Answer c (.translate la acc) a (.ofTranslation e) { c with mmu := m }
  | translatePhysical {x : PAddr} {kind : AccessKind} {e : Option MemEvent} {a : Translation}
      {m : Mmu} (answer : c.mmu.Translate p cpu isRam c.regs.paging (.physical x kind) e a m) :
      Answer c (.translatePhysical x kind) a (.ofTranslation e) { c with mmu := m }
  | fetch {loc : Loc} {b : Option (List Byte)} : Answer c (.fetch loc) b (.memory (.fetch loc b)) c
  | load {loc : Loc} {v : loc.Value} : Answer c (.load loc) v (.memory (.load (loc.place v))) c
  | store {kind : StoreKind} {bytes : Bytes} :
      Answer c (.store kind bytes) () (.memory (.store kind bytes)) c
  | rmw {who : RmwKind} {loc : Loc} {f : loc.Value → loc.Value} {old : loc.Value} :
      Answer c (.rmw who loc f) old (.memory (.rmw who (loc.change old (f old)))) c
  | fence {f : Fence} : Answer c (.fence f) () (.memory (.fence f)) c
  | persist {f : Regs → Regs} : Answer c (.persist f) () .tau { c with regs := f c.regs }
  | changeTlb {v : TlbOp} : Answer c (.changeTlb v) () .tau (c.changeTlb v)
  | readApic : Answer c .readApic c.apic .tau c
  | writeApic {f : Apic → Apic} : Answer c (.writeApic f) () .tau { c with apic := f c.apic }
  | platform {q : PlatformReq} {a : q.Ans} : Answer c (.platform q) a (.platform q a) c
  | virt {q : VirtReq} : Answer c (.virt q) (c.answerVirt isRam q) .tau c

/-! ## Steps of one processor -/

inductive Step (c : Processor) : ProcessorEvent → Processor → Prop
  -- ## Executing
  /-- Begin the next instruction. -/
  | start (ready : c.status = .ready) : Step c .tau (c.enter isa cpu .instruction)
  /-- Answer the request it waits for. -/
  | answer {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {e : ProcessorEvent}
      {c' : Processor} (asking : c.status = .running entry (.ask q k))
      (answer : Answer p cpu isRam c q a e c') :
      Step c e
        { c' with status := .running entry (k a)
                  readAhead := c.readAhead.bind (·.after c.regs.paging e.isWalkUpdate q) }
  /-- Answer the request with bytes that were read ahead. -/
  | answerEarly {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {e : MemEvent}
      {x : ReadAhead} (asking : c.status = .running entry (.ask q k)) (held : c.readAhead = some x)
      (answer : x.answer q = some (a, e)) :
      Step c (.early e) { c with status := .running entry (k a), readAhead := some x.pop }
  /-- Finish, and save the new registers. -/
  | commit {entry : EntryPoint} {r : Regs} (finished : c.status = .running entry (.ret r)) :
      Step c (.commit entry r) { c with regs := r, status := .ready }
  /-- Finish by halting, shutting down, or waiting for an event or a startup signal. -/
  | stop {entry : EntryPoint} {s : Stop} (stopping : c.status = .running entry (.exit (.stop s))) :
      Step c (.commit entry c.regs) { c with status := .stopped s }
  /-- Go on from the saved registers. -/
  | resume {entry : EntryPoint} (resuming : c.status = .running entry (.exit .resume)) :
      Step c (.commit entry c.regs) { c with status := .ready, readAhead := none }
  /-- A wait may end at any time. -/
  | wake {masked : Bool} (waiting : c.status = .stopped (.waiting masked)) :
      Step c .tau { c with status := .ready }
  -- ## Exceptions and interrupts
  /-- Give up the computation and begin to deliver its exception. -/
  | raise {entry : EntryPoint} {e : Exception}
      (raised : c.status = .running entry (.exit (.raise e))) :
      Step c (.raise e) ({ c with readAhead := none }.enter isa cpu (.exception e))
  /-- Between computations, accept an interrupt, INIT or a startup signal. -/
  | interrupt {e : Accepted} {a : Apic}
      (admitted : c.status.accepts e) (accepted : Accept p c.regs c.apic e a) :
      Step c (.interrupt e)
        ({ c with apic := a, readAhead := none }.enter isa cpu (.accepted e c.status.stop?))
  /-- A message reaches the interrupt controller. -/
  | receive {m : ApicSignal} : Step c (.receive m) { c with apic := c.apic.receive m }
  /-- A startup signal is lost while INIT is pending, but not in a VMX guest, since one that waits
  for the signal blocks INIT. SDM 3C 28.2. -/
  | lose {page : Bits 8} (allowed : p.allows .startupLost)
      (early : c.apic.initPending && !c.regs.virt.inVmxGuest) :
      Step c (.receive (.sipi page)) c
  -- ## Speculation
  /-- Read or mark a page-table entry unasked. -/
  | walk {e : MemEvent} {m : Mmu} (fill : c.mmu.Fill p cpu c.regs.paging e m) :
      Step c (.speculative e) { c with mmu := m }
  /-- Mark a page dirty for a write that still waits for its translation. Early reads survive a mark
  in the second table of a guest. -/
  | setDirty {entry : EntryPoint} {q : Req} {k : q.Ans → Prog Regs} {x : Lookup} {e : MemEvent}
      {nested : Bool} {m : Mmu} (asking : c.status = .running entry (.ask q k))
      (marked : c.mmu.SetDirty p cpu c.regs.paging x nested e m) (lookup : q.lookup = some x) :
      Step c (.speculative e) { c with mmu := m, readAhead := if nested then c.readAhead else none }
  /-- Read ahead while a translation is awaited. -/
  | readAhead {entry : EntryPoint} {la : Bits 64} {acc : Access} {k : Translation → Prog Regs}
      {e : MemEvent} {m : Mmu} {x : ReadAhead} (allowed : p.allows .loadPassesWalk)
      (asking : c.status = .running entry (.ask (.translate la acc) k))
      (step : ReadAhead.Step p cpu isRam c.regs.paging la acc c.mmu c.readAhead e m x) :
      Step c (.speculative e) { c with mmu := m, readAhead := some x }
  /-- Forget a cached translation. -/
  | evict {m : Mmu} (evicted : c.mmu.Evict m) : Step c .evict { c with mmu := m }
  /-- Copy a byte of code before it is needed. -/
  | prefetch {a : PAddr} (allowed : p.allows .staleCode)
      (code : c.mmu.mayHoldCode p isRam c.regs.paging a) :
      Step c (.speculative (.prefetch a)) c
  /-- Touch a control structure of a virtual machine. -/
  | lease {e : MemEvent} {c' : Processor} (used : c.useLease e = some c') :
      Step c (.speculative e) c'

end Processor

/-! ## How the rest of the machine serves a processor's event -/

namespace Platform
variable {n : Nat} (cfg : Config n) (s : Platform n)

inductive Serve (i : Fin n) : (q : PlatformReq) → q.Ans → Platform n → Prop
  | invlpgb {f : TlbFlush} : Serve i (.invlpgb f) () (s.startShootdown i f)
  | tlbsync : Serve i .tlbsync (s.shootdownPending i) s
  | readMsr {index : Bits 32} : Serve i (.readMsr index) (getMsr cfg s i index) s
  | writeMsr {index : Bits 32} {v : Bits 64} :
      Serve i (.writeMsr index v) () (setMsr cfg s i index v)
  | ipi {m : ApicMessage} : Serve i (.ipi m) () (s.post (targets cfg m))
  | eoi {vector : Bits 8} : Serve i (.eoi vector) () s
  | portIn {port : Port} {v : port.Value} : Serve i (.portIn port) v s
  | portOut {port : Port} {v : port.Value} : Serve i (.portOut port v) () s
  | random {v : Option (Bits 64)} : Serve i .random v s
  | clock : Serve i .clock (s.time.get i) s

end Platform

namespace Machine
variable {n : Nat} {Mem : Type} (isa : Isa) (cfg : Config n) (M : MemorySystem (Fin n) Mem)

/-- What an event of processor `i` does outside it. -/
inductive Serve (s : Machine n Mem) (i : Fin n) : ProcessorEvent → Machine n Mem → Prop
  | alone {e : ProcessorEvent} (isLocal : e.isLocal) : Serve s i e s
  | memory {e : ProcessorEvent} {x : MemEvent} {m : Mem}
      (access : e.access = some x) (served : M s.mem (.processor i, some x) m) :
      Serve s i e { s with mem := m }
  | platform {q : PlatformReq} {a : q.Ans} {t : Platform n}
      (served : Platform.Serve cfg s.platform i q a t) :
      Serve s i (.platform q a) { s with platform := t }
  | receive (before after : List (Fin n × ApicSignal)) {m : ApicSignal}
      (sent : s.platform.inFlight = before ++ (i, m) :: after)
      (inTurn : Platform.mayArrive cfg before i m) :
      Serve s i (.receive m) { s with platform.inFlight := before ++ after }

/-! ## Steps of the machine -/

inductive Step (s : Machine n Mem) : Label n → Machine n Mem → Prop
  /-- A processor steps, and its event is served. -/
  | processor {i : Fin n} {e : ProcessorEvent} {c : Processor} {t : Machine n Mem}
      (step : Processor.Step isa cfg.profile (cfg.cpu i) cfg.isRam (s.processors.get i) e c)
      (served : Serve cfg M s i e t) :
      Step s (.processor i e) { t with processors := s.processors.set i c }
  /-- Memory steps by itself. -/
  | memory {a : Agent (Fin n)} {m : Mem} (step : M s.mem (a, none) m) :
      Step s (.memory a) { s with mem := m }
  /-- A device reads or writes memory. -/
  | device {d : Nat} {e : DeviceAccess} {m : Mem} (served : M s.mem (.device d, some e.event) m) :
      Step s (.device d e) { s with mem := m }
  /-- A device sends an interrupt. -/
  | deviceInterrupt {m : ApicMessage} :
      Step s (.deviceInterrupt m) { s with platform := s.platform.post (Platform.targets cfg m) }
  /-- Time passes for one processor. -/
  | tick {i : Fin n} : Step s (.tick i) { s with platform := s.platform.tick i }
  /-- A timer of processor `i` counts down or fires. -/
  | timer {i : Fin n} {which : TimerKind} : Step s (.timer i which) (s.timerStep i which)
  /-- A processor carries out a broadcast invalidation, while no request is open. -/
  | shootdown (before after : List (PendingShootdown n)) {x : PendingShootdown n} {m : Mem}
      (sent : s.platform.shootdowns = before ++ x :: after)
      (between : (s.processors.get x.target).status.asking = false)
      (issuer : ShootdownOrdered cfg M s x x.issuer) (target : ShootdownOrdered cfg M s x x.target)
      (code : ShootdownPrefetch cfg M s.mem x.target m) :
      Step s (.shootdown x) ({ s with mem := m }.shootdown x (before ++ after))
  /-- A processor that the shootdown does not concern goes on undisturbed. -/
  | skipShootdown (before after : List (PendingShootdown n)) {x : PendingShootdown n}
      (sent : s.platform.shootdowns = before ++ x :: after)
      (allowed : cfg.profile.allows ((s.processors.get x.target).skippedUnder x.request))
      (bystander : (s.processors.get x.target).bystander x)
      (issuer : ShootdownOrdered cfg M s x x.issuer) :
      Step s (.shootdown x) { s with platform.shootdowns := before ++ after }
  /-- The translations expire first, and the rest follows in a second step. -/
  | splitShootdown (before after : List (PendingShootdown n)) {x : PendingShootdown n}
      (sent : s.platform.shootdowns = before ++ x :: after)
      (allowed : cfg.profile.allows .invlpgbSplits) (first : x.expired = false)
      (issuer : ShootdownOrdered cfg M s x x.issuer) :
      Step s (.shootdown x) (s.splitShootdown x (before ++ after))

end Machine

/-- The machine for an instruction set. -/
def machine {n : Nat} (isa : Isa) (cfg : Config n) : Lts (Label n) (X86Machine n) :=
  Machine.Step isa cfg (x86Memory cfg.profile)

end X86
