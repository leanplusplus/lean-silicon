-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Step
public import X86.Exec.EarlyReads

/-! An executable form of the step relation. An `Action` resolves all the nondeterminism of one
step, including a guess at what memory will answer; `next` checks it and computes the step. -/

@[expose] public section
namespace X86

/-- An answer for each kind of request. -/
structure Oracle where
  number : Nat
  flag : Bool
  code : Option (List Byte)
  register : Option (Bits 64)
  entry : PageEntry
  lookup : TranslateOracle

inductive ProcessorAction
  | execute (reply : Oracle)
  | interrupt (a : AcceptOracle)
  | receive (s : ApicSignal)
  | lose (page : Bits 8)
  | walk (entry : PageEntry) (a : FillOracle)
  | setDirty (entry : PageEntry) (old table : Nat)
  | readAhead (a : ReadAheadOracle)
  | answerEarly
  | evict (k : Nat)
  | guestWalk (entry : PageEntry) (a : GuestFillOracle)
  | guestSetDirty (entry : PageEntry) (a : GuestDirtyOracle)
  | evictLinear (k : Nat)
  | evictNested (k : Nat)
  | prefetch (a : PAddr)
  | lease (e : MemEvent)

inductive Action (n : Nat)
  /-- `k` is the position of a received message, or says how a fetch is served. -/
  | processor (i : Fin n) (a : ProcessorAction) (k : Nat)
  | propagate (a : Agent (Fin n)) (k : Nat)
  | repeatStore (a : Agent (Fin n)) (k : Nat)
  | device (d : Nat) (e : DeviceAccess)
  | deviceInterrupt (m : ApicMessage)
  | tick (i : Fin n)
  | timer (i : Fin n) (which : TimerKind)
  | shootdown (k : Nat) (keepCode : Bool)
  | skipShootdown (k : Nat)
  | splitShootdown (k : Nat)

namespace Interp
section
variable {π : Type} [DecidableEq π]

/-- 0: from memory, dropping the copies that cannot fail a fetch. 1: from memory or failing, with
all copies kept. Otherwise from copy `k - 2`. `Memory.Serve` has the sources. -/
def serveFetch (p : Profile) (m : Memory π) (i : Agent π) (loc : Loc) (b : Option (List Byte)) :
    (k : Nat) → Option (Memory π)
  | .zero => guardThen (b == m.fetched i loc) (m.afterFetch i [] (m.prefetched.get i))
  | .succ .zero =>
    let stale := loc.flatMap (m.stale i)
    let patched := b == m.fetched i loc || (b == none && stale.any (!·.rewritten))
    guardThen ((p.allows .patchUndefined && patched)
      || (b == none && p.allows .staleOwnCode && stale.any (·.rewritten))
      || (b == none && p.allows .streamedCodeMissed
        && (m.unsettled i loc || stale.any (·.streamed)))) m
  | .succ (.succ k) => do
    let held := m.prefetched.get i
    let x ← held[k]?
    let bytes := x.bytes.take loc.length
    guardThen (!x.rewritten && loc == Bytes.loc bytes && b == some (bytes.map (·.2)))
      (m.afterFetch i (held.take k) (held.drop (k + 1)))

def serveMemory (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : MemEvent → Option (Memory π)
  | .load bytes => guardThen (m.canLoad p i bytes.loc && (m.view i).holds bytes) m
  | .store kind bytes => some ((m.enqueue i (.write kind bytes)).noteWrites i kind bytes.loc)
  | .rmw who changes =>
    guardThen (m.canRmw p i (changes.map (·.addr)) who && m.contents.holds (oldBytes changes))
      ((m.land (i.isProcessor && who == .lock) (newBytes changes)).noteWrites i .plain
        (who.noticed changes))
  | .fence (.buffered k) => some (m.enqueue i (.fence k))
  | .fence .lfence => guardThen (!m.fenced i) m
  | .fence .drain => guardThen (m.drained i) m
  | .fence .discardPrefetch => some (m.setPrefetched i [])
  | .fence .discardRewritten => some (m.dropRewritten i)
  | .fetch loc b => serveFetch p m i loc b k
  | .prefetch a => some (m.addPrefetched i a)
  | .walkRead faults bytes =>
    guardThen
      ((m.view i).holds bytes || (p.allows (Memory.skipChoice faults) && m.contents.holds bytes)) m
  | .walkUpdate changes =>
    guardThen (m.canWalkUpdate p i (changes.map (·.addr)) && m.contents.holds (oldBytes changes))
      (m.land (noticed := false) (newBytes changes))

def propagate (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : Option (Memory π) := do
  let q := m.buffer.get i
  let e ← q[k]?
  guardThen ((q.take k).all (e.passes p))
    ((m.land i.isProcessor e.bytes).setBuffer i (q.take k ++ q.drop (k + 1)))

def repeatStore (p : Profile) (m : Memory π) (i : Agent π) (k : Nat) : Option (Memory π) := do
  let q := m.buffer.get i
  let e ← q[k]?
  guardThen ((q.take k).all (e.passes p) && p.allows .repeatedStores && e.isWrite .string)
    (m.land i.isProcessor e.bytes)

end
variable {n : Nat}

def platformAnswer (x : Oracle) : (q : PlatformReq) → q.Ans
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => ()
  | .tlbsync => x.flag
  | .readMsr _ | .random => x.register
  | .portIn port => Bits.ofNat port.width.size.bits x.number
  | .clock => x.number

def lookUpForGuest (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor)
    (x : Oracle) (q : Lookup) : Option (Translation × ProcessorEvent × Processor) := do
  let y ← GuestTlb.translate p cpu isRam c.regs.paging c.guestTlb x.entry q x.lookup
  pure (y.2.1, .ofTranslation y.1, { c with guestTlb := y.2.2 })

def answer (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor) (x : Oracle) :
    (q : Req) → Option (q.Ans × ProcessorEvent × Processor)
  | .any bound => guardThen (x.number ≤ᵇ bound) (x.number, .tau, c)
  | .choice d => guardThen ((p d).admits x.flag) (x.flag, .tau, c)
  | .translate la acc =>
    if c.regs.virt.inGuest then lookUpForGuest p cpu isRam c x (.linear la acc) else do
      let y ← Tlb.translate p cpu isRam c.regs.paging la acc c.tlb x.entry x.lookup
      pure (y.2.1, .ofTranslation y.1, { c with tlb := y.2.2 })
  | .fetch loc => some (x.code, .memory (.fetch loc x.code), c)
  | .load loc =>
    let v := Bits.ofNat (8 * loc.length) x.number
    some (v, .memory (.load (loc.place v)), c)
  | .store kind bytes => some ((), .memory (.store kind bytes), c)
  | .rmw who loc f =>
    let old := Bits.ofNat (8 * loc.length) x.number
    some (old, .memory (.rmw who (loc.change old (f old))), c)
  | .fence f => some ((), .memory (.fence f), c)
  | .persist f => some ((), .tau, { c with regs := f c.regs })
  | .translatePhysical a kind => lookUpForGuest p cpu isRam c x (.physical a kind)
  | .virt q => some (c.answerVirt isRam q, .tau, c)
  | .changeTlb v => some ((), .tau, c.changeTlb v)
  | .readApic => some (c.apic, .tau, c)
  | .writeApic f => some ((), .tau, { c with apic := f c.apic })
  | .platform q => some (platformAnswer x q, .platform q (platformAnswer x q), c)

def execute (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (c : Processor)
    (x : Oracle) : Status → Option (ProcessorEvent × Processor)
  | .ready => some (.tau, c.enter isa cpu .instruction)
  | .stopped (.waiting _) => some (.tau, { c with status := .ready })
  | .running entry (.ret r) => some (.commit entry r, { c with regs := r, status := .ready })
  | .running entry (.exit (.stop s)) => some (.commit entry c.regs, { c with status := .stopped s })
  | .running entry (.exit .resume) =>
    some (.commit entry c.regs, { c with status := .ready, readAhead := none })
  | .running _ (.exit (.raise e)) =>
    some (.raise e, Processor.enter { c with readAhead := none } isa cpu (.exception e))
  | .running entry (.ask q k) => do
    let y ← answer p cpu isRam c x q
    let ahead := c.readAhead.bind (·.after c.regs.paging y.2.1.isWalkUpdate q)
    pure (y.2.1, { y.2.2 with status := .running entry (k y.1), readAhead := ahead })
  | _ => none

def translating : Status → Option (Bits 64 × Access)
  | .running _ (.ask (.translate la acc) _) => some (la, acc)
  | _ => none

def lookingUp : Status → Option Lookup
  | .running _ (.ask q _) => q.lookup
  | _ => none

def answeredEarly (x : ReadAhead) : Status → Option (MemEvent × Status)
  | .running entry (.ask q k) => (x.answer q).map fun y => (y.2, .running entry (k y.1))
  | _ => none

def stepProcessor (isa : Isa) (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool)
    (c : Processor) :
    ProcessorAction → Option (ProcessorEvent × Processor)
  | .execute x => execute isa p cpu isRam c x c.status
  | .interrupt a => do
    let y ← accept p c.regs c.apic a
    guardThen (c.status.accepts y.1)
      (.interrupt y.1,
       Processor.enter { c with apic := y.2, readAhead := none } isa cpu
         (.accepted y.1 c.status.stop?))
  | .receive m => some (.receive m, { c with apic := c.apic.receive m })
  | .lose page =>
    guardThen (p.allows .startupLost && (c.apic.initPending && !c.regs.virt.inVmxGuest))
      (.receive (.sipi page), c)
  | .walk entry a => do
    let y ← Tlb.fill p cpu c.regs.paging c.tlb entry a
    guardThen (!c.regs.virt.inGuest) (.speculative y.1, { c with tlb := y.2 })
  | .setDirty entry j k => do
    let x ← (← lookingUp c.status).linear?
    let y ← Tlb.setDirty p cpu c.regs.paging x.1 x.2 c.tlb entry j k
    guardThen (!c.regs.virt.inGuest) (.speculative y.1, { c with tlb := y.2, readAhead := none })
  | .readAhead a => do
    let x ← translating c.status
    let y ← ReadAhead.step p cpu isRam c.regs.paging x.1 x.2 c.mmu c.readAhead a
    guardThen (p.allows .loadPassesWalk)
      (.speculative y.1, { c with mmu := y.2.1, readAhead := some y.2.2 })
  | .answerEarly => do
    let x ← c.readAhead
    let y ← answeredEarly x c.status
    pure (.early y.1, { c with status := y.2, readAhead := some x.pop })
  | .evict k =>
    guardThen (k <ᵇ c.tlb.length) (.evict, { c with tlb := c.tlb.take k ++ c.tlb.drop (k + 1) })
  | .guestWalk entry a => do
    let y ← GuestTlb.fill p cpu c.regs.paging c.guestTlb entry a
    guardThen c.regs.virt.inGuest (.speculative y.1, { c with guestTlb := y.2 })
  | .guestSetDirty entry a => do
    let y ← GuestTlb.setDirty p cpu c.regs.paging c.guestTlb entry (← lookingUp c.status) a
    guardThen c.regs.virt.inGuest
      (.speculative y.1,
       { c with guestTlb := y.2, readAhead := if a.isNested then c.readAhead else none })
  | .evictLinear k => guardThen (k <ᵇ c.guestTlb.linear.length)
    (.evict, { c with guestTlb.linear := c.guestTlb.linear.eraseIdx k })
  | .evictNested k => guardThen (k <ᵇ c.guestTlb.nested.length)
    (.evict, { c with guestTlb.nested := c.guestTlb.nested.eraseIdx k })
  | .prefetch a =>
    guardThen (p.allows .staleCode && c.mmu.mayHoldCode p isRam c.regs.paging a)
      (.speculative (.prefetch a), c)
  | .lease e => do some (.speculative e, ← c.useLease e)

def servePlatform (cfg : Config n) (s : Platform n) (i : Fin n) :
    (q : PlatformReq) → q.Ans → Option (Platform n)
  | .invlpgb f, _ => some (s.startShootdown i f)
  | .tlbsync, pending => guardThen (pending == s.shootdownPending i) s
  | .readMsr index, v => guardThen (v == s.getMsr cfg i index) s
  | .writeMsr index v, _ => some (s.setMsr cfg i index v)
  | .clock, time => guardThen (time == s.time.get i) s
  | .ipi m, _ => some (s.post (Platform.targets cfg m))
  | .eoi _, _ | .portIn _, _ | .portOut _ _, _ | .random, _ => some s

variable (isa : Isa) (cfg : Config n) (s : X86Machine n)

def serve (i : Fin n) (k : Nat) : ProcessorEvent → Option (X86Machine n)
  | .tau | .commit _ _ | .raise _ | .interrupt _ | .early _ | .evict => some s
  | .memory e | .speculative e => do
    pure { s with mem := ← serveMemory cfg.profile s.mem (.processor i) k e }
  | .platform q a => do return { s with platform := ← servePlatform cfg s.platform i q a }
  | .receive m =>
    let sent := s.platform.inFlight
    guardThen (sent[k]? == some (i, m) && Platform.mayArrive cfg (sent.take k) i m)
      { s with platform.inFlight := sent.take k ++ sent.drop (k + 1) }

def shootdownOrdered (x : PendingShootdown n) (i : Fin n) : Bool :=
  s.mem.drained (.processor i) || cfg.profile.allows (x.passing i)

def shootdownPrefetch (i : Fin n) : (keepCode : Bool) → Option (Memory (Fin n))
  | true => guardThen (cfg.profile.allows .invlpgbKeepsCode) s.mem
  | false => some (s.mem.setPrefetched (.processor i) [])

def next : Action n → Option (Label n × X86Machine n)
  | .processor i a k => do
    let y ← stepProcessor isa cfg.profile (cfg.cpu i) cfg.isRam (s.processors.get i) a
    let t ← serve cfg s i k y.1
    pure (.processor i y.1, { t with processors := s.processors.set i y.2 })
  | .propagate a k => do return (.memory a, { s with mem := ← propagate cfg.profile s.mem a k })
  | .repeatStore a k => do return (.memory a, { s with mem := ← repeatStore cfg.profile s.mem a k })
  | .device d e => do
    pure (.device d e, { s with mem := ← serveMemory cfg.profile s.mem (.device d) 0 e.event })
  | .deviceInterrupt m =>
    some (.deviceInterrupt m, { s with platform := s.platform.post (Platform.targets cfg m) })
  | .tick i => some (.tick i, { s with platform := s.platform.tick i })
  | .timer i which => some (.timer i which, s.timerStep i which)
  | .shootdown k keepCode => do
    let x ← s.platform.shootdowns[k]?
    let m ← shootdownPrefetch cfg s x.target keepCode
    let rest := s.platform.shootdowns.take k ++ s.platform.shootdowns.drop (k + 1)
    guardThen
      (!(s.processors.get x.target).status.asking && shootdownOrdered cfg s x x.issuer
        && shootdownOrdered cfg s x x.target)
      (.shootdown x, Machine.shootdown { s with mem := m } x rest)
  | .skipShootdown k => do
    let x ← s.platform.shootdowns[k]?
    let rest := s.platform.shootdowns.take k ++ s.platform.shootdowns.drop (k + 1)
    guardThen
      (cfg.profile.allows ((s.processors.get x.target).skippedUnder x.request)
        && (s.processors.get x.target).bystander x
        && shootdownOrdered cfg s x x.issuer)
      (.shootdown x, { s with platform.shootdowns := rest })
  | .splitShootdown k => do
    let x ← s.platform.shootdowns[k]?
    let rest := s.platform.shootdowns.take k ++ s.platform.shootdowns.drop (k + 1)
    guardThen
      (cfg.profile.allows .invlpgbSplits && !x.expired && shootdownOrdered cfg s x x.issuer)
      (.shootdown x, s.splitShootdown x rest)

/-- Fill in the parts of an oracle that memory and the platform determine. -/
def complete (i : Fin n) (x : Oracle) : Req → Oracle
  | .fetch loc => { x with code := s.mem.fetched (.processor i) loc }
  | .load loc =>
    { x with number := ((s.mem.view (.processor i)).read (8 * loc.length) loc).toNat }
  | .rmw _ loc _ => { x with number := (s.mem.contents.read (8 * loc.length) loc).toNat }
  | .platform (.readMsr index) => { x with register := s.platform.getMsr cfg i index }
  | .platform .tlbsync => { x with flag := s.platform.shootdownPending i }
  | .platform .clock => { x with number := s.platform.time.get i }
  | _ => x

end Interp
end X86
