-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Prog
public import X86.Machine.Accept
public import X86.Machine.ReadAhead

/-! The state of one logical processor, and the events it exchanges with memory and the platform.
Its rules are in `Step`. -/

@[expose] public section
namespace X86

/-! ## State -/

/-- What a processor begins. -/
inductive EntryPoint
  | instruction
  /-- The response to an exception just raised. A pending INIT may replace a single-step trap. -/
  | exception (e : Exception)
  /-- The response to an interrupt, which may have ended a stop. -/
  | accepted (e : Accepted) (stopped : Option Stop)

/-- An instruction set: what a processor with these registers does at each entry point. -/
abbrev Isa := CpuModel → Regs → EntryPoint → Prog Regs

inductive Status
  | ready
  | stopped (s : Stop)
  | running (entry : EntryPoint) (rest : Prog Regs)

/-- The processor has requests left to make. -/
def Status.asking : Status → Bool
  | .running _ (.ask _ _) => true
  | _ => false

def Status.stop? : Status → Option Stop
  | .stopped s => some s
  | .ready | .running _ _ => none

structure Processor extends mmu : Mmu where
  /-- The registers as last saved. A fault restores them, and paging and `Accept` read them. -/
  regs : Regs
  status : Status
  apic : Apic
  /-- What was read ahead of a page walk. -/
  readAhead : Option ReadAhead

def Processor.enter (c : Processor) (isa : Isa) (cpu : CpuModel) (entry : EntryPoint) : Processor :=
  { c with status := .running entry (isa cpu c.regs entry) }

/-! ## Events -/

inductive ProcessorEvent
  | tau
  | memory (e : MemEvent)
  /-- A request to the platform, with its answer. -/
  | platform (q : PlatformReq) (a : q.Ans)
  | receive (m : ApicSignal)
  /-- What began at `entry` ends, and `r` is saved. The processor may then stop, as after HLT, a
  triple fault or INIT. Each round of a repeated instruction and each refetch also commits. -/
  | commit (entry : EntryPoint) (r : Regs)
  /-- What began ends in an exception. -/
  | raise (e : Exception)
  | interrupt (e : Accepted)
  /-- An access the hardware makes unasked. -/
  | speculative (e : MemEvent)
  /-- Bytes read earlier take the place of this access. -/
  | early (e : MemEvent)
  /-- A cached walk is dropped. -/
  | evict

def ProcessorEvent.ofTranslation : Option MemEvent → ProcessorEvent
  | some e => .memory e
  | none => .tau

def ProcessorEvent.access : ProcessorEvent → Option MemEvent
  | .memory e | .speculative e => some e
  | .tau | .platform _ _ | .receive _ | .commit _ _ | .raise _ | .interrupt _ | .early _
  | .evict => none

def ProcessorEvent.isLocal : ProcessorEvent → Bool
  | .tau | .commit _ _ | .raise _ | .interrupt _ | .early _ | .evict => true
  | .memory _ | .platform _ _ | .receive _ | .speculative _ => false

def ProcessorEvent.isWalkUpdate : ProcessorEvent → Bool
  | .memory (.walkUpdate _) => true
  | .tau | .memory _ | .platform _ _ | .receive _ | .commit _ _ | .raise _ | .interrupt _
  | .speculative _ | .early _ | .evict => false

/-! ## When an interrupt is let in -/

/-- The events for guest mode that end a stop. SDM 3C 29.7.2. -/
def Stop.endedBy : Stop → Arrival → Bool
  | .halted, x | .waiting _, x => x != .sipi
  | .shutdown, x => [.init, .nmi, .virtualNmi, .preemption].contains x
  | .waitForSipi, x => x == .sipi

def Stop.accepts : Stop → Accepted → Bool
  | s, .diverted x => s.endedBy x
  | _, .init | .halted, .deliver _ | .waiting _, .deliver _ => true
  | .waitForSipi, .sipi _ | .shutdown, .ignoredInit => true
  | .shutdown, .deliver e => e.isNmi
  | .waitForSipi, .deliver _ | _, .user | _, .ignoredInit | _, .sipi _ => false

/-- Whether the event is let in. Between instructions only the listed events are handed to guest
mode, whose virtual events and timer wait for the start of the next instruction. -/
def Status.accepts : Status → Accepted → Bool
  | .ready, .diverted x => [.init, .nmi, .interrupt, .doorbell].contains x
  | .ready, .init | .ready, .deliver _ | .ready, .user => true
  | .ready, .ignoredInit | .ready, .sipi _ | .running _ _, _ => false
  | .stopped s, e => s.accepts e

/-! ## Translations and virtual machines -/

def Req.lookup : Req → Option Lookup
  | .translate la acc => some (.linear la acc)
  | .translatePhysical a kind => some (.physical a kind)
  | _ => none

namespace Processor

def changeTlb (c : Processor) (v : TlbOp) : Processor :=
  { c with mmu := c.mmu.change c.regs.paging v }

def answerVirt (c : Processor) (isRam : PAddr → Bool) : (q : VirtReq) → q.Ans
  | .notify _ => ()
  | .isRam a => isRam a
  | .unflushed => c.guestTlb.clashes c.regs.paging
  | .caches asid => c.guestTlb.linear.any (·.1.asid == asid)
  | .logged => c.guestTlb.log

/-- The leases that the processor may use now: only between instructions, and only in a guest or
in the kernel of an Intel host. -/
def leases (c : Processor) : List Lease :=
  match c.status with
  | .running _ _ => []
  | _ =>
    if c.regs.virt.inGuest || (c.regs.cpl == ring0 && !c.regs.virt.isBare) then c.regs.virt.leases
    else []

/-- Two accesses may come unasked. An implicit write to a leased byte updates the lease. A load that
finds leased bytes changed leaves the processor stuck. SDM 3C 27.11, APM 2 15.5.1. -/
def useLease (c : Processor) : MemEvent → Option Processor
  | .rmw .implicit [y] =>
    let virt := { c.regs.virt with leases := c.leases.map (·.afterWrite y) }
    if c.leases.any (·.admits y.addr) then some { c with regs.virt := virt }
    else none
  | .load bytes =>
    if c.leases.any (·.brokenBy bytes) then
      some { c with status := .running .instruction (.exit (.stuck .controlBlock)) }
    else none
  | _ => none

end Processor
end X86
