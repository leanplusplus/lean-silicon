-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Profile
public import X86.State.Apic
public import X86.State.Interrupt
public import X86.Machine.Guest.Route
public import X86.Machine.ApicRules

/-! Which interrupts a processor may take between two instructions. CR8 holds back vectors whose
priority class is at most its value, and a debug trap goes first. `route` holds back or diverts them
for virtual machines.
SDM 3A 7.8, 9.4, 13.8.3 and 13.9, APM 2 8.5.2 and 16.6. -/

@[expose] public section
namespace X86

def Regs.takes (r : Regs) (a : Apic) (x : Arrival) : Bool := r.route a.preemptionTimer x == .deliver

def Regs.takesInterrupts (r : Regs) (a : Apic) : Bool :=
  r.interruptFlag && r.interruptShadow == .none && !r.trapDue && r.takes a .interrupt

/-- NMIs wait after a load of SS, and after STI except with FRED or in a guest. -/
def Regs.delaysNmi (r : Regs) : Bool :=
  r.interruptShadow == .movSs || (r.interruptShadow == .sti && !r.cr4.fred && !r.virt.inGuest)

def Regs.takesNmi (r : Regs) (a : Apic) : Bool :=
  !r.nmiBlocked && !r.delaysNmi && !r.trapDue && r.takes a .nmi

def Regs.takesUser (r : Regs) (a : Apic) : Bool :=
  r.cr4.uintr && r.uintr.uif && r.inUserMode && r.in64BitMode &&
    r.interruptShadow != .movSs && !r.trapDue && r.takes a .user

def Regs.masks (r : Regs) (vector : Bits 8) : Bool := Bits.ule (priorityClass vector) r.cr8

/-- The event is pending. Those that the controller does not hold always count. -/
def Regs.arrived (r : Regs) (a : Apic) : Arrival → Bool
  | .init => a.initPending
  | .sipi => a.sipiVector.isSome
  | .nmi => a.nmiPending
  | .interrupt =>
    a.extIntPending.isSome || (a.raced && a.deliverable.all r.masks) ||
      a.deliverable.any fun v => !r.masks v && !r.postedBy v
  | .preemption => a.preemptionTimer == .expired
  | .doorbell =>
    if r.virt.inVmxGuest then a.deliverable.any fun v => !r.masks v && r.postedBy v else a.doorbell
  | .user | .virtualNmi | .owed => true

/-- The event is there, and guest mode decides what it does. -/
def Regs.diverts (r : Regs) (a : Apic) (x : Arrival) : Bool :=
  r.route a.preemptionTimer x == .divert && r.arrived a x

inductive Accepted
  | deliver (e : Interrupt)
  /-- Call the handler for user interrupts. -/
  | user
  /-- Reset the processor. -/
  | init
  /-- Drop an INIT and stay in a shutdown entered inside an NMI handler. SDM 3A 7.15. -/
  | ignoredInit
  /-- Start a waiting processor at a page of low memory. -/
  | sipi (page : Bits 8)
  /-- Let guest mode handle the event. -/
  | diverted (x : Arrival)

/-- What a processor may take, with its controller afterwards. -/
inductive Accept (p : Profile) (r : Regs) (a : Apic) : Accepted → Apic → Prop
  | external (vector : Bits 8)
      (ready : r.takesInterrupts a) (highest : a.deliverable = some vector)
      (unmasked : r.masks vector = false) :
      Accept p r a (.deliver (.external vector)) (a.dispatch vector)
  /-- A vector of the same class that was offered earlier goes first. -/
  | earlier (top vector : Bits 8) (allowed : p.allows .earlierVectorFirst)
      (ready : r.takesInterrupts a) (highest : a.deliverable = some top)
      (unmasked : r.masks top = false) (sameClass : priorityClass vector == priorityClass top)
      (offered : (a.irr &&& a.offered).bit vector.toNat) :
      Accept p r a (.deliver (.external vector)) (a.dispatch vector)
  /-- A new priority masked an interrupt that was already signalled, or INIT dropped it. -/
  | spurious (ready : r.takesInterrupts a) (masked : a.deliverable.all r.masks)
      (raced : a.raced) :
      Accept p r a (.deliver (.external a.spuriousVector)) { a with priorityRaced := false }
  /-- From an external controller (ExtINT). CR8 does not apply. -/
  | extInt (vector : Bits 8)
      (ready : r.takesInterrupts a) (pending : a.extIntPending = some vector) :
      Accept p r a (.deliver (.external vector)) { a with extIntPending := none }
  | nmi (ready : r.takesNmi a) (pending : a.nmiPending) :
      Accept p r a (.deliver (.nmi a.nmiSources)) a.afterNmi
  | user (ready : r.takesUser a) (pending : r.uintr.pending) : Accept p r a .user a
  | init (ready : r.takes a .init) (pending : a.initPending) :
      Accept p r a .init a.afterInit
  | ignoredInit (ready : r.takes a .init) (bare : r.virt.isBare) (inside : r.nmiBlocked)
      (pending : a.initPending) : Accept p r a .ignoredInit { a with initPending := false }
  | sipi (page : Bits 8) (ready : r.takes a .sipi)
      (received : a.sipiVector = some page) (initialized : a.initPending = false) :
      Accept p r a (.sipi page) a
  | diverted (x : Arrival) (diverts : r.diverts a x) : Accept p r a (.diverted x) a

end X86
