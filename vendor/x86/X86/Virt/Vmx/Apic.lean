-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.UintrInstr
public import X86.Virt.Vmx.Exit

/-! Virtual interrupts. Each operation returns the guest's new state. SDM 3C 32.1, 32.2, 32.4.3.2
and 32.6. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VirtualApic

namespace VmxGuest
variable (g : VmxGuest)

/-- RVI and SVI: the highest virtual interrupts requested and in service. -/
def rvi : Bits 8 := (g.vmcs.get guestInterruptStatus).slice 0 8
def svi : Bits 8 := (g.vmcs.get guestInterruptStatus).slice 8 8

def withStatus (rvi svi : Bits 8) : VmxGuest :=
  { g with vmcs := g.vmcs.set guestInterruptStatus (Bits.zext 64 (svi ++ rvi)) }

/-- An exit is due after the instruction. -/
def owing (code info : Nat) : VmxGuest :=
  { g with trapExit := some (.qualified code (.ofNat 64 info)) }

/-- Besides TPR and PPR, the registers that software must leave alone while the guest runs.
SDM 3C 32.1.1. -/
def ownedRegisters : List Nat :=
  let sets := [isr, irr].flatMap fun first => (List.range 8).map (first + 16 * ·)
  (if g.delivers then eoi :: sets else []) ++
    if g.delivers || g.vmcs.has .ipiVirtualization then [icrLow, icrHigh] else []

def leaseApic : Sem Unit := do
  lease (g.apic + (← anyOf tpr g.ownedRegisters)) 4
  when g.delivers do
    if ← shows .virtualPprInPage then occupy (g.apic + ppr) 4 else lease (g.apic + ppr) 4

/-- The processor's own change to the page. -/
def changingApic (m : Sem VmxGuest) : Sem VmxGuest := do
  checkLeases
  release [g.apic]
  let next ← m
  g.leaseApic
  pure next

def highest (first : Nat) : Sem (Bits 8) := do return (← g.apic.vectors first).highest.getD 0#8

def virtualizePpr : Sem VmxGuest := do
  let task := Bits.zext 8 (← g.apic.read tpr)
  pure { g with priority := processorPriority task (priorityClass g.svi) }

def evaluate : VmxGuest :=
  let above := g.priority.field 4 4 <ᵇ g.rvi.field 4 4
  { g with recognized := above && !g.vmcs.has .interruptWindow }

def virtualizeTpr : Sem VmxGuest := do
  if g.delivers then do pure (← g.virtualizePpr).evaluate
  else if (← g.apic.read tpr).field 4 4 <ᵇ (g.vmcs.get tprThreshold).field 0 4 then
    pure (g.owing VmxExit.tprThreshold 0)
  else pure g

def endService : Sem VmxGuest := do
  g.apic.assignOwned isr g.svi false
  (g.withStatus g.rvi (← g.highest isr)).virtualizePpr

def virtualizeEoi : Sem VmxGuest := do
  let vector := g.svi.toNat
  let next ← g.endService
  if (g.vmcs.get (eoiExitBitmaps + 2 * (vector / 64))).bit (vector % 64) then
    pure (next.owing VmxExit.virtualizedEoi vector)
  else pure next.evaluate

def request (vector : Bits 8) : VmxGuest :=
  if Bits.ult g.rvi vector then g.withStatus vector g.svi else g

def virtualizeSelfIpi (vector : Bits 8) : Sem VmxGuest := do
  g.apic.assignOwned irr vector true
  pure (g.request vector).evaluate

/-- After its 256 requests, a descriptor is laid out like that for user interrupts. -/
def post (descriptor : PAddr) (vector : Nat) : Sem Unit := do
  void (updatePhysical (descriptor + 8 * (vector / 64))
    fun (x : Bits 64) => x.setBit (vector % 64) true)
  let idle := fun (x : Bits 64) => Upid.wantsNotification (Bits.zext 128 x)
  let old ← updatePhysical (descriptor + 32) fun x => x ||| Bits.ofBool 64 (idle x)
  when (idle old) (Upid.notify (Bits.zext 128 old))

/-- A valid entry that sets any of bits 1 to 5 is not modelled: SDM 3C 32.1.6.2 gives an exit, but
chips need not. The request `waits` for older stores or not. -/
def virtualizeIpi (waits : Bool) (vector : Bits 8) (target : Nat) : Sem VmxGuest := do
  let refused := g.owing VmxExit.apicWrite icrLow
  if !legalVector vector || (g.vmcs.get lastPidPointer).toNat <ᵇ target then pure refused else do
    let entry ← loadPhysical 64 ((g.vmcs.get pidPointerTable).toNat + 8 * target)
    misusedIf (entry.bit 0 && entry.field 1 5 != 0)
    if !(← cpu).aligned 6 (entry ^^^ 1#64) then pure refused else do
      when waits (fence .drain)
      post (entry.toNat - 1) vector.toNat
      pure g

/-- Only a fixed, edge-triggered command with a physical destination is sent on. -/
def sendToOther (waits : Bool) (low : Bits 32) (target : Nat) : Sem VmxGuest :=
  if g.vmcs.has .ipiVirtualization && low &&& ~~~0x40FF#32 == 0#32 then
    g.virtualizeIpi waits (low.slice 0 8) target
  else pure (g.owing VmxExit.apicWrite icrLow)

/-- Like a write to the real register, a command to others comes after older stores. The table may
be read before non-temporal ones. -/
def sendIcr : Sem VmxGuest := do
  let low ← g.apic.read icrLow
  if g.delivers && low &&& ~~~0x48FF#32 == 0x40000#32 && low.field 4 4 != 0 then
    g.virtualizeSelfIpi (low.slice 0 8)
  else do
    when (g.vmcs.has .ipiVirtualization) (g.apic.awaitWrite icrLow)
    g.sendToOther true low ((← g.apic.read icrHigh).field 24 8)

def keepBits (register : Nat) (bits : Bits 32) : Sem Unit := do
  g.apic.write register ((← g.apic.read register) &&& bits)

/-- The effect of a write through the APIC-access page. -/
def emulateWrite (offset : Nat) : Sem VmxGuest := do
  if offset == tpr then do
    g.keepBits tpr 0xFF#32
    g.virtualizeTpr
  else if offset == eoi && g.delivers then do
    g.apic.write eoi 0#32
    g.virtualizeEoi
  else if offset == icrLow then g.sendIcr
  else if offset / 4 == icrHigh / 4 then do
    g.keepBits icrHigh 0xFF000000#32
    pure g
  else pure (g.owing VmxExit.apicWrite offset)

/-- The request may be cleared first, though SDM 3C 32.2.2 has it last. -/
def takeRequested : Sem VmxGuest := do
  void (par (g.apic.assignOwned irr g.rvi false) (g.apic.assignOwned isr g.rvi true))
  pure { g.withStatus (← g.highest irr) g.rvi with
    recognized := false, priority := priorityClass g.rvi ++ 0#4 }

/-- Requests are taken in groups of 32. -/
def takePosted : Sem VmxGuest := do
  let descriptor := (g.vmcs.get postedDescriptor).toNat
  void (updatePhysical (descriptor + 32) fun (x : Bits 64) => x.setBit 0 false)
  writeEoi
  let words ← parAll ((List.range 8).map fun k => do
    let x ← updatePhysical (descriptor + 4 * k) fun _ => 0#32
    g.apic.write (irr + 16 * k) ((← g.apic.read (irr + 16 * k)) ||| x)
    pure (Bits.zext 256 x <<< (32 * k)))
  pure (g.request ((VectorSet.highest (words.foldl (· ||| ·) 0#256)).getD 0#8)).evaluate

end VmxGuest
end X86
