-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestPaging
public import X86.Virt.Vmx.Format

/-! The preemption timer and the instruction time-out. SDM 3C 27.6.24 and 28.5.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- The time-stamp counter makes EBX / EAX ticks in a cycle of the crystal clock. -/
def CpuModel.crystalLeaf (c : CpuModel) : CpuidResult := c.cpuid 0x15 0

namespace VmxGuest
variable (g : VmxGuest)

/-- The ticks of the time-stamp counter for each count of the timer. SDM 3D A.6. -/
def timerPeriod : Sem Nat := do return 2 ^ (← cpu).vmx.timerRate

def setTimer (f : Nat → Nat) : Sem Unit :=
  writeApic fun a =>
    match a.preemptionTimer with
    | .due time => { a with preemptionTimer := .due (f time) }
    | _ => a

/-- Processors may count ticks of the crystal clock in 32 bits, which rounds the value down and
wraps large ones (Intel erratum EMR158). -/
def timerCount : Sem Nat := do
  let given := (g.vmcs.get preemptionTimer).toNat
  let ratio := (← cpu).crystalLeaf
  let crystal := ratio.eax.toNat * (← timerPeriod)
  let ticks := given * (2 ^ 16 * crystal / ratio.ebx.toNat) / 2 ^ 16 % 2 ^ 32
  let hidden := ratio.eax == 0#32 || ratio.ebx == 0#32
  let lost := if hidden then given / 2 ^ 15 else given - ticks * ratio.ebx.toNat / crystal
  if hidden || (← shows .timerLossFree) then do pure (given - (← anyUpTo lost))
  else pure (given - lost)

/-- The first count may be short. -/
def startTimer : Sem PreemptionTimer := do
  let given := g.vmcs.get preemptionTimer
  let lost ← showsIf .timerOfOneStalls (given == 1#64)
  if !g.vmcs.has .preemption || lost then pure .stopped
  else if given == 0#64 then pure .expired else do
    let period ← timerPeriod
    let time ← askPlatform .clock
    pure (.due (time + (← g.timerCount) * period - (← anyUpTo (period - 1))))

/-- A write to the counter may move the times at which the timer counts. -/
def keepingTimer (m : Sem Unit) : Sem Unit := do
  let old := (← regs).tscAdjust
  m
  whenShownIf .timerFollowsCounter ((← regs).tscAdjust != old) do
    let period ← timerPeriod
    let now ← askPlatform .clock
    let phase := ((← regs).timeStamp now).toNat % period
    setTimer fun time => now + (time - now + period - 1) / period * period - phase

/-- The preemption timer may stand still in states deeper than C2. SDM 3C 28.5.1. -/
def startDeepWait : PreemptionTimer → Sem Unit
  | .due time => do
    persistGuest { g with deepWait := some ⟨← askPlatform .clock, time⟩ }
    let lost := (← anyBits 64).toNat * (← timerPeriod)
    setTimer (· + lost)
  | _ => pure ()

/-- The timer lost no more counts than the wait can hold. -/
def endDeepWait (w : DeepWait) : Sem Unit := do
  let period ← timerPeriod
  let lost := ((← askPlatform .clock) - w.since) / period + 1
  setTimer (min (w.due + lost * period))

def awoken : Sem VmxGuest := do
  Sem.forM endDeepWait g.deepWait.toList
  pure { g with deepWait := none }

def timeLeft : Sem VmcsFields := do
  let period ← timerPeriod
  Sem.forM endDeepWait g.deepWait.toList
  match (← ask .readApic).preemptionTimer with
  | .due time => do
    pure [(preemptionTimer, Bits.ofNat 64 ((time - (← askPlatform .clock) + period - 1) / period))]
  | .stopped => do pure [(preemptionTimer, ← anyWithin 1#64)]
  | .expired => pure [(preemptionTimer, 0#64)]

def expired : Sem Bool := do
  if g.vmcs.has .preemption then do pure ((← ask .readApic).preemptionTimer == .expired)
  else pure false

/-- The time allowed is in cycles of the crystal clock (SDM 3C 27.6.24), and is zero if CPUID does
not give their length. It starts again after a wait. The chain of exceptions is counted afresh,
unless a trap is due. -/
def startTimeout (stopped : Option Stop) : Sem Unit := do
  when (g.vmcs.has .instructionTimeout && !(g.timeout.isSome && g.trapDue (← regs))) do
    let ratio := (← cpu).crystalLeaf
    let allowed := (g.vmcs.get timeoutControl).toNat * ratio.ebx.toNat / max 1 ratio.eax.toNat
    let now ← askPlatform .clock
    let t := (g.timeout.filter fun _ => stopped.isNone).getD ⟨now + allowed, 0, 0, 0⟩
    let latest := max now t.earliest + (← anyBits 64).toNat
    persistGuest { g with timeout := some { t with latest := latest, chained := 0 } }

/-- The time runs on if the instruction has to run again. -/
def endTimeout (again : Bool) : Sem Unit :=
  setGuest { g with timeout := (g.timeout.filter fun _ => again).map Timeout.retried }

def timesOut : Option Timeout → Sem Bool
  | some t => do
    let now ← askPlatform .clock
    if 1 <ᵇ t.chained && t.latest ≤ᵇ now then pure true
    else if 1 <ᵇ t.retries && t.earliest ≤ᵇ now then anyBool
    else showsIf .instructionTimesOut (t.earliest ≤ᵇ now)
  | none => pure false

/-- An instruction that times out unwinds as if the host had refused an access. -/
def translate (la : Bits 64) (acc : Access) : Sem Translation := do
  if ← timesOut g.timeout then
    pure (GuestTlb.allowedBut ⟨0, acc, .direct, writeBackType⟩ .timedOut)
  else ask (.translate la acc)

end VmxGuest
end X86
