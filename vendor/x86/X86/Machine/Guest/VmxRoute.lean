-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.Arrival
public import X86.State.VmxControl
public import X86.State.Mode

/-! Which events wait, reach the guest or exit. SDM 3C 28.2, 28.4.1 and 29.7. -/

@[expose] public section
namespace X86
namespace VmxGuest
variable (g : VmxGuest) (r : Regs) (timer : PreemptionTimer)

def trapDue : Bool := (r.trapDue || g.stepTrap || g.breakTrap) && r.interruptShadow != .movSs

/-- With virtual NMIs, `nmiBlocked` is the virtual blocking. -/
def awaitsNmiWindow : Bool := g.vmcs.has .nmiWindow && !r.nmiBlocked

def nmiWindowOpen : Bool := g.awaitsNmiWindow r && r.interruptShadow == .none

def awaitsInterruptWindow : Bool := g.vmcs.has .interruptWindow || g.recognized

def takesInterruptWindow : Bool :=
  g.awaitsInterruptWindow && r.systemFlags.ie && r.interruptShadow == .none

/-- Expired, unless a deep wait may have stopped it. -/
def timerDue : Bool := timer == .expired && g.deepWait.isNone

/-! Something more urgent than the named event is due. SDM 3C 28.2. -/

def beforeInit : Bool :=
  g.injecting || g.oneElement || g.apicWrite.isSome || g.trapExit.isSome || g.lockExit

def beforeTimer : Bool := g.beforeInit || g.mtfExit || g.trapDue r

def beforeNmi : Bool := g.beforeTimer r || g.timerDue timer || g.nmiWindowOpen r

def beforeInterrupt : Bool := g.beforeNmi r timer || g.takesInterruptWindow r

/-! ## Routes -/

def unlessEarly (waits : Bool) : Bool :=
  if g.exitsEarly then g.beforeTimer r || g.timerDue timer else waits

def exitsWait : Bool := g.delaysExits && r.interruptShadow != .none

def exitDelayed (c : VmxControl) : Bool := g.vmcs.has c && g.exitsWait r

/-- SDM 3C 32.6. -/
def notifies (vector : Bits 8) : Bool :=
  g.vmcs.has .postedInterrupts && Bits.zext 64 vector == g.vmcs.get Vmcs.notificationVector

def route : Arrival → Route
  | .init => Route.divert.unless (g.beforeInit || g.exitsWait r)
  | .sipi => Route.divert.unless g.beforeInit
  | .nmi =>
    (Route.divertIf (g.vmcs.has .nmiExiting)).unless
      (g.unlessEarly r timer (g.beforeNmi r timer || g.exitDelayed r .nmiExiting ||
        (r.nmiBlocked && !g.vmcs.has .virtualNmis)))
  | .interrupt | .doorbell =>
    (Route.divertIf (g.vmcs.has .interruptExiting)).unless
      (g.unlessEarly r timer (g.beforeInterrupt r timer || g.exitDelayed r .interruptExiting))
  | .user => Route.deliver.unless (g.beforeInterrupt r timer)
  | .virtualNmi => Route.divert.unless !g.nmiWindowOpen r
  | .owed => Route.divert.unless !(g.beforeTimer r || g.takesInterruptWindow r)
  | .preemption => .divert

end VmxGuest
end X86
