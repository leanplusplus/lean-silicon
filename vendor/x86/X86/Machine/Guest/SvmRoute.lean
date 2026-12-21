-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Vmcb
public import X86.Machine.Guest.Arrival
public import X86.State.Mode

/-! Where events go in an SVM guest. APM 2 15.13, 15.17, 15.21 and 15.33.2. -/

@[expose] public section
namespace X86
namespace SvmGuest
open Vmcb
variable (g : SvmGuest) (r : Regs)

def interruptFlag : Bool :=
  if g.vmcb.flag vIntrMasking then (SystemFlags.ofBits (g.host.word Save.rflags)).ie
  else r.systemFlags.ie

def acceptsEvents : Bool := r.virt.gif && r.interruptShadow == .none && !r.trapDue

def takesVirtual : Bool := acceptsEvents r && (!g.vmcb.flag vGifEnable || g.vmcb.flag vGif)

def nmiPending : Bool := g.vmcb.flag vNmiEnable && g.vmcb.flag vNmi

def nmiDue : Bool := g.nmiPending && !g.vmcb.flag vNmiMask && g.takesVirtual r

def requested : Bool := if g.vmcb.flag avicEnable then g.offered.isSome else g.vmcb.flag vIrq

def interruptOffered : Bool :=
  if g.vmcb.flag avicEnable then g.offered.any (g.vmcb.vTpr <ᵇ ·.field 4 4)
  else g.vmcb.flag vIrq && (g.vmcb.flag vIgnTpr || g.vmcb.vTpr <ᵇ g.vmcb.vIntrPrio)

def interruptDue : Bool := g.interruptOffered && r.systemFlags.ie && g.takesVirtual r

def route : Arrival → Route
  | .init => .divert
  | .nmi =>
    (Route.divertIf (g.vmcb.intercepts SvmExit.nmi)).unless
      ((r.nmiBlocked || r.interruptShadow == .movSs) && !g.exitsEarly || r.trapDue)
  | .interrupt =>
    (Route.divertIf (g.vmcb.intercepts SvmExit.intr)).unless
      !(g.interruptFlag r && (acceptsEvents r || g.exitsEarly && !r.trapDue))
  | .sipi | .user | .preemption => .deliver
  | .doorbell => Route.divert.unless !g.vmcb.flag avicEnable
  | .virtualNmi => Route.divert.unless !g.nmiDue r
  | .owed => Route.divert.unless !g.interruptDue r

end SvmGuest
end X86
