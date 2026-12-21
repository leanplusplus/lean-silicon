-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Svm.Event
public import X86.Virt.Vmx.Boundary
public import X86.Virt.Vmx.Signal

/-! Guest mode is a handler around the programs that a guest runs. It follows the saved registers
and the event being delivered, and replaces the rest of a program by an exit where the host takes a
fault or a notice. Fault handlers inside the program see a refusal by the host's page tables as a
page fault, and see no other exit. -/

@[expose] public section
namespace X86
open Sem
namespace Virt

/-- Run the case for the kind of guest. -/
def byGuest (vmx : VmxGuest → Sem Unit) (svm : SvmGuest → Sem Unit) (host : Sem Unit) :
    Sem Unit := do
  match (← regs).virt.mode with
  | .vmxGuest g => vmx g
  | .svmGuest g => svm g
  | _ => host

def whenVmx (m : VmxGuest → Sem Unit) : Sem Unit := byGuest m (fun _ => pure ()) (pure ())

def onException (during : ExitContext) (e : Exception) : Sem Unit :=
  byGuest (·.onException during e) (·.onException during e) (pure ())

/-- A program raises a double fault only in place of an alignment fault that shuts the processor
down. -/
def asRaised : Exception → Exception
  | .doubleFault => .alignmentCheck true
  | e => e

/-- The host may take the fault, or what it turns into. SDM 3C 28.2, APM 2 15.7.3. -/
def onRaise (during : ExitContext) (raised : Exception) : Sem Unit := do
  let e ← orSpurious raised
  noteNestedFault e
  dropFaulted e
  onException during (asRaised e)
  modifyRegs e.report
  match e.escalate ((← regs).delivering.getD .benign) with
  | some .doubleFault => onException during .doubleFault
  | some _ => pure ()
  | none => byGuest (·.onShutdown during) (·.onShutdown during) (pure ())
  raise e

def onRequest (during : ExitContext) (q : Req) : Sem Unit :=
  byGuest (fun g => onFault (g.onRequest during q) (onRaise during)) (·.onRequest during q)
    (pure ())

def answer : (q : Req) → Sem q.Ans
  | .translate la acc => do
    match (← regs).virt.mode with
    | .vmxGuest g => g.translate la acc
    | _ => ask (.translate la acc)
  | q => ask q

/-- What a request adds to the record. -/
def ExitContext.after (during : ExitContext) : Req → ExitContext
  | .virt (.notify (.delivering e returnTo)) =>
    { during with event := some (e, returnTo), activity := .active }
  | .virt (.notify .delivered) => { during with event := none }
  | .virt (.notify .userInterrupt) => { during with userInterrupt := true }
  | .virt (.notify (.refused next b)) => { during with next := some next, readsFirst := b }
  | .virt (.notify (.writesApic offset)) => { during with apicWrite := some offset }
  | .virt (.notify .lockedBus) => { during with lockedBus := true }
  | .rmw _ loc _ =>
    { during with lockedBus := during.lockedBus || crossesLine (loc.headD 0) loc.length }
  | _ => during

def savedAfter (saved : Regs) : Req → Regs
  | .persist f => f saved
  | _ => saved

/-- Runs on the saved registers. -/
def supervise (during : ExitContext) : Prog Regs → Sem Unit
  | .ret r => do
    modifyRegs fun _ => r
    whenVmx (·.onDone during)
  | .exit (.raise e) => onRaise during e
  | .exit (.stop s) => do
    byGuest (·.onStop during s) (·.onStop during s) (pure ())
    stop s
  | .exit x => lift (.exit x)
  | .ask q k => do
    onRequest during q
    let a ← answer q
    modifyRegs (savedAfter · q)
    supervise (during.after q) (k a)

def forgetInjected : Sem Unit := do
  when (← regs).virt.injected.isSome (persistVirt fun v => { v with injected := none })

def supervised (stopped : Option Stop) (m : Sem Unit) : Sem Unit := do
  forgetInjected
  supervise (.start (.ofStop stopped)) (m.run (← cpu) (← regs))

/-- For work that starts between instructions, which may start the instruction time-out. -/
def started (stopped : Option Stop) (m : Sem Unit) : Sem Unit := do
  whenVmx (·.startTimeout stopped)
  supervised stopped m

def boundary (stopped : Option Stop) (otherwise : Sem Unit) : Sem Unit :=
  byGuest (·.boundary stopped otherwise) (·.boundary stopped otherwise) otherwise

def delivering (m : Sem Unit) : Sem Unit := byGuest (·.throughApic .other m) (fun _ => m) m

def arrive (stopped : Option Stop) : Arrival → Sem Unit
  | .virtualNmi | .owed | .preemption => boundary stopped (stuck .system)
  | x =>
    byGuest (fun g => do vmExit (.vmx (← g.exitOnArrival (.ofStop stopped) x)))
      (·.arrive stopped x) (stuck .system)

end Virt
end X86
