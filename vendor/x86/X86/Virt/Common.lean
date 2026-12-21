-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Delivery
public import X86.Msr.Msr
public import X86.Machine.Guest.Route

/-! What both vendors share: the state of a guest, the description of events, and exits. In comments
under `Virt/`, "usually" says what happens when the nearby `Choice` is not shown. -/

@[expose] public section
namespace X86
open Sem

/-- The states in which an entry leaves a guest, and which an exit reports. SDM 3C 27.4.2. -/
inductive ActivityState | active | halted | shutdown | waitForSipi
  deriving DecidableEq

/-- A processor in MWAIT counts as active. SDM 3C 30.1. -/
def ActivityState.ofStop : Option Stop → ActivityState
  | some .halted => .halted
  | some .shutdown => .shutdown
  | some .waitForSipi => .waitForSipi
  | some (.waiting _) | none => .active

/-- How a program ends that leaves the processor in this state. -/
def ActivityState.ending : ActivityState → Exit
  | .active => .resume
  | .halted => .stop .halted
  | .shutdown => .stop .shutdown
  | .waitForSipi => .stop .waitForSipi

/-- An event as control blocks describe it, with any error code in the upper half. -/
abbrev EventWord := Bits 64

namespace EventWord
variable (w : EventWord)

def vector : Bits 8 := w.slice 0 8
def hasErrorCode : Bool := w.bit 11
def nestedException : Bool := w.bit 13
def valid : Bool := w.bit 31
def errorCode : Option (Bits 32) := if w.hasErrorCode then some (w.slice 32 32) else none

def kind : EventKind := EventKind.all.getD (w.field 8 3) .other

def isOneOf (kinds : List EventKind) : Bool := w.valid && kinds.contains w.kind

/-- The vector is that of INT3 or INTO. -/
def namesTrap : Bool := [VectorOf.breakpoint, VectorOf.overflow].contains w.vector

def marked (unblockedNmi inner : Bool) : EventWord := (w.setBit 12 unblockedNmi).setBit 13 inner

end EventWord

namespace Virt
variable {α : Type}

def resume (a : ActivityState) : Sem α := do
  commit
  lift (.exit a.ending)

def setVirt (f : Virt → Virt) : Sem Unit := modifyRegs fun r => { r with virt := f r.virt }

def setMode (x : VirtMode) : Sem Unit := setVirt fun v => { v with mode := x }

/-- Nothing is cached any more from guests that ran before the run began. -/
def forgetPast : Sem Unit := setVirt fun v => { v with pastUnknown := false }

/-- The change outlasts a fault. -/
def persistVirt (f : Virt → Virt) : Sem Unit := persist fun r => { r with virt := f r.virt }

def persistMode (x : VirtMode) : Sem Unit := persistVirt fun v => { v with mode := x }

def orAny : Option (Bits 64) → Sem (Bits 64)
  | some x => pure x
  | none => anyBits 64

def eventWord (kind : EventKind) (e : Interrupt) : Sem EventWord := do
  let code ← if (← regs).inRealMode then pure none else Delivery.errorCode e
  let low := Bits.ofFlags 32 [(11, code.isSome), (31, true)] |||
    Bits.zext 32 (Bits.ofNat 3 kind.number ++ e.vector)
  let word : Bits 64 := Bits.zext 32 (← orAny code) ++ low
  pure word

/-- End what the guest is doing. The saved registers are what the host sees. `supervise` replaces
the rest of the program by the exit, so a guest never reaches `stuck`. -/
def vmExit (x : VmExit) : Sem α := do
  ask (.virt (.notify (.exit x)))
  stuck .system

/-- What the guest was doing when it exits. -/
structure ExitContext where
  /-- The event being delivered, and where it would return. -/
  event : Option (Interrupt × Bits 64)
  (began activity : ActivityState)
  (lockedBus userInterrupt : Bool)
  /-- Whether the instruction reads the operand that it was refused to write. -/
  readsFirst : Option Bool
  /-- The end of the instruction that faults. -/
  next : Option (Bits 64)
  apicWrite : Option Nat

def ExitContext.start (a : ActivityState) : ExitContext :=
  { event := none, began := a, activity := a, lockedBus := false, userInterrupt := false
    readsFirst := none, next := none, apicWrite := none }

end Virt
end X86
