-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Instr
public import X86.Virt.Supervise

/-! An intercepted instruction raises some of its faults and then exits. The vendors differ on
which. SDM 3C 28.1.1, APM 2 15.9. -/

@[expose] public section
namespace X86
open Insn Sem

/-- Requests that only look at the processor's settings. -/
def Req.isCheck : Req → Bool
  | .any _ | .choice _ | .platform (.readMsr _) | .readApic => true
  | _ => false

/-- The faults that a program raises before its first request outside `passes`. A stuck program has
reached its effect. -/
def Prog.faultsWhile {α : Type} (passes : Req → Bool) : Prog α → Prog Unit
  | .exit (.raise e) => .exit (.raise e)
  | .ret _ | .exit _ => .ret ()
  | .ask q k =>
    match passes q with
    | true => .ask q fun a => faultsWhile passes (k a)
    | false => .ret ()

/-- The same program, with each reading of the clock changed by `f`. -/
def Prog.mapClock {α : Type} (f : Nat → Nat) : Prog α → Prog α
  | .ask (.platform .clock) k => .ask (.platform .clock) fun time => mapClock f (k (f time))
  | .ask q k => .ask q fun a => mapClock f (k a)
  | t => t

namespace Virt

/-- Run `m` with the time-stamp counter seen through `f`. -/
def withTsc (f : Bits 64 → Bits 64) (m : Sem Unit) : Sem Unit := fun c r =>
  (m c r).mapClock fun time => (f (r.timeStamp time) - r.tscAdjust).toNat

def faultsOf (passes : Req → Bool) (m : Sem Unit) : Sem Unit := do
  lift ((← detach (scratch m)).faultsWhile passes)

/-- The faults of an instruction that has no memory operand. -/
def checksOf (i : Instr) : Sem Unit := faultsOf Req.isCheck i.dispatch

structure PortUse where
  port : Port
  (input string repeated immediate : Bool)

def Times.repeats : Times → Bool
  | .once => false
  | .counted => true

def portUse : PortInstr → Sem PortUse
  | .inPort size n => do pure ⟨⟨← Port.numbered n, size⟩, true, false, false, n.isSome⟩
  | .outPort size n => do pure ⟨⟨← Port.numbered n, size⟩, false, false, false, n.isSome⟩
  | .ins size _ times => do
    pure ⟨⟨← Port.numbered none, size⟩, true, true, Times.repeats times, false⟩
  | .outs size _ _ times => do
    pure ⟨⟨← Port.numbered none, size⟩, false, true, Times.repeats times, false⟩

def PortUse.numbers (u : PortUse) : List Nat := List.range' u.port.number.toNat u.port.bytes

/-- The position of an MSR among ranges of 2000H numbers. -/
def msrPlace (ranges : List Nat) (index : Bits 32) : Option Nat :=
  (ranges.zipIdx.find? (·.1 / 0x2000 == index.toNat / 0x2000)).map
    (0x2000 * ·.2 + index.toNat % 0x2000)

end Virt
end X86
