-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Apic
public import X86.State.Regs

/-! Events that arrive between instructions, and where they can go. -/

@[expose] public section
namespace X86

inductive Arrival
  | init | sipi | nmi | interrupt | user
  /-- A virtual NMI, or the exit for its window. It wakes a processor as an NMI does. -/
  | virtualNmi
  /-- Anything else that guest mode owes before the next instruction, such as a virtual interrupt,
  an exit or a trap. It wakes a processor as an interrupt does. -/
  | owed
  /-- Intel's preemption timer has run out. -/
  | preemption
  /-- A virtual interrupt was posted: AMD's doorbell, or Intel's notification vector. -/
  | doorbell
  deriving DecidableEq

def Arrival.all : List Arrival :=
  [.init, .sipi, .nmi, .interrupt, .user, .virtualNmi, .owed, .preemption, .doorbell]

inductive Route
  /-- Treat it as a processor without virtual machines does. -/
  | deliver
  /-- Leave it pending. -/
  | block
  /-- Hand it to guest mode, which may exit. -/
  | divert
  deriving DecidableEq

def Route.divertIf (b : Bool) : Route := if b then .divert else .deliver

def Route.unless (x : Route) (b : Bool) : Route := if b then .block else x

end X86
