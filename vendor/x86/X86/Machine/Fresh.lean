-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Machine

/-! A `Fresh` machine is between instructions with nothing buffered or cached. -/

@[expose] public section
namespace X86
variable {n : Nat}

structure Processor.Fresh (c : Processor) : Prop where
  notRunning : ∀ entry rest, c.status ≠ .running entry rest
  consistent : c.regs.consistent
  /-- The last XRSTOR and the line that MONITOR watches may be remembered. -/
  hidden : { c.regs.hidden with xrstorInfo := none, monitored := [] } = .initial
  tlb : c.tlb = []
  readAhead : c.readAhead = none
  guestTlb : c.guestTlb = .empty
  virt : c.regs.virt = .initial ∧ c.apic.preemptionTimer = .stopped
  timer : c.apic.timerPending = none

/-- No instruction, store, message or shootdown is under way, nothing is cached and virtual machines
are off. Interrupts may be pending, a spurious one may come, and timers may run. -/
structure Machine.Fresh (s : X86Machine n) : Prop where
  processors : ∀ i, (s.processors.get i).Fresh
  mem : s.mem = .initial s.mem.contents
  inFlight : s.platform.inFlight = []
  shootdowns : s.platform.shootdowns = []

end X86
