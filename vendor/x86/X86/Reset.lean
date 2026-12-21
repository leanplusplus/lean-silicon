-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Fresh
public import X86.Delivery.Startup

/-! A machine after reset, where one processor is already booting. -/

@[expose] public section
namespace X86
variable {n : Nat}

/-- `r` supplies the registers that INIT keeps. The APIC is in xAPIC mode, as Intel's is at
power-on and AMD's once firmware has turned it on. SDM 3A 13.12.5.1, APM 2 16.10. -/
def Processor.reset (cpu : CpuModel) (bootstrap : Bool) (r : Regs) : Processor :=
  let regs := { r.afterInit cpu with virt := .initial, hidden := .initial }
  let boot := Status.running (.accepted .init none) (Startup.begin.run cpu regs)
  { regs := regs, status := if bootstrap then boot else .stopped .waitForSipi, mmu := .empty
    apic := { Apic.idle with bsp := bootstrap, x2Mode := false }.afterInit, readAhead := none }

/-- INIT on every processor: `boot` starts at the reset address and the others wait for a startup
signal. `regs` gives what INIT keeps. The first fetch is stuck if CR0.CD is set, as at power-on,
or if the reset address is not RAM, as on real boards. SDM 3A 11.4 and 12.1, APM 2 14.1. -/
def Machine.reset (cfg : Config n) (boot : Fin n) (regs : Fin n → Regs) (contents : Contents)
    (platform : Platform n) : X86Machine n :=
  { processors := .ofFn fun i => Processor.reset (cfg.cpu i) (i == boot) (regs i)
    mem := .initial contents
    platform := { platform with inFlight := [], shootdowns := [] } }

end X86
