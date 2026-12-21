-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Accept
public import X86.Delivery.Startup

/-! A single-step trap may give way to INIT. -/

@[expose] public section
namespace X86
open Sem

/-- Drop a single-step trap and wait for the pending INIT, with registers already reset. -/
def yieldToInit : Exception → Sem Unit
  | .debug .singleStep => do
    let a ← ask .readApic
    let c ← cpu
    when (a.initPending && (← regs).takes a .init) do
      when (← showsBare .initBeforeStep) do
        persist (·.afterInit c)
        stop .waitForSipi
  | _ => pure ()

end X86
