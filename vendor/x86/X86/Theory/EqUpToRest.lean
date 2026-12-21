-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Outcome

/-! States that differ only in what is left of the instructions under way. -/

@[expose] public section
namespace X86

/-- Equal, or running with different remains of an instruction. -/
inductive Processor.EqUpToRest (c : Processor) : Processor → Prop
  | same : EqUpToRest c c
  | running {entry : EntryPoint} {rest other : Prog Regs} (busy : c.status = .running entry rest) :
      EqUpToRest c { c with status := .running entry other }

/-- Equal but for what remains of unfinished instructions, and with the same outcome. -/
structure Machine.EqUpToRest {n : Nat} (s t : X86Machine n) : Prop where
  processors : ∀ i, (s.processors.get i).EqUpToRest (t.processors.get i)
  mem : s.mem = t.mem
  platform : s.platform = t.platform
  outcome : s.outcome = t.outcome

end X86
