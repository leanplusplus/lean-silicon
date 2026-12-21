-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Platform

/-! The state of a machine with `n` processors. -/

@[expose] public section
namespace X86

/-- `Mem` is the state of the memory system. -/
structure Machine (n : Nat) (Mem : Type) where
  processors : Table (Fin n) Processor
  mem : Mem
  platform : Platform n

/-- The machine over x86 memory. -/
abbrev X86Machine (n : Nat) := Machine n (Memory (Fin n))

end X86
