-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Outcome

/-! What is sure to end a wait: a real interrupt that is promised and that only IF holds back, or
a write to the monitored line. -/

@[expose] public section
namespace X86
variable {n : Nat}

/-- Fairness may demand the vector. The spurious vector, and what a disabled controller holds, may
never come, but for an ExtINT. -/
def Apic.promises (a : Apic) (vector : Bits 8) : Bool :=
  (a.enabled && vector != a.spuriousVector) || a.extIntPending == some vector

/-- An interrupt is requested that setting IF would let in. -/
def Processor.maskedPending (c : Processor) : Bool :=
  c.apic.extIntPending.isSome || c.apic.deliverable.any fun v =>
    !c.regs.masks v && c.apic.promises v

/-- The processor still waits, though the interrupt it asked to be woken by is there. -/
def Processor.wakeDue (c : Processor) : Bool :=
  match c.status with
  | .stopped (.waiting masked) =>
    masked && c.regs.virt.gif && Regs.interruptFlag { c.regs with systemFlags.ie := true } &&
      c.maskedPending
  | _ => false

def Status.isWaiting : Status → Bool
  | .stopped (.waiting _) => true
  | _ => false

def Memory.nonTemporalCount (m : Memory (Fin n)) (a : Agent (Fin n)) : Nat :=
  ((m.buffer.get a).filter (·.isWrite .nonTemporal)).length

/-- Processor `i` loads from `line`, and not from its buffer. -/
def Label.loads (m : Memory (Fin n)) (i : Fin n) (line : Loc) : Label n → Bool
  | .processor j (.memory (.load bytes)) | .processor j (.speculative (.load bytes)) =>
    j == i && overlap bytes.loc line && m.avoids (.processor i) bytes.loc
  | _ => false

/-- A locked update or a buffered store, not a non-temporal one, of a processor other than `i`
reaches memory. -/
def Label.remoteWrite (before after : Memory (Fin n)) (i : Fin n) : Label n → Bool
  | .memory (.processor j) =>
    j != i && after.nonTemporalCount (.processor j) == before.nonTemporalCount (.processor j)
  | .processor j (.memory (.rmw .lock _)) => j != i
  | _ => false

/-- Since its last MONITOR before `now`, processor `i` loaded from the line, and then another
processor changed it. Other writes may be missed, against SDM 3A 11.10.4 and APM 3 MWAIT. -/
def MonitorTriggered (state : Nat → X86Machine n) (label : Nat → Label n) (i : Fin n) (now : Nat) :
    Prop :=
  ∃ line t u a, (∀ v, t ≤ v → v ≤ now → ((state v).processors.get i).regs.monitored = line) ∧
    (label t).loads (state t).mem i line ∧ t ≤ u ∧ u < now ∧
    (label u).remoteWrite (state u).mem (state (u + 1)).mem i ∧ a ∈ line ∧
    (state (u + 1)).mem.contents.get a ≠ (state u).mem.contents.get a

end X86
