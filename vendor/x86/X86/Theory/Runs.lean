-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Step

/-! The events of a run, and the order in which they take effect. -/

@[expose] public section
namespace X86
variable {n : Nat} {α : Type}

def MemEvent.isData : MemEvent → Bool
  | .load _ | .store _ _ | .rmw _ _ | .fence _ => true
  | .fetch _ _ | .prefetch _ | .walkRead _ _ | .walkUpdate _ => false

/-- The load, store, update or fence of a step, whether memory or bytes read `early` answer it. -/
def Label.dataAccess : Label n → Option (Agent (Fin n) × MemEvent)
  | .processor i (.memory e) | .processor i (.early e) =>
    if e.isData then some (.processor i, e) else none
  | .device d e => some (.device d, e.event)
  | .processor _ _ | .memory _ | .deviceInterrupt _ | .tick _ | .timer _ _ | .shootdown _
  | .silent => none

/-- No bytes are held, and a read ahead cannot miss a flag in a shared byte. -/
def ReadAhead.unused (shared : PAddr → Bool) (x : ReadAhead) : Bool :=
  x.reads.isEmpty && !x.marked.any (shared ·.addr)

/-- The event may take effect before it shows. An early answer takes effect when its bytes were
read. So do the stores, and the fences other than `drain`, that its processor made in between. -/
def ProcessorEvent.moves : ProcessorEvent → Bool
  | .memory (.fence .drain) => false
  | .early _ | .memory (.store _ _) | .memory (.fence _) => true
  | .tau | .memory _ | .platform _ _ | .receive _ | .commit _ _ | .raise _ | .interrupt _
  | .speculative _ | .evict => false

/-- Later events of the same processor stay behind it. -/
def ProcessorEvent.blocks : ProcessorEvent → Bool
  | .memory (.walkRead _ _) => false
  | .memory _ | .early _ | .raise _ | .interrupt _ => true
  | .platform (.portIn _) _ | .platform (.portOut _ _) _ => true
  | .tau | .platform _ _ | .receive _ | .commit _ _ | .speculative _ | .evict => false

/-- An event that moves passes all but the blocking events of its own processor. So each agent's
loads, stores, updates and fences stay in order. -/
def Label.passes : (later earlier : Label n) → Bool
  | .processor i e, .processor j f => e.moves && (i != j || !f.blocks)
  | .processor _ e, _ => e.moves
  | _, _ => false

/-- The orders reached by moving an element ahead of one that it `passes`. -/
inductive Reordered (passes : (later earlier : α) → Bool) (xs : List α) : List α → Prop
  | same : Reordered passes xs xs
  | swap (before : List α) (x y : α) (after : List α)
      (start : Reordered passes xs (before ++ x :: y :: after)) (allowed : passes y x) :
      Reordered passes xs (before ++ y :: x :: after)

end X86
