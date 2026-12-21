-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Lts

/-! Facts about finite runs. -/

@[expose] public section
namespace X86.Lts
variable {L σ : Type} {S : Lts L σ} {s t u : σ}

theorem Reachable.trans (first : S.Reachable s t) (second : S.Reachable t u) : S.Reachable s u := by
  induction second with
  | start => exact first
  | step _ x ih => exact .step ih x

theorem Reachable.head {l} (x : S s l t) (rest : S.Reachable t u) : S.Reachable s u :=
  (start.step x).trans rest

theorem Steps.snoc {ls l} (h : S.Steps s ls t) (x : S t l u) : S.Steps s (ls ++ [l]) u := by
  induction h with
  | nil => exact .cons x .nil
  | cons y _ ih => exact .cons y (ih x)

theorem Steps.reaches {ls} (h : S.Steps s ls t) : S.Reachable s t := by
  induction h with
  | nil => exact .start
  | cons x _ ih => exact .head x ih

theorem Reachable.steps (h : S.Reachable s t) : ∃ ls, S.Steps s ls t := by
  induction h with
  | start => exact ⟨_, .nil⟩
  | step _ x ih => exact ih.elim fun _ y => ⟨_, y.snoc x⟩

end X86.Lts
