-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Table

/-! Facts about tables. -/

@[expose] public section
namespace X86.Table
variable {κ α : Type} [DecidableEq κ] [Hashable κ] (t : Table κ α) (k j : κ) (a b : α)

theorem get_set' : (t.set k a).get j = if j = k then a else t.get j := by simp [get_set]

theorem get_set_self : (t.set k a).get k = a := by simp [get_set]

theorem set_set : (t.set k a).set k b = t.set k b :=
  ext _ _ fun j => by simp only [get_set]; split <;> rfl

theorem set_get : t.set k (t.get k) = t :=
  ext _ _ fun j => by rw [get_set']; split <;> simp [*]

end X86.Table
