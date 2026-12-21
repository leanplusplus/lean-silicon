-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem

/-! `Prog` and `Sem` obey the monad laws. -/

@[expose] public section
namespace X86
variable {α β γ : Type}

theorem Prog.bind_done (t : Prog α) : t.bind .ret = t := by
  induction t with
  | ask q k ih => exact congrArg (ask q) (funext ih)
  | _ => rfl

theorem Prog.bind_assoc (t : Prog α) (f : α → Prog β) (g : β → Prog γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | ask q k ih => exact congrArg (ask q) (funext ih)
  | _ => rfl

instance : LawfulMonad Prog :=
  .mk' _ Prog.bind_done (fun _ _ => rfl) Prog.bind_assoc

instance : LawfulMonad Sem :=
  .mk' _ (fun m => funext fun c => funext fun r => (m c r).bind_done) (fun _ _ => rfl)
    fun m _ _ => funext fun c => funext fun r => (m c r).bind_assoc ..

end X86
