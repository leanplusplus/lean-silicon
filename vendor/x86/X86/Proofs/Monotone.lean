-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Theorems
public import X86.Proofs.GuestPaging

/-! `ProfileMonotone`, rule by rule. -/

@[expose] public section
namespace X86
variable {n : Nat} {p q : Profile}

theorem and_mono {a b c d : Bool} (l : a = true → b = true) (r : c = true → d = true)
    (h : (a && c) = true) : (b && d) = true :=
  Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp l r)

theorem or_mono {a b c d : Bool} (l : a = true → b = true) (r : c = true → d = true)
    (h : (a || c) = true) : (b || d) = true :=
  Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp l r)

theorem BufferEntry.passes_mono (le : p.Le q) {a b : BufferEntry} : a.passes p b =
    true → a.passes q b = true := by
  refine and_mono ?_ id
  unfold unordered
  split <;> first | exact le _ _ | exact id

theorem BufferEntry.all_passes_mono (le : p.Le q) {e : BufferEntry} {older : List BufferEntry}
    (h : older.all (e.passes p) = true) : older.all (e.passes q) = true :=
  List.all_eq_true.2 fun o m => passes_mono le (List.all_eq_true.1 h o m)

theorem Memory.canUpdate_mono {π : Type} [DecidableEq π] (le : p.Le q) {m : Memory π} {i loc who} :
    m.canRmw p i loc who = true → m.canRmw q i loc who = true :=
  match who with
  | .lock => id
  | .implicit => or_mono id (and_mono (le _ _) id)

theorem Memory.Serve.mono {π : Type} [DecidableEq π] (le : p.Le q) {m m' : Memory π} {i e}
    (h : m.Serve p i e m') :
    m.Serve q i e m' := by
  cases h
  case load r c => exact .load _ (and_mono id (or_mono (le _ _) id) r) c
  case rmw r c => exact .rmw _ _ (canUpdate_mono le r) c
  case walkUpdate r c =>
    exact .walkUpdate _ (or_mono id (and_mono (le _ _) (or_mono id (and_mono (le _ _) id))) r) c
  case fetchKeeping a => exact .fetchKeeping _ (le _ _ a)
  case fetchPatched a c => exact .fetchPatched _ (le _ _ a) c
  case fetchRewritten a c => exact .fetchRewritten _ (le _ _ a) c
  case fetchUnsettled a c => exact .fetchUnsettled _ (le _ _ a) c
  case walkReadPastBuffer a c => exact .walkReadPastBuffer _ (le _ _ a) c
  all_goals constructor <;> assumption

theorem Memory.Internal.mono {π : Type} [DecidableEq π] (le : p.Le q) {m m' : Memory π} {i}
    (h : m.Internal p i m') :
    m.Internal q i m' := by
  cases h with
  | propagate _ _ _ a b => exact .propagate _ _ _ a (BufferEntry.all_passes_mono le b)
  | repeatStore _ _ _ a b c d =>
    exact .repeatStore _ _ _ a (BufferEntry.all_passes_mono le b) (le _ _ c) d

theorem Processor.Answer.mono (le : p.Le q) {cpu ram r a e} {c c' : Processor}
    (h : Answer p cpu ram c r a e c') : Answer q cpu ram c r a e c' := by
  cases h with
  | choice d => exact .choice (le _ _ d)
  | translate a => exact .translate (a.mono le)
  | translatePhysical a => exact .translatePhysical (a.mono le)
  | _ => constructor <;> assumption

theorem Processor.Step.mono (le : p.Le q) {isa cpu ram e} {c c' : Processor}
    (h : Step isa p cpu ram c e c') : Step isa q cpu ram c e c' := by
  cases h with
  | start a => exact .start a
  | answer a b => exact .answer a (b.mono le)
  | commit a => exact .commit a
  | stop a => exact .stop a
  | resume a => exact .resume a
  | wake a => exact .wake a
  | raise a => exact .raise a
  | interrupt a b => exact .interrupt a (b.mono (le _ _))
  | receive => exact .receive
  | lose a b => exact .lose (le _ _ a) b
  | walk a => exact .walk (a.mono le)
  | setDirty a b h => exact .setDirty a (b.mono le) h
  | evict a => exact .evict a
  | readAhead a b c => exact .readAhead (le _ _ a) b (c.mono le)
  | answerEarly a b c => exact .answerEarly a b c
  | prefetch a b =>
    refine .prefetch (le _ _ a) ?_
    simp only [Mmu.mayHoldCode, Bool.or_eq_true, Bool.and_eq_true] at b ⊢
    exact b.imp_left (.imp_left (le _ _))
  | lease a => exact .lease a

theorem Machine.ShootdownOrdered.mono {cfg : Config n} (le : cfg.profile.Le q) {s x i}
    (h : ShootdownOrdered cfg (x86Memory cfg.profile) s x i) :
    ShootdownOrdered { cfg with profile := q } (x86Memory q) s x i := by
  cases h with
  | drained a => exact .drained (Memory.Serve.mono le a)
  | skipped a => exact .skipped (le _ _ a)

theorem Machine.ShootdownPrefetch.mono {cfg : Config n} (le : cfg.profile.Le q) {m i t}
    (h : ShootdownPrefetch cfg (x86Memory cfg.profile) m i t) :
    ShootdownPrefetch { cfg with profile := q } (x86Memory q) m i t := by
  cases h with
  | dropped a => exact .dropped (Memory.Serve.mono le a)
  | kept a => exact .kept (le _ _ a)

theorem profileMonotone : Theorems.ProfileMonotone := by
  intro n isa cfg q le s l t h
  cases h with
  | processor c d =>
    refine .processor (c.mono le) ?_
    cases d with
    | alone a => exact .alone a
    | memory x a => exact .memory x (Memory.Serve.mono le a)
    | platform a => refine .platform ?_; cases a <;> constructor
    | receive _ _ y x =>
      simp only [Platform.mayArrive, Bool.or_assoc, Bool.or_eq_true] at x
      exact .receive _ _ y (by simpa [Platform.mayArrive, or_assoc] using x.imp_left (le _ _))
  | memory a => exact .memory (Memory.Internal.mono le a)
  | device a => exact .device (Memory.Serve.mono le a)
  | deviceInterrupt => exact .deviceInterrupt
  | tick => exact .tick
  | timer => exact .timer
  | shootdown x y a b c d e => exact .shootdown x y a b (c.mono le) (d.mono le) (e.mono le)
  | skipShootdown x y a b c d => exact .skipShootdown x y a (le _ _ b) c (d.mono le)
  | splitShootdown x y a b c d => exact .splitShootdown x y a (le _ _ b) c (d.mono le)

end X86
