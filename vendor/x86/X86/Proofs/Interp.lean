-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Run
public import X86.Theory.Theorems
public import X86.Proofs.Reachable
public import X86.Proofs.GuestPaging

/-! `InterpreterExact`: each function of the interpreter against its relation. -/

@[expose] public section
namespace X86
open Interp
variable {n : Nat} {p : Profile}

theorem split_at {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    l = l.take k ++ a :: l.drop (k + 1) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp

theorem serveFetch_sound {π : Type} [DecidableEq π] {m m' : Memory π} {i loc b k}
    (h : serveFetch p m i loc b k = some m') :
    m.Serve p i (.fetch loc b) m' := by
  unfold serveFetch at h
  split at h <;> simp only [provided_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bind,
    Option.bind_eq_some_iff, Bool.not_eq_true'] at h
  · obtain ⟨rfl, rfl⟩ := h; exact .fetch _
  · obtain ⟨(⟨a, rfl | ⟨rfl, c⟩⟩ | ⟨⟨rfl, a⟩, c⟩) | ⟨⟨rfl, a⟩, c⟩, rfl⟩ := h
    · exact .fetchKeeping _ a
    · exact .fetchPatched _ a c
    · exact .fetchRewritten _ a c
    · exact .fetchUnsettled _ a (Bool.or_eq_true_iff.2 c)
  · obtain ⟨x, a, ⟨⟨c, d⟩, rfl⟩, rfl⟩ := h
    have := Memory.Serve.fetchEarly (p := p) _ x _ (x.bytes.take loc.length) (split_at a) c
      (by simp [List.take_eq_take_iff])
    rwa [← d] at this

theorem serveMemory_iff {π : Type} [DecidableEq π] {m m' : Memory π} {i e} :
    (∃ k, serveMemory p m i k e = some m') ↔ m.Serve p i e m' := by
  constructor
  · intro ⟨k, h⟩
    unfold serveMemory at h
    split at h <;> try simp only [provided_some, Bool.and_eq_true, Bool.or_eq_true,
      Option.some.injEq, Bool.not_eq_true'] at h
    · exact h.2 ▸ .load _ h.1.1 h.1.2
    · exact h ▸ .store ..
    · exact h.2 ▸ .rmw _ _ h.1.1 h.1.2
    · exact h ▸ .buffered _
    · exact h.2 ▸ .lfence h.1
    · exact h.2 ▸ .drain h.1
    · exact h ▸ .discardPrefetch
    · exact h ▸ .discardRewritten
    · exact serveFetch_sound h
    · exact h ▸ .prefetch _
    · exact h.2 ▸ h.1.elim (.walkRead _) fun a => .walkReadPastBuffer _ a.1 a.2
    · exact h.2 ▸ .walkUpdate _ h.1.1 h.1.2
  · intro h
    cases h with
    | fetchEarly newer _ _ _ a b c =>
      exact ⟨newer.length + 2,
        by simp [serveMemory, serveFetch, provided_some, a, b, Bytes.loc, ← c, -List.map_take]⟩
    | fetchKeeping | fetchPatched | fetchRewritten | fetchUnsettled =>
      exact ⟨1, by
        simp [serveMemory, serveFetch, provided_some, -List.any_eq_true, -List.any_flatMap, *]⟩
    | _ => exact ⟨0, by simp [serveMemory, serveFetch, provided_some, *]⟩

theorem serveMemory_device {π : Type} [DecidableEq π] {m : Memory π} {i k} (e : DeviceAccess) :
    serveMemory p m i k e.event = serveMemory p m i 0 e.event := by
  rcases e with _ | _ | _ | f <;> first | rfl | (cases f <;> rfl)

theorem internal_iff {π : Type} [DecidableEq π] {m m' : Memory π} {i} :
    m.Internal p i m' ↔ ∃ k, propagate p m i k = some m' ∨ repeatStore p m i k = some m' := by
  constructor
  · intro h
    cases h with
    | propagate o _ _ a b => exact ⟨o.length, .inl (by simpa [propagate, provided_some, a] using b)⟩
    | repeatStore o _ _ a b c d =>
      exact ⟨o.length, .inr (by simpa [repeatStore, provided_some, a, c, d] using b)⟩
  · rintro ⟨k, h | h⟩
    · simp only [propagate, bind, Option.bind_eq_some_iff, provided_some] at h
      obtain ⟨e, a, b, rfl⟩ := h
      exact .propagate _ _ _ (split_at a) b
    · simp only [repeatStore, bind, Option.bind_eq_some_iff, provided_some, Bool.and_eq_true] at h
      obtain ⟨e, a, ⟨⟨b, c⟩, d⟩, rfl⟩ := h
      exact .repeatStore _ _ _ (split_at a) b c d

def Oracle.blank : Oracle := ⟨0, false, none, none, 0#64, .noWalk⟩

def Oracle.value {w : Nat} (v : Bits w) : Oracle := { blank with number := v.toNat }

theorem Oracle.ofNat_value {w : Nat} (v : Bits w) : Bits.ofNat w (value v).number = v := by
  simp [value]

theorem platformAnswer_onto {q : PlatformReq} (a : q.Ans) : ∃ x, platformAnswer x q = a := by
  cases q with
  | portIn => exact ⟨.value a, Oracle.ofNat_value a⟩
  | readMsr | random => exact ⟨{ Oracle.blank with register := _ }, rfl⟩
  | tlbsync => exact ⟨{ Oracle.blank with flag := _ }, rfl⟩
  | clock => exact ⟨{ Oracle.blank with number := _ }, rfl⟩
  | _ => exact ⟨.blank, rfl⟩

theorem answer_sound {cpu ram c x q a e c'} (h : answer p cpu ram c x q = some (a, e, c')) :
    Processor.Answer p cpu ram c q a e c' := by
  cases q with
  | any => obtain ⟨b, ⟨⟩⟩ := provided_some.1 h; exact .any (leb_iff.1 b)
  | choice => obtain ⟨b, ⟨⟩⟩ := provided_some.1 h; exact .choice b
  | translate =>
    rw [answer] at h
    split at h <;> obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    · exact .translate (.guest (GuestTlb.translate_iff.2 ⟨_, _, b⟩) (by simp [*]))
    · exact .translate (.host (Tlb.translate_sound b) (by simp_all))
  | translatePhysical =>
    obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact .translatePhysical (.guest (GuestTlb.translate_iff.2 ⟨_, _, b⟩) (Bool.or_true _))
  | _ => cases h; constructor

theorem answer_complete {cpu ram c q a e c'} (h : Processor.Answer p cpu ram c q a e c') :
    ∃ x, answer p cpu ram c x q = some (a, e, c') := by
  cases h with
  | any b => exact ⟨{ Oracle.blank with number := _ }, provided_some.2 ⟨leb_iff.2 b, rfl⟩⟩
  | choice b => exact ⟨{ Oracle.blank with flag := _ }, provided_some.2 ⟨b, rfl⟩⟩
  | translate h =>
    cases h with
    | host h g =>
      dsimp only at g
      obtain ⟨entry, k, hk⟩ := Tlb.translate_complete h
      exact ⟨{ Oracle.blank with entry := entry, lookup := k }, by simp [answer, g, hk]⟩
    | guest h g =>
      obtain ⟨entry, k, hk⟩ := GuestTlb.translate_iff.1 h
      exact ⟨{ Oracle.blank with entry := entry, lookup := k },
        by simp_all [answer, lookUpForGuest, Lookup.linear?]⟩
  | translatePhysical h =>
    cases h with | guest h =>
    obtain ⟨entry, k, hk⟩ := GuestTlb.translate_iff.1 h
    exact ⟨{ Oracle.blank with entry := entry, lookup := k }, by simp [answer, lookUpForGuest, hk]⟩
  | fetch => exact ⟨{ Oracle.blank with code := _ }, rfl⟩
  | load | rmw => exact ⟨.value _, by rw [answer, Oracle.ofNat_value]⟩
  | @platform _ a => obtain ⟨x, rfl⟩ := platformAnswer_onto a; exact ⟨x, rfl⟩
  | _ => exact ⟨.blank, rfl⟩

theorem execute_sound {isa cpu ram c x e c'}
    (h : Interp.execute isa p cpu ram c x c.status = some (e, c')) :
    Processor.Step isa p cpu ram c e c' := by
  unfold Interp.execute at h
  split at h
  next s => cases h; exact .start s
  next s => cases h; exact .wake s
  next s => cases h; exact .commit s
  next s => cases h; exact .stop s
  next s => cases h; exact .resume s
  next s => cases h; exact .raise s
  next s =>
    obtain ⟨y, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact .answer s (answer_sound b)
  next => cases h

theorem stepCore_iff {isa cpu ram c e c'} :
    Processor.Step isa p cpu ram c e c' ↔ ∃ a, stepProcessor isa p cpu ram c a = some (e, c') := by
  constructor
  · intro h
    cases h with
    | start a | commit a | stop a | resume a | wake a | raise a =>
      exact ⟨.execute .blank, by rw [stepProcessor, a]; rfl⟩
    | answer a b =>
      obtain ⟨x, hx⟩ := answer_complete b
      exact ⟨.execute x, by simp [stepProcessor, Interp.execute, a, hx]⟩
    | interrupt a b =>
      obtain ⟨x, hx⟩ := accept_iff.1 b
      exact ⟨.interrupt x, by simp [stepProcessor, provided_some, a, hx]⟩
    | receive => exact ⟨.receive _, rfl⟩
    | @lose page a b => exact ⟨.lose page, by simp only [stepProcessor, a, b]; rfl⟩
    | walk a =>
      cases a with
      | host a g =>
        dsimp only at g
        obtain ⟨entry, k, hk⟩ := Tlb.fill_iff.1 a
        exact ⟨.walk entry k, by simp [stepProcessor, guardThen, g, hk]⟩
      | guest a g =>
        dsimp only at g
        obtain ⟨entry, k, hk⟩ := GuestTlb.fill_iff.1 a
        exact ⟨.guestWalk entry k, by simp [stepProcessor, guardThen, g, hk]⟩
    | setDirty a b x =>
      cases b with
      | host b g =>
        dsimp only at g
        obtain ⟨entry, j, k, hk⟩ := Tlb.mark_iff.1 b
        exact
          ⟨.setDirty entry j k, by simp [stepProcessor, lookingUp, Lookup.linear?, guardThen, *]⟩
      | guest b g =>
        dsimp only at g
        obtain ⟨entry, k, rfl, hk⟩ := GuestTlb.mark_iff.1 b
        exact ⟨.guestSetDirty entry k, by simp [stepProcessor, lookingUp, guardThen, *]⟩
    | readAhead a b d =>
      obtain ⟨k, hk⟩ := ReadAhead.step_iff.1 d
      exact ⟨.readAhead k, by simp [stepProcessor, translating, provided_some, a, b, hk]⟩
    | answerEarly a b c => exact ⟨.answerEarly, by simp [stepProcessor, answeredEarly, a, b, c]⟩
    | evict a =>
      cases a with
      | host before _ _ a => exact ⟨.evict before.length, by simp [stepProcessor, provided_some, a]⟩
      | linear k h => exact ⟨.evictLinear k, provided_some.2 ⟨ltb_iff.2 h, rfl⟩⟩
      | nested k h => exact ⟨.evictNested k, provided_some.2 ⟨ltb_iff.2 h, rfl⟩⟩
    | prefetch a b => exact ⟨.prefetch _, provided_some.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, rfl⟩⟩
    | @lease e _ a => exact ⟨.lease e, by simp [stepProcessor, a]⟩
  · rintro ⟨a, h⟩
    cases a <;> simp only [stepProcessor, bind, Option.bind_eq_some_iff, provided_some,
      Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, ltb_iff, Bool.not_eq_true',
      GuestTlb.linear?_some] at h
    case execute => exact execute_sound h
    case interrupt => obtain ⟨y, a, b, rfl, rfl⟩ := h; exact .interrupt b (accept_iff.2 ⟨_, a⟩)
    case receive => obtain ⟨rfl, rfl⟩ := h; exact .receive
    case lose => obtain ⟨⟨a, b⟩, rfl, rfl⟩ := h; exact .lose a (by simp [b])
    case walk => obtain ⟨y, a, g, rfl, rfl⟩ := h; exact .walk (.host (Tlb.fill_iff.2 ⟨_, _, a⟩) g)
    case guestWalk =>
      obtain ⟨y, a, g, rfl, rfl⟩ := h; exact .walk (.guest (GuestTlb.fill_iff.2 ⟨_, _, a⟩) g)
    case setDirty =>
      obtain ⟨_, a, x, rfl, y, b, g, rfl, rfl⟩ := h
      unfold lookingUp at a
      split at a
      · exact .setDirty ‹_› (.host (Tlb.mark_iff.2 ⟨_, _, _, b⟩) g) a
      · cases a
    case guestSetDirty =>
      obtain ⟨x, a, y, b, g, rfl, rfl⟩ := h
      unfold lookingUp at a
      split at a
      · exact .setDirty ‹_› (.guest (GuestTlb.mark_iff.2 ⟨_, _, rfl, b⟩) g) a
      · cases a
    case readAhead =>
      obtain ⟨x, a, y, b, c, rfl, rfl⟩ := h
      unfold translating at a
      split at a <;> cases a
      exact .readAhead c ‹_› (ReadAhead.step_iff.2 ⟨_, b⟩)
    case answerEarly =>
      obtain ⟨x, a, y, b, rfl, rfl⟩ := h
      unfold answeredEarly at b
      split at b
      · obtain ⟨_, c, rfl⟩ := Option.map_eq_some_iff.1 b
        exact .answerEarly ‹_› a c
      · cases b
    case evict =>
      obtain ⟨a, rfl, rfl⟩ := h
      exact .evict (.host _ _ _ (split_at (List.getElem?_eq_getElem a)))
    case evictLinear => obtain ⟨a, rfl, rfl⟩ := h; exact .evict (.linear _ a)
    case evictNested => obtain ⟨a, rfl, rfl⟩ := h; exact .evict (.nested _ a)
    case prefetch => obtain ⟨⟨a, b⟩, rfl, rfl⟩ := h; exact .prefetch a b
    case lease => obtain ⟨_, a, rfl, rfl⟩ := h; exact .lease a

theorem servePlatform_iff {cfg : Config n} {s s' i q a} :
    Platform.Serve cfg s i q a s' ↔ servePlatform cfg s i q a = some s' := by
  constructor
  · intro h
    cases h <;> simp [servePlatform, provided_some]
  · intro h
    cases q <;> simp only [servePlatform, provided_some, beq_iff_eq, Option.some.injEq] at h
    all_goals first
      | (subst h; constructor)
      | (obtain ⟨rfl, rfl⟩ := h; constructor)

theorem serve_iff {cfg : Config n} {s t i e} :
    Machine.Serve cfg (x86Memory cfg.profile) s i e t ↔ ∃ k, serve cfg s i k e = some t := by
  constructor
  · intro h
    cases h with
    | alone a => cases e <;> cases a <;> exact ⟨0, rfl⟩
    | memory x a =>
      obtain ⟨k, a⟩ := serveMemory_iff.2 a
      cases e <;> cases x <;> exact ⟨k, by simp [serve, a]⟩
    | platform a => exact ⟨0, by simp [serve, servePlatform_iff.1 a]⟩
    | receive before _ a b => exact ⟨before.length, by simp [serve, provided_some, a, b]⟩
  · rintro ⟨k, h⟩
    cases e <;> simp only [serve, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    case memory | speculative =>
      obtain ⟨_, a, rfl⟩ := h; exact .memory rfl (serveMemory_iff.1 ⟨_, a⟩)
    case platform => obtain ⟨_, a, rfl⟩ := h; exact .platform (servePlatform_iff.2 a)
    case receive =>
      obtain ⟨a, rfl⟩ := provided_some.1 h
      have ⟨a, b⟩ := Bool.and_eq_true_iff.1 a
      exact .receive _ _ (split_at (beq_iff_eq.1 a)) b
    all_goals exact h ▸ .alone rfl

theorem waited_iff {cfg : Config n} {s x i} :
    Machine.ShootdownOrdered cfg (x86Memory cfg.profile) s x i ↔ shootdownOrdered cfg s x i =
        true := by
  rw [shootdownOrdered, Bool.or_eq_true]
  refine ⟨fun h => ?_, (·.elim (fun a => .drained (.drain a)) .skipped)⟩
  cases h with
  | drained a => exact (serveMemory_iff.2 a).elim fun _ a => .inl (provided_some.1 a).1
  | skipped a => exact .inr a

theorem refetched_iff {cfg : Config n} {s i m} :
    Machine.ShootdownPrefetch cfg (x86Memory cfg.profile) s.mem i m ↔
      ∃ b, shootdownPrefetch cfg s i b = some m := by
  constructor
  · rintro (⟨⟨⟩⟩ | a)
    · exact ⟨false, rfl⟩
    · exact ⟨true, provided_some.2 ⟨a, rfl⟩⟩
  · rintro ⟨_ | _, h⟩
    · cases h; exact .dropped .discardPrefetch
    · obtain ⟨a, rfl⟩ := provided_some.1 h; exact .kept a

theorem interpreterExact : Theorems.InterpreterExact := by
  intro n isa cfg s t l
  constructor
  · intro h
    cases h with
    | @processor i _ _ _ a b =>
      obtain ⟨x, hx⟩ := stepCore_iff.1 a
      obtain ⟨k, hk⟩ := serve_iff.1 b
      exact ⟨.processor i x k, by simp [next, hx, hk]⟩
    | @memory i _ a =>
      obtain ⟨k, h | h⟩ := internal_iff.1 a
      · exact ⟨.propagate i k, by simp [next, h]⟩
      · exact ⟨.repeatStore i k, by simp [next, h]⟩
    | @device d e _ a =>
      obtain ⟨k, a⟩ := serveMemory_iff.2 a
      exact ⟨.device d e, by simp [next, (serveMemory_device e).symm.trans a]⟩
    | deviceInterrupt => exact ⟨.deviceInterrupt _, rfl⟩
    | tick => exact ⟨.tick _, rfl⟩
    | timer => exact ⟨.timer _ _, rfl⟩
    | shootdown before _ sent retired a b c =>
      obtain ⟨keep, c⟩ := refetched_iff.1 c
      exact ⟨.shootdown before.length keep,
        by simp [next, provided_some, sent, retired, waited_iff.1 a, waited_iff.1 b, c]⟩
    | skipShootdown before _ sent a b c =>
      exact
        ⟨.skipShootdown before.length, by simp [next, provided_some, sent, a, b, waited_iff.1 c]⟩
    | splitShootdown before _ sent a b c =>
      exact
        ⟨.splitShootdown before.length, by simp [next, provided_some, sent, a, b, waited_iff.1 c]⟩
  · rintro ⟨a, h⟩
    cases a <;> simp only [next, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    case processor =>
      obtain ⟨y, a, u, b, rfl, rfl⟩ := h
      exact .processor (stepCore_iff.2 ⟨_, a⟩) (serve_iff.2 ⟨_, b⟩)
    case propagate => obtain ⟨_, a, rfl, rfl⟩ := h; exact .memory (internal_iff.2 ⟨_, .inl a⟩)
    case repeatStore => obtain ⟨_, a, rfl, rfl⟩ := h; exact .memory (internal_iff.2 ⟨_, .inr a⟩)
    case device => obtain ⟨_, a, rfl, rfl⟩ := h; exact .device (serveMemory_iff.1 ⟨_, a⟩)
    case deviceInterrupt => obtain ⟨rfl, rfl⟩ := h; exact .deviceInterrupt
    case tick => obtain ⟨rfl, rfl⟩ := h; exact .tick
    case timer => obtain ⟨rfl, rfl⟩ := h; exact .timer
    case shootdown =>
      simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq] at h
      obtain ⟨_, x, _, d, ⟨⟨a, b⟩, c⟩, rfl, rfl⟩ := h
      exact .shootdown _ _ (split_at x) a (waited_iff.2 b) (waited_iff.2 c) (refetched_iff.2 ⟨_, d⟩)
    case skipShootdown =>
      simp only [provided_some, Bool.and_eq_true, Prod.mk.injEq] at h
      obtain ⟨_, x, ⟨⟨a, b⟩, c⟩, rfl, rfl⟩ := h
      exact .skipShootdown _ _ (split_at x) a b (waited_iff.2 c)
    case splitShootdown =>
      simp only [provided_some, Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq] at h
      obtain ⟨_, x, ⟨⟨a, b⟩, c⟩, rfl, rfl⟩ := h
      exact .splitShootdown _ _ (split_at x) a b (waited_iff.2 c)

/-- The machine can reach the state where the interpreter stops, whatever its outcome. -/
theorem Interp.run_endsIn {n} (isa) (cfg : Config n) (schedule step fuel s) :
    let t := run isa cfg schedule step fuel s
    (machine isa cfg).EndsIn s t t.outcome := by
  refine ⟨?_, rfl⟩
  induction fuel generalizing step s with
  | zero => exact .start
  | succ fuel ih =>
    unfold Interp.run
    split
    · exact .start
    · split
      next y h =>
        obtain ⟨a, _, h⟩ := List.exists_of_findSome?_eq_some h
        exact .head ((interpreterExact ..).2 ⟨a, h⟩) (ih (step + 1) y.2)
      next => exact .start

end X86
