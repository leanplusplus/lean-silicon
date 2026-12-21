-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bytes
public import X86.Theory.Theorems

/-! Memory and the reference simulate each other. The reference cannot buffer an MFENCE, so it owes
that event, and those buffered behind it, until the fence leaves. It owes what was buffered at the
start until the agent first steps. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π] {p : Profile} {shared : PAddr → Bool}

namespace Ex86

def Agree (shared : PAddr → Bool) (t u : Contents) : Prop :=
  ∀ a, shared a = true → t.get a = u.get a

theorem written_filter {a} (h : shared a = true) (bytes : Bytes) (b) :
    byteAfter a b (bytes.filter (shared ·.1)) = byteAfter a b bytes := by
  induction bytes generalizing b with
  | nil => rfl
  | cons x bytes ih =>
    rw [List.filter_cons]
    split
    · rw [written_cons, written_cons, ih]
    · rw [written_cons, ih, if_neg]
      rintro rfl
      contradiction

theorem Agree.write {t u} (h : Agree shared t u) (bytes : Bytes) :
    Agree shared (t.write (bytes.filter (shared ·.1))) (u.write bytes) := fun a s => by
  rw [Contents.get_write, Contents.get_write, written_filter s, h a s]

theorem Agree.skip {t u} (h : Agree shared t u) {bytes : Bytes} (o : bytes.outside shared = true) :
    Agree shared t (u.write bytes) := fun a s => by
  rw [Contents.get_write, written_outside, h a s]
  intro m
  simp [Bytes.outside, List.any_eq_true.2 ⟨a, m, s⟩] at o

theorem Agree.holds {t u} (h : Agree shared t u) {bytes : Bytes} (k : u.holds bytes = true) :
    t.holds (bytes.filter (shared ·.1)) = true :=
  Contents.holds_iff.2 fun x m =>
    have ⟨m, s⟩ := List.mem_filter.1 m
    (h _ s).trans (Contents.holds_iff.1 k x m)

theorem write_append (t : Contents) (x y : Bytes) : t.write (x ++ y) = (t.write x).write y :=
  List.foldl_append

inductive Image (shared : PAddr → Bool) : BufferEntry → Ex86Entry → Prop
  | write {bytes} : Image shared (.write .plain bytes) (.write (bytes.filter (shared ·.1)))
  | stream {bytes} : Image shared (.write .nonTemporal bytes)
    (.nonTemporal (bytes.filter (shared ·.1)))
  | string {bytes} : Image shared (.write .string bytes) (.string (bytes.filter (shared ·.1)))
  | sfence : Image shared (.fence .sfence) .sfence
  | endString : Image shared (.fence .endString) .endString

theorem Image.total (e : BufferEntry) : e = .fence .mfence ∨ ∃ x, Image shared e x := by
  rcases e with ⟨_ | _ | _, _⟩ | _ | _ | _ <;>
    first | exact .inl rfl | exact .inr ⟨_, by constructor⟩

theorem Image.event {e x} (h : Image shared e x) : e.event.within shared = some x.event := by
  cases h <;> rfl

theorem Image.bytes {e x} (h : Image shared e x) : x.bytes = e.bytes.filter (shared ·.1) := by
  cases h <;> rfl

theorem Image.passes {e x o y} (h : Image shared e x) (k : Image shared o y)
    (ok : e.passes p o = true) : x.passes p y = true := by
  have sub (b : Bytes) {a} (m : a ∈ Bytes.loc (b.filter (shared ·.1))) : a ∈ b.loc :=
    (List.filter_sublist.map _).subset m
  have apart : (!overlap x.bytes.loc y.bytes.loc) = true := by
    rw [h.bytes, k.bytes, overlap_eq_false.2 fun a m m' =>
      BufferEntry.passes_apart ok a (sub _ m) (sub _ m')]
    rfl
  cases h <;> cases k <;> first
    | exact apart | exact Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 ok).1, apart⟩ | cases ok

abbrev mfence : MemEvent := .fence (.buffered .mfence)

/-- A buffer, the buffer that stands for it, and the events still owed. -/
inductive Tracks (shared : PAddr → Bool) : List BufferEntry → List Ex86Entry → List MemEvent → Prop
  | nil : Tracks shared [] [] []
  | held {e x q b o} (image : Image shared e x) (rest : Tracks shared q b o) :
      Tracks shared (e :: q) (x :: b) o
  | fence {q b o} (rest : Tracks shared q b o) :
      Tracks shared (.fence .mfence :: q) [] (mfence :: (b.map Ex86Entry.event ++ o))

/-- How the reference answers when `e` leaves and `q` remains. -/
inductive Left (p : Profile) (shared : PAddr → Bool) (q : List BufferEntry) :
    BufferEntry → List Ex86Entry → List MemEvent → Prop
  | held {e x b c o} (image : Image shared e x) (ready : b.all (x.passes p) = true)
      (rest : Tracks shared q (b ++ c) o) : Left p shared q e (b ++ x :: c) o
  | fence {b o} (rest : Tracks shared q b o) :
      Left p shared q (.fence .mfence) [] (mfence :: (b.map Ex86Entry.event ++ o))

/-- The same once the reference has buffered what it can. -/
def Lags (shared : PAddr → Bool) (q : List BufferEntry) (b : List Ex86Entry) (o : List MemEvent) :
    Prop :=
  ∃ c rest, Tracks shared q (b ++ c) rest ∧ o = c.map Ex86Entry.event ++ rest

variable {q : List BufferEntry} {b : List Ex86Entry} {o : List MemEvent} {e : BufferEntry}

theorem Lags.start (q : List BufferEntry) :
    Lags shared q [] ((q.map BufferEntry.event).filterMap (·.within shared)) := by
  induction q with
  | nil => exact ⟨[], [], .nil, rfl⟩
  | cons e q ih =>
    obtain ⟨c, o, h, k⟩ := ih
    obtain rfl | ⟨x, image⟩ := Image.total (shared := shared) e
    · exact ⟨[], _, .fence h, congrArg (mfence :: ·) k⟩
    · exact ⟨x :: c, o, .held image h,
        by rw [List.map_cons, List.filterMap_cons, image.event, k]; rfl⟩

theorem Lags.of_events
    (e : b.map Ex86Entry.event ++ o = (q.map BufferEntry.event).filterMap (·.within shared)) :
    Lags shared q b o := by
  induction b generalizing q with
  | nil => exact (show o = _ from e) ▸ .start q
  | cons x b ih =>
    obtain _ | ⟨y, q⟩ := q
    · cases e
    obtain rfl | ⟨z, image⟩ := Image.total (shared := shared) y
    · cases x <;> cases e
    rw [List.map_cons, List.map_cons, List.filterMap_cons, image.event] at e
    obtain ⟨c, r, t, k⟩ := ih (List.cons.inj e).2
    obtain rfl : x = z := by have := (List.cons.inj e).1; cases x <;> cases z <;> cases this <;> rfl
    exact ⟨c, r, .held image t, k⟩

theorem Tracks.events (h : Tracks shared q b o) :
    b.map Ex86Entry.event ++ o = (q.map BufferEntry.event).filterMap (·.within shared) := by
  induction h with
  | nil => rfl
  | held x _ ih => rw [List.map_cons, List.map_cons, List.filterMap_cons, x.event, ← ih]; rfl
  | fence _ ih => exact congrArg (mfence :: ·) ih

theorem Tracks.addFence (h : Tracks shared q b o) :
    Tracks shared (q ++ [.fence .mfence]) b (o ++ [mfence]) := by
  induction h with
  | nil => exact .fence .nil
  | held x _ ih => exact .held x ih
  | fence _ ih => simpa using ih.fence

theorem Tracks.add {x} (h : Tracks shared q b o) (image : Image shared e x) :
    o = [] ∧ Tracks shared (q ++ [e]) (b ++ [x]) o ∨
      Tracks shared (q ++ [e]) b (o ++ [x.event]) := by
  induction h with
  | nil => exact .inl ⟨rfl, .held image .nil⟩
  | held y _ ih => exact ih.imp (fun z => ⟨z.1, .held y z.2⟩) (.held y)
  | fence _ ih =>
    rcases ih with ⟨rfl, ih⟩ | ih <;> exact .inr (by simpa using ih.fence)

theorem Tracks.unfenced {t u} (h : Tracks shared q b o) (free : q.any (·.isFence .mfence) = false)
    (mem : Agree shared t u) : o = [] ∧ Agree shared (t.write (b.flatMap Ex86Entry.bytes))
      ((q.map BufferEntry.bytes).foldl Contents.write u) := by
  induction h generalizing t u with
  | nil => exact ⟨rfl, mem⟩
  | held x _ ih =>
    rw [List.flatMap_cons, write_append, x.bytes]
    exact ih (Bool.or_eq_false_iff.1 free).2 (mem.write _)
  | fence => cases free

theorem Tracks.leave {older newer} (h : Tracks shared (older ++ e :: newer) b o)
    (ready : older.all (e.passes p) = true) : Left p shared (older ++ newer) e b o := by
  induction older generalizing b with
  | nil =>
    cases h with
    | held x h => exact .held (b := []) x rfl h
    | fence h => exact .fence h
  | cons f older ih =>
    have ⟨first, ready⟩ := Bool.and_eq_true_iff.1 ready
    cases h with
    | held y h =>
      cases ih h ready with
      | held x r h =>
        exact .held (b := _ :: _) x (Bool.and_eq_true_iff.2 ⟨x.passes y first, r⟩) (.held y h)
      | fence => cases y <;> cases first
    | fence => rcases e with ⟨_ | _ | _, _⟩ | _ | _ | _ <;> cases first

abbrev History (π : Type) := List (Agent π × MemEvent)
abbrev Owed (π : Type) := Table (Agent π) (List MemEvent)

abbrev Queues (π : Type) := Table (Agent π) (List BufferEntry)

structure Sim (shared : PAddr → Bool) (c : Contents) (Q : Queues π) (s : Ex86 π) (owed : Owed π) :
    Prop where
  mem : Agree shared s.contents c
  queues : ∀ i, Lags shared (Q.get i) (s.buffer.get i) (owed.get i)

/-- From `s`, the reference pays what it owes and serves `seen`. -/
def Finishes (p : Profile) (shared : PAddr → Bool) (final : Memory π) (s : Ex86 π) (owed : Owed π)
    (seen : History π) : Prop :=
  ∃ k last, (ex86Memory p).Trace s k last ∧ Agree shared last.contents final.contents ∧
    (∀ i, ∃ late, eventsOf i k ++ late = owed.get i ++ eventsOf i seen ∧
      (last.buffer.get i).map Ex86Entry.event ++ late =
        (final.buffered i).filterMap (·.within shared)) ∧
    k.filter (·.2.immediate) = seen.filter (·.2.immediate)

variable {m t : Memory π} {s s' : Ex86 π} {owed : Owed π} {i : Agent π} {x : MemEvent}
  {final : Memory π} {seen : History π} {c : Contents} {Q : Queues π}

theorem eventsOf_cons (i j : Agent π) (x) (h : History π) :
    eventsOf j ((i, x) :: h) = if j = i then x :: eventsOf j h else eventsOf j h := by
  by_cases c : j = i
  · simp [eventsOf, c]
  · simp [eventsOf, c, Ne.symm c]

theorem Finishes.now (step : s.Serve i x s') (paid : owed.get i = [])
    (rest : Finishes p shared final s' owed seen) :
    Finishes p shared final s owed ((i, x) :: seen) := by
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  refine ⟨(i, x) :: k, last, .event step trace, mem, fun j => (each j).imp fun _ => .imp_left ?_,
    by simp only [List.filter_cons, all]⟩
  simp only [eventsOf_cons]
  split <;> simp [*]

theorem Finishes.later (lags : x.immediate = false)
    (rest : Finishes p shared final s (owed.set i (owed.get i ++ [x])) seen) :
    Finishes p shared final s owed ((i, x) :: seen) := by
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  refine ⟨k, last, trace, mem, fun j => (each j).imp fun _ => .imp_left ?_, by simp [lags, all]⟩
  simp only [eventsOf_cons, Table.get_set']
  split <;> simp [*]

theorem Finishes.pay (step : s.Serve i x s') (lags : x.immediate = false)
    (rest : Finishes p shared final s' (owed.set i o) seen) :
    Finishes p shared final s (owed.set i (x :: o)) seen := by
  obtain ⟨k, last, trace, mem, each, all⟩ := rest
  refine ⟨(i, x) :: k, last, .event step trace, mem, fun j => (each j).imp fun _ => .imp_left ?_,
    by simp [lags, all]⟩
  simp only [eventsOf_cons, Table.get_set']
  split <;> simp [*]

theorem Finishes.refill {mem buffer c}
    (rest : Finishes p shared final ⟨mem, Table.set buffer i (c ++ b)⟩ (owed.set i o) seen) :
    Finishes p shared final ⟨mem, buffer.set i c⟩ (owed.set i (b.map Ex86Entry.event ++ o))
      seen := by
  induction b generalizing c with
  | nil => simpa using rest
  | cons y b ih =>
    refine .pay (.enqueue y) (by cases y <;> rfl) ?_
    simp only [Table.get_set_self, Table.set_set]
    exact ih (by simpa using rest)

theorem Sim.set {d c'} (h : Sim shared c Q s owed) (mem : Agree shared d c')
    (queue : Tracks shared q b o) :
    Sim shared c' (Q.set i q) ⟨d, s.buffer.set i b⟩ (owed.set i o) := by
  refine ⟨mem, fun j => ?_⟩
  simp only [Table.get_set']
  split
  · exact ⟨[], _, by rwa [List.append_nil], rfl⟩
  · exact h.queues j

omit [DecidableEq π] in
theorem Sim.drained (h : Sim shared c Q s owed) (d : Q.get i = []) :
    s.buffer.get i = [] ∧ owed.get i = [] := by
  obtain ⟨b, o, k, e⟩ := d ▸ h.queues i
  generalize z : s.buffer.get i ++ b = y at k
  cases k
  simp_all

/-- What the rest of a run gives, from these contents and buffers. -/
def Rest (p : Profile) (shared : PAddr → Bool) (final : Memory π) (c : Contents) (Q : Queues π)
    (seen : History π) : Prop :=
  ∀ s owed, Sim shared c Q s owed → Finishes p shared final s owed seen

theorem Rest.paid (i) (rest : ∀ s owed, Sim shared c Q s owed →
    Tracks shared (Q.get i) (s.buffer.get i) (owed.get i) → Finishes p shared final s owed seen) :
    Rest p shared final c Q seen := fun s owed h => by
  obtain ⟨b, o, k, e⟩ := h.queues i
  have now := h.set (i := i) h.mem k
  rw [Table.set_get] at now
  simpa only [← e, Table.set_get] using (rest _ _ now (by simpa only [Table.get_set_self])).refill

theorem Rest.skip {bytes : Bytes} (out : bytes.outside shared = true)
    (rest : Rest p shared final (c.write bytes) Q seen) : Rest p shared final c Q seen :=
  fun _ _ h => rest _ _ ⟨h.mem.skip out, h.queues⟩

def cut (shared : PAddr → Bool) (h : History π) : History π :=
  h.filterMap fun x => (x.2.within shared).map fun e => (x.1, e)

theorem Rest.enqueue (rest : Rest p shared final c (Q.set i (Q.get i ++ [e])) seen) :
    Rest p shared final c Q (cut shared [(i, e.event)] ++ seen) := .paid i fun s owed h k => by
  obtain rfl | ⟨y, image⟩ := Image.total (shared := shared) e
  · have := rest _ _ (h.set h.mem k.addFence)
    exact .later rfl (by rwa [Table.set_get] at this)
  rw [show cut shared [(i, e.event)] = [(i, y.event)] by simp [cut, image.event],
    List.singleton_append]
  rcases k.add image with ⟨paid, k⟩ | k
  · exact .now (.enqueue y) paid (by simpa only [Table.set_get] using rest _ _ (h.set h.mem k))
  · exact .later (by cases y <;> rfl) (by simpa only [Table.set_get] using rest _ _ (h.set h.mem k))

/-- A load through `q` may give these bytes. -/
def Sees (shared : PAddr → Bool) (c : Contents) (q : List BufferEntry) (bytes : Bytes) : Prop :=
  q.any (·.isFence .mfence) = false ∧ ∀ y ∈ bytes, shared y.1 = true →
    ((q.map BufferEntry.bytes).foldl Contents.write c).get y.1 = y.2

theorem Sees.served {bytes} (step : m.Serve p i (.load bytes) t) :
    Sees shared m.contents (m.buffer.get i) bytes := by
  cases step with
  | load _ ready current =>
    exact ⟨show m.fenced i = false by simpa using (Bool.and_eq_true_iff.1 ready).1,
      fun y k _ => Contents.holds_iff.1 (m.seenBy_eq i ▸ current :) y k⟩

theorem Rest.load {bytes} (sees : Sees shared c (Q.get i) bytes)
    (rest : Rest p shared final c Q seen) :
    Rest p shared final c Q (cut shared [(i, .load bytes)] ++ seen) := .paid i fun _ _ h k =>
  have ⟨paid, view⟩ := k.unfenced sees.1 h.mem
  .now (.load _ (Contents.holds_iff.2 fun y z =>
    have ⟨z, s⟩ := List.mem_filter.1 z
    (view _ s).trans (sees.2 y z s))) paid (rest _ _ h)

theorem Rest.lfence (free : (Q.get i).any (·.isFence .mfence) = false)
    (rest : Rest p shared final c Q seen) :
    Rest p shared final c Q ((i, .fence .lfence) :: seen) :=
  .paid i fun _ _ h k => .now .lfence (k.unfenced free h.mem).1 (rest _ _ h)

theorem Rest.serve {q} (step : m.Serve q i x t) (out : x.foreign.outside shared = true)
    (same : m.buffer.get i = Q.get i)
    (rest : Rest p shared final t.contents (Q.set i (t.buffer.get i)) seen) :
    Rest p shared final m.contents Q (cut shared [(i, x)] ++ seen) := by
  have kept {c} (rest : Rest p shared final c (Q.set i (m.buffer.get i)) seen) :
      Rest p shared final c Q seen := by rwa [same, Table.set_get] at rest
  have grown {e}
      (rest : Rest p shared final m.contents (Q.set i ((m.enqueue i e).buffer.get i)) seen) :=
    Rest.enqueue (e := e) (same ▸ (Table.get_set_self .. : (m.enqueue i e).buffer.get i = _) ▸ rest)
  have empty (d : m.drained i = true) := same ▸ Memory.drained_iff.1 d
  cases step with
  | load _ ready current => exact (kept rest).load (same ▸ Sees.served (.load _ ready current))
  | store | buffered => exact grown rest
  | rmw who changes ready current =>
    cases who with
    | implicit => exact (kept rest).skip out
    | lock =>
      intro s owed h
      have ⟨a, b⟩ := h.drained (empty ready)
      refine .now (.rmw _ a ?_) b (kept rest _ _ ⟨?_, h.queues⟩)
      · have := h.mem.holds current
        rwa [oldBytes, List.filter_map] at this
      · have := h.mem.write (newBytes changes)
        rwa [newBytes, List.filter_map] at this
  | lfence ready => exact (kept rest).lfence (same ▸ ready)
  | drain ready =>
    exact fun _ _ h => have ⟨a, b⟩ := h.drained (empty ready); .now (.drain a) b (kept rest _ _ h)
  | walkUpdate => exact (kept rest).skip out
  | _ => exact kept rest

theorem Rest.internal (step : m.Internal p i t) (more : Q.get i = m.buffer.get i ++ q)
    (rest : Rest p shared final t.contents (Q.set i (t.buffer.get i ++ q)) seen) :
    Rest p shared final m.contents Q seen := .paid i fun s owed h k => by
  generalize hb : s.buffer.get i = b, ho : owed.get i = o at k
  cases step with
  | repeatStore _ _ _ queue ready allowed string =>
    rw [Memory.land, Memory.overwrite, ← more, Table.set_get] at rest
    rw [more, queue, List.append_assoc] at k
    cases k.leave ready with
    | held image r =>
      cases image <;> cases string
      obtain ⟨_, _, trace, z⟩ := rest ⟨_, _⟩ _ ⟨h.mem.write _, h.queues⟩
      exact ⟨_, _, .silent (Internal.repeatStore _ _ _ hb r allowed) trace, z⟩
    | fence => cases string
  | propagate _ _ _ queue ready =>
    rw [Memory.setBuffer, Table.get_set_self, List.append_assoc] at rest
    rw [more, queue, List.append_assoc] at k
    cases k.leave ready with
    | held image r l =>
      obtain ⟨_, _, trace, z⟩ := rest _ _ (h.set (image.bytes ▸ h.mem.write _ :) l)
      exact ⟨_, _, .silent (Internal.propagate _ _ _ hb r) trace,
        by simpa only [← ho, Table.set_get] using z⟩
    | fence l =>
      have := Finishes.pay (.mfence (Table.get_set_self ..)) rfl
        (Finishes.refill (c := []) (rest _ _ (h.set h.mem l)))
      simpa only [← ho, ← hb, Table.set_get] using this

theorem Rest.nil : Rest p shared final final.contents final.buffer [] := fun s owed h =>
  ⟨[], s, .nil, h.mem, fun i => ⟨owed.get i, (List.append_nil _).symm, by
    obtain ⟨_, _, k, e⟩ := h.queues i
    rw [e, ← List.append_assoc, ← List.map_append]
    exact k.events⟩, rfl⟩

theorem Rest.follows {h} (rest : Rest p shared final m.contents m.buffer (cut shared h)) :
    Ex86Follows p shared m final h := fun s owed trails =>
  have ⟨k, t, a, b, c, d⟩ := rest s (.ofFn owed) ⟨trails.1, fun i => .of_events (trails.2 i)⟩
  ⟨k, t, fun i => (c i).choose, a, ⟨b, fun i => (c i).choose_spec.2⟩,
    fun i => (c i).choose_spec.1, d⟩

omit [DecidableEq π] in
theorem Trails.idle :
    (idle m.contents).Trails shared m fun i => (m.buffered i).filterMap (·.within shared) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem others {e} (step : x86Memory p m (i, e) t) :
    m.buffer.set i (t.buffer.get i) = t.buffer := by
  cases e <;> cases step <;>
    first | exact Table.set_get .. | exact congrArg _ (Table.get_set_self ..)

theorem Rest.trace {h} (trace : (x86Memory p).Trace m h t)
    (out : h.all (·.2.foreign.outside shared)) :
    Rest p shared t m.contents m.buffer (cut shared h) := by
  induction trace with
  | nil => exact .nil
  | event step _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at out
    rw [← List.singleton_append, cut, List.filterMap_append]
    exact .serve step out.1 rfl (by rw [others step]; exact ih out.2)
  | silent step _ ih =>
    exact .internal step (List.append_nil _).symm
      (by rw [List.append_nil, others step]; exact ih out)

/-! The other direction. -/

def entry : Ex86Entry → BufferEntry
  | .write bytes => .write .plain bytes
  | .nonTemporal bytes => .write .nonTemporal bytes
  | .string bytes => .write .string bytes
  | .sfence => .fence .sfence
  | .endString => .fence .endString

structure Same (m : Memory π) (s : Ex86 π) : Prop where
  mem : m.contents = s.contents
  queues : ∀ i, m.buffer.get i = (s.buffer.get i).map entry

theorem entry_bytes (y : Ex86Entry) : (entry y).bytes = y.bytes := by cases y <;> rfl

omit [DecidableEq π] in
theorem same_iff : Same m s ↔ m.Mirrors s := by
  have event (y) : (entry y).event = y.event := by cases y <;> rfl
  have one {x y : BufferEntry} (h : x.event = y.event) : x = y := by
    cases x <;> cases y <;> cases h <;> rfl
  refine ⟨fun h => ⟨h.1, fun i => ?_⟩, fun h => ⟨h.1, fun i => ?_⟩⟩
  · simp [Memory.buffered, h.2, event]
  · exact (List.map_inj_right fun _ _ => one).1 ((h.2 i).trans (by simp [event]))

theorem entry_passes {y} (streams : p.allows .nonTemporalStoresReorder = true)
    (ready : b.all (y.passes p) = true) : (b.map entry).all ((entry y).passes p) = true := by
  rw [List.all_map]
  refine List.all_eq_true.2 fun z hz => ?_
  have := List.all_eq_true.1 ready z hz
  cases y <;> cases z <;>
    first | exact Bool.and_eq_true_iff.2 ⟨streams, this⟩ | exact this

theorem Same.set {f} (h : Same m s) (queue : q = b.map entry) :
    Same ⟨c, m.buffer.set i q, f⟩ ⟨c, s.buffer.set i b⟩ := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [Table.get_set']
  split
  · exact queue
  · exact h.queues j

theorem unfenced (b : List Ex86Entry) : (b.map entry).any (BufferEntry.isFence .mfence) =
    false := by
  induction b with
  | nil => rfl
  | cons y _ ih => cases y <;> exact ih

theorem write_all (b : List Ex86Entry) (t : Contents) :
    ((b.map entry).map BufferEntry.bytes).foldl Contents.write t =
      t.write (b.flatMap Ex86Entry.bytes) := by
  induction b generalizing t with
  | nil => rfl
  | cons y _ ih => rw [List.flatMap_cons, write_append, ← entry_bytes]; exact ih _

theorem covers {h} (mixes : p.allows .partialForwarding = true)
    (streams : p.allows .nonTemporalStoresReorder = true) (trace : (ex86Memory p).Trace s h s')
    (same : Same m s) : ∃ t, (x86Memory p).Trace m h t ∧ Same t s' := by
  induction trace generalizing m with
  | nil => exact ⟨m, .nil, same⟩
  | @silent _ _ _ i _ step _ ih =>
    cases step with
    | propagate older y newer held ready =>
      obtain ⟨t, trace, last⟩ := ih (same.set
        (f := (m.land i.isProcessor (entry y).bytes).prefetched) List.map_append.symm)
      rw [← same.mem, ← entry_bytes] at trace
      exact ⟨t, .silent (i := i) (.propagate _ _ (newer.map entry) (by simp [same.queues, held])
        (entry_passes streams ready)) trace, last⟩
    | repeatStore older y newer held ready allowed =>
      obtain ⟨t, trace, last⟩ :=
        ih (m := m.land i.isProcessor y) ⟨congrArg (Contents.write · _) same.mem, same.queues⟩
      exact ⟨t, .silent (i := i) (.repeatStore _ _ (newer.map entry) (by simp [same.queues, held])
        (entry_passes streams ready) allowed rfl) trace, last⟩
  | @event s _ _ i _ _ step _ ih =>
    have free : m.fenced i = false := by rw [Memory.fenced, same.queues, unfenced]
    have drained (empty : s.buffer.get i = []) : m.drained i = true :=
      Memory.drained_iff.2 (by rw [same.queues, empty]; rfl)
    have next {x t s'} (served : m.Serve p i x t) {h} :
        (∃ u, (x86Memory p).Trace t h u ∧ Same u s') →
        ∃ u, (x86Memory p).Trace m ((i, x) :: h) u ∧ Same u s' :=
      fun ⟨u, trace, last⟩ => ⟨u, .event served trace, last⟩
    cases step with
    | load _ current =>
      refine next (.load _ (by simp [Memory.canLoad, free, mixes]) ?_) (ih same)
      rwa [Memory.seenBy_eq, Memory.pending, same.queues, write_all, same.mem]
    | enqueue y =>
      have k {f} : Same ⟨m.contents, m.buffer.set i (m.buffer.get i ++ [entry y]), f⟩
          ⟨s.contents, s.buffer.set i (s.buffer.get i ++ [y])⟩ :=
        same.mem ▸ same.set (by simp [same.queues])
      cases y <;> first | exact next (.store ..) (ih k) | exact next (.buffered _) (ih k)
    | rmw _ empty current =>
      exact next (.rmw .lock _ (drained empty) (same.mem ▸ current))
        (ih ⟨congrArg (Contents.write · _) same.mem, same.queues⟩)
    | mfence empty =>
      have none := Memory.drained_iff.1 (drained empty)
      obtain ⟨u, trace, last⟩ := ih (m := m.land i.isProcessor []) ⟨same.mem, same.queues⟩
      refine next (.buffered _)
        ⟨u, .silent (Memory.Internal.propagate (i := i) [] (.fence .mfence) []
        ((Table.get_set_self ..).trans (none ▸ rfl)) rfl) ?_, last⟩
      show Lts.Trace _ (Memory.mk _ ((m.buffer.set i _).set i []) _) _ _
      rw [Table.set_set, ← none, Table.set_get]
      exact trace
    | drain empty => exact next (.drain (drained empty)) (ih same)
    | lfence => exact next (.lfence free) (ih same)

end Ex86

theorem memoryIsEx86 : Theorems.MemoryIsEx86 := fun _ _ _ _ _ =>
  ⟨fun _ _ trace out => (Ex86.Rest.trace trace out).follows, fun _ _ mixes streams start trace =>
    (Ex86.covers mixes streams trace (Ex86.same_iff.2 start)).imp fun _ => .imp_right Ex86.same_iff.1⟩

end X86
