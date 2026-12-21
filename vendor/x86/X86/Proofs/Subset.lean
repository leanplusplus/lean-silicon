-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Reachable
public import X86.Theory.Theorems
public import X86.Proofs.Bare
public import X86.Proofs.Bytes

/-! `SubsetMonotone`. A machine with more instructions takes the same steps until the smaller one is
stuck. -/

@[expose] public section
namespace X86
open Decode Sem
variable {α β : Type}

/-- The first tree is the second with some subtrees replaced by `stuck`. -/
inductive Prog.Below : Prog α → Prog α → Prop
  | done (a) : Below (.ret a) (.ret a)
  | exit (x) : Below (.exit x) (.exit x)
  | stuck (gap u) : Below (.exit (.stuck gap)) u
  | ask (q) {j k : q.Ans → Prog α} (rest : ∀ a, Below (j a) (k a)) : Below (.ask q j) (.ask q k)

theorem Prog.Below.refl (t : Prog α) : t.Below t := by
  induction t with
  | ret => exact .done _
  | exit => exact .exit _
  | ask _ _ ih => exact .ask _ ih

theorem Prog.Below.bind {t u : Prog α} {f g : α → Prog β} (h : t.Below u)
    (next : ∀ a, (f a).Below (g a)) : (t.bind f).Below (u.bind g) := by
  induction h with
  | done => exact next _
  | exit => exact .exit _
  | stuck => exact .stuck ..
  | ask _ _ ih => exact .ask _ ih

def Sem.Below (x y : Sem α) : Prop := ∀ c r, (x c r).Below (y c r)

theorem Sem.Below.refl (x : Sem α) : x.Below x := fun _ _ => .refl _

theorem Sem.Below.bind {x y : Sem α} {f g : α → Sem β} (h : x.Below y)
    (next : ∀ a, (f a).Below (g a)) : (x >>= f).Below (y >>= g) :=
  fun c r => (h c r).bind fun z => next z.1 c z.2

theorem within_below {a b : Bool} (h : a = true → b = true) (m : Sem α) :
    (within a m).Below (within b m) := by
  cases a with
  | false => exact fun _ _ => .stuck ..
  | true => rw [h rfl]; exact .refl _

theorem when_below {x y : Sem Unit} (h : x.Below y) : ∀ b, (when b x).Below (when b y)
  | false => .refl _
  | true => h

theorem fetch_below {small large : List Byte → Option Instr → Bool}
    (sub : ∀ bytes i, small bytes i = true → large bytes i = true) (seen held p) :
    (fetch small seen held p).Below (fetch large seen held p) := by
  induction p generalizing seen held with
  | ret | invalid | tooLong => exact within_below (sub _ _) _
  | unmodelled => exact .refl _
  | mayReject _ _ ih =>
    exact .bind (.bind (.refl _) fun _ => when_below (within_below (sub _ _) _) _) fun _ => ih _ _
  | reserved _ _ ih =>
    exact .bind (.bind (.refl _) (when_below (within_below (sub _ _) _))) fun _ => ih _ _
  | next k ih =>
    rw [fetch, fetch]
    exact .bind (.refl _) fun | none => .refl _ | some _ => ih _ _ _

theorem cycleWith_below {small large : InstrSet} (run)
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (cycleWith run small).Below (cycleWith run large) :=
  .bind (.refl _) fun r => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
    .bind (fetch_below (sub r) _ _ _) fun _ => .refl _

theorem cycleWithin_below {small large : InstrSet}
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (cycleWithin small).Below (cycleWithin large) := cycleWith_below _ sub

theorem Sem.Below.ite {c : Prop} [Decidable c] {x y z w : Sem α} (a : x.Below y) (b : z.Below w) :
    (if c then x else z).Below (if c then y else w) := by
  split <;> assumption

theorem Prog.Below.supervise {t u : Prog Regs} (h : t.Below u) (during) :
    (Virt.supervise during t).Below (Virt.supervise during u) := by
  induction h generalizing during with
  | done | exit => exact .refl _
  | stuck => exact fun _ _ => .stuck ..
  | ask _ _ ih =>
    exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ => ih _ _

def Isa.Below (small large : Isa) : Prop := ∀ c r entry, (small c r entry).Below (large c r entry)

theorem isaWithin_below {small large : InstrSet}
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (isaWithin small).Below (isaWithin large) := by
  have cycle : (Virt.cycleWithin small).Below (Virt.cycleWithin large) :=
    .bind (.refl _) fun _ => cycleWith_below _ sub
  have fresh : (Virt.afresh (Virt.cycleWithin small)).Below _ := .bind (.refl _) fun _ =>
    .bind (.refl _) fun _ => .bind (fun _ _ => ((cycle ..).bind fun _ => .refl _).bind
      fun _ => .refl _) fun _ => .refl _
  have watch {s m m'} (h : Sem.Below m m') : (Virt.supervised s m).Below (Virt.supervised s m') :=
    .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
      ((h ..).bind fun _ => .refl _).supervise _
  have edge {m m'} (h : Sem.Below m m') : (Virt.boundary none m).Below (Virt.boundary none m') := by
    refine .bind (.refl _) fun r => ?_
    split
    · exact .ite (.refl _) <| .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
        .bind (.refl _) fun _ => .ite (.refl _) h
    · exact .bind (.refl _) fun _ => .ite (.refl _) <| .ite (.refl _) <| .ite (.refl _) <|
        .bind (.refl _) fun _ => h
    · exact h
  intro c r e
  cases e with
  | exception => exact .refl _
  | accepted e => cases e <;> exact .refl _
  | instruction =>
    unfold isaWithin
    split
    · exact (cycleWithin_below sub ..).bind fun _ => .refl _
    split
    · exact (Sem.Below.bind (.refl _) (fun _ => watch (edge fresh)) ..).bind fun _ => .refl _
    · exact (cycle ..).bind fun _ => .refl _

inductive Status.Below : Status → Status → Prop
  | refl (s) : Below s s
  | running {x} {t u : Prog Regs} (rest : t.Below u) : Below (.running x t) (.running x u)

theorem Status.Below.tree {s x u} (h : Below s (.running x u)) :
    ∃ t, s = .running x t ∧ t.Below u := by
  cases h with
  | refl => exact ⟨u, rfl, .refl u⟩
  | running h => exact ⟨_, rfl, h⟩

theorem Status.Below.idle {s u e} (h : Below s u) (a : u.accepts e = true) : s = u := by
  cases h
  · rfl
  · cases a

theorem Status.Below.asking {s u} (h : Below s u) (a : u.asking = false) : s.asking = false := by
  cases h with
  | refl => exact a
  | running b => cases b <;> first | rfl | cases a

namespace Processor
variable {small large : Isa} {p : Profile} {cpu : CpuModel} {ram : PAddr → Bool}
    {c c' d : Processor}

def Below (d c : Processor) : Prop := ∃ s, d = { c with status := s } ∧ s.Below c.status

theorem Below.refl (c : Processor) : c.Below c := ⟨_, rfl, .refl _⟩

def Live (c : Processor) : Prop := ∀ gap, c.outcome ≠ .stuck gap

theorem Live.tree {x gap} : ¬ Live { c with status := .running x (.exit (.stuck gap)) } :=
  fun h => h gap rfl

theorem Below.alike (h : d.Below c) (live : d.Live) : d.EqUpToRest c ∧ d.outcome = c.outcome := by
  obtain ⟨_, status, _, a, _⟩ := c
  obtain ⟨s, rfl, h⟩ := h
  cases h with
  | refl => exact ⟨.same, rfl⟩
  | running b =>
    cases b with
    | stuck => exact absurd live Live.tree
    | _ => exact ⟨.running rfl, rfl⟩

theorem Below.runnable (h : d.Below c) (live : d.Live) :
    d.status.runnable = c.status.runnable ∧ d.status.atRest = c.status.atRest := by
  obtain ⟨_, status, _, a, _⟩ := c
  obtain ⟨s, rfl, h⟩ := h
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | @running x _ _ b => cases b <;> cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd live Live.tree

theorem Answer.status {q a e} (h : Answer p cpu ram c q a e c') (s) :
    Answer p cpu ram { c with status := s } q a e { c' with status := s } := by
  cases h with
  | any h => exact .any h
  | choice h => exact .choice h
  | translate h => exact .translate h
  | translatePhysical h => exact .translatePhysical h
  | _ => constructor

theorem Step.below {e} (isas : small.Below large) (h : Step large p cpu ram c e c')
    (b : d.Below c) (live : d.Live) : ∃ d', Step small p cpu ram d e d' ∧ d'.Below c' := by
  obtain ⟨s, rfl, b⟩ := b
  cases h with
  | start h =>
    obtain rfl : s = .ready := by rw [h] at b; cases b; rfl
    exact ⟨_, .start rfl, _, rfl, .running (isas ..)⟩
  | answer h a =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | ask _ rest => exact ⟨_, .answer rfl (a.status _), _, rfl, .running (rest _)⟩
  | commit h =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | done => exact ⟨_, .commit rfl, .refl _⟩
  | stop h =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | exit => exact ⟨_, .stop rfl, .refl _⟩
  | resume h =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | exit => exact ⟨_, .resume rfl, .refl _⟩
  | wake h => rw [h] at b; cases b; exact ⟨_, .wake rfl, .refl _⟩
  | raise h =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | exit => exact ⟨_, .raise rfl, _, rfl, .running (isas ..)⟩
  | interrupt h a => cases b.idle h; exact ⟨_, .interrupt h a, _, rfl, .running (isas ..)⟩
  | receive => exact ⟨_, .receive, s, rfl, b⟩
  | lose x y => exact ⟨_, .lose x y, s, rfl, b⟩
  | walk h => exact ⟨_, .walk h, s, rfl, b⟩
  | setDirty h a g =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | ask => exact ⟨_, .setDirty rfl a g, _, rfl, b⟩
  | evict h => exact ⟨_, .evict h, s, rfl, b⟩
  | readAhead allowed h a =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | ask => exact ⟨_, .readAhead allowed rfl a, _, rfl, b⟩
  | answerEarly h held a =>
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    cases z with
    | stuck => exact absurd live Live.tree
    | ask _ rest => exact ⟨_, .answerEarly rfl held a, _, rfl, .running (rest _)⟩
  | prefetch h x => exact ⟨_, .prefetch h x, s, rfl, b⟩
  | lease h =>
    obtain ⟨_, status, _⟩ := c
    cases b with
    | refl => exact ⟨_, .lease h, .refl _⟩
    | running => cases (useLease_none rfl _).symm.trans h

end Processor

namespace Machine
variable {n : Nat} {small large : Isa} {cfg : Config n}
  {M : MemorySystem (Fin n) (Memory (Fin n))} {s s' t : X86Machine n}

def AllBelow (x y : Table (Fin n) Processor) : Prop := ∀ i, (x.get i).Below (y.get i)

def Below (t s : X86Machine n) : Prop := ∃ x, t =
    { s with processors := x } ∧ AllBelow x s.processors

theorem AllBelow.set {x y : Table (Fin n) Processor} {c d : Processor} (h : AllBelow x y)
    (b : d.Below c)
    (i) : AllBelow (x.set i d) (y.set i c) := fun j => by
  rw [Table.get_set', Table.get_set']
  split
  · exact b
  · exact h j

theorem Serve.cores {i e} (h : Serve cfg M s i e s') (x) :
    Serve cfg M { s with processors := x } i e { s' with processors := x } := by
  cases h with
  | alone h => exact .alone h
  | memory a h => exact .memory a h
  | platform h => exact .platform h
  | receive _ _ h x => exact .receive _ _ h x

theorem ShootdownOrdered.cores {i x y} (h : ShootdownOrdered cfg M s y i) :
    ShootdownOrdered cfg M { s with processors := x } y i := by
  cases h with
  | drained a => exact .drained a
  | skipped a => exact .skipped a

theorem Below.pulse (b : t.Below s) (i w) : Below (t.timerStep i w) (s.timerStep i w) := by
  obtain ⟨x, rfl, b⟩ := b
  have ⟨u, eq, h⟩ := b i
  simp only [Machine.timerStep, eq]
  exact ⟨_, rfl, b.set (by exact ⟨u, rfl, h⟩) i⟩

theorem Step.below {l} (isas : small.Below large) (h : Step large cfg M s l s')
    (b : t.Below s) (live : ∀ i, (t.processors.get i).Live) :
    ∃ t', Step small cfg M t l t' ∧ Below t' s' := by
  have pulse := b.pulse
  obtain ⟨x, rfl, b⟩ := b
  cases h with
  | @processor i _ _ _ h served =>
    have ⟨d, h, z⟩ := h.below isas (b i) (live i)
    exact ⟨_, .processor h (served.cores x), _, rfl, b.set z i⟩
  | memory h => exact ⟨_, .memory h, x, rfl, b⟩
  | device h => exact ⟨_, .device h, x, rfl, b⟩
  | deviceInterrupt => exact ⟨_, .deviceInterrupt, x, rfl, b⟩
  | tick => exact ⟨_, .tick, x, rfl, b⟩
  | timer => exact ⟨_, .timer, pulse _ _⟩
  | @shootdown before after y _ sent retired issuer target code =>
    have ⟨u, eq, h⟩ := b y.target
    refine
      ⟨_, .shootdown before after sent (eq ▸ h.asking retired) issuer.cores target.cores code, ?_⟩
    simp only [Machine.shootdown, eq]
    exact ⟨_, rfl, b.set (by exact ⟨u, rfl, h⟩) _⟩
  | @skipShootdown before after y sent allowed bystander issuer =>
    have ⟨_, eq, _⟩ := b y.target
    exact ⟨_, .skipShootdown before after sent (eq ▸ allowed) (eq ▸ bystander) issuer.cores,
      x, rfl, b⟩
  | @splitShootdown before after y sent allowed first issuer =>
    have ⟨u, eq, h⟩ := b y.target
    refine ⟨_, .splitShootdown before after sent allowed first issuer.cores, ?_⟩
    simp only [Machine.splitShootdown, eq]
    exact ⟨_, rfl, b.set (by exact ⟨u, rfl, h⟩) _⟩

end Machine

theorem Lts.Defined.live {n} {S : Lts (Label n) (X86Machine n)} {s} (safe : S.Defined s) (i) :
    (s.processors.get i).Live := safe s .start i

theorem Processor.EqUpToRest.ignores {c d : Processor} (h : d.EqUpToRest c) :
    d.ignores = c.ignores ∧ d.apic = c.apic := by
  cases h with
  | same => exact ⟨rfl, rfl⟩
  | running busy => exact ⟨funext fun m => by simp [Processor.ignores, busy, Status.accepts], rfl⟩

theorem Machine.Below.alike {n} {s t : X86Machine n} (b : t.Below s)
    (live : ∀ i, (t.processors.get i).Live) : t.EqUpToRest s := by
  obtain ⟨x, rfl, b⟩ := b
  have each i := (b i).alike (live i)
  have calm : quiescent { s with processors := x } = s.quiescent := by
    simp only [quiescent, Processor.ignoresTimer, fun i => (each i).1.ignores]
  exact ⟨fun i => (each i).1, rfl, rfl, by simp only [outcome, calm, fun i => (each i).2]⟩

theorem Processor.EqUpToRest.canTake {c d : Processor} (h : d.EqUpToRest c) : d.CanAccept =
    c.CanAccept := by
  cases h with
  | same => rfl
  | running busy => exact funext fun _ => propext ⟨(nomatch busy ▸ ·.1), (nomatch ·.1)⟩

theorem Processor.EqUpToRest.awaits {c d : Processor} (h : d.EqUpToRest c) : d.regs = c.regs ∧
    d.status.isWaiting = c.status.isWaiting ∧ d.wakeDue = c.wakeDue := by
  cases h with
  | same => exact ⟨rfl, rfl, rfl⟩
  | running busy => simp [Processor.wakeDue, Status.isWaiting, busy]

variable {n : Nat} {small large : Isa} {cfg : Config n} {interrupts : ApicMessage → Bool}

/-- The smaller machine, in state `d`, keeps up with the larger one in state `s`. -/
def Follows (S : Lts (Label n) (X86Machine n)) (d s : X86Machine n) : Prop :=
  d.Below s ∧ S.Defined d

theorem Follows.step {d s l t} (isas : small.Below large)
    (h : (machine large cfg).closed interrupts s l t)
    (f : Follows ((machine small cfg).closed interrupts) d s) :
    ∃ d', (machine small cfg).closed interrupts d l d' ∧
      Follows ((machine small cfg).closed interrupts) d' t :=
  let ⟨d', st, b⟩ := h.1.below isas f.1 f.2.live
  ⟨d', ⟨st, h.2⟩, b, fun u r => f.2 u (.head ⟨st, h.2⟩ r)⟩

theorem Fair.follow {S T : Lts (Label n) (X86Machine n)} {q : S.Run} {r : T.Run}
    (fair : Fair r.state r.label) (label : q.label = r.label)
    (f : ∀ t, Follows S (q.state t) (r.state t)) : Fair q.state q.label := by
  have alike t := (f t).1.alike (f t).2.live
  have runnable t i : ((q.state t).processors.get i).status.runnable =
      ((r.state t).processors.get i).status.runnable ∧
      ((q.state t).processors.get i).status.atRest = ((r.state t).processors.get i).status.atRest :=
    let ⟨_, e, b⟩ := (f t).1
    Processor.Below.runnable (e ▸ b i) ((f t).2.live i)
  cases fair
  constructor <;> simpa only [Often, Processor.Takes, label, runnable, Processor.MostUrgentIs,
    Processor.MostUrgent,
    fun t => (alike t).mem, fun t => (alike t).platform, MonitorTriggered,
    fun t i => ((alike t).processors i).canTake, fun t i => ((alike t).processors i).awaits]

theorem Isa.Below.follow (isas : small.Below large)
    (r : ((machine large cfg).closed interrupts).Run)
    (safe : ((machine small cfg).closed interrupts).Defined (r.state 0)) :
    ∃ q : ((machine small cfg).closed interrupts).Run, q.state 0 = r.state 0 ∧
      q.label = r.label ∧ (∀ t, (q.state t).EqUpToRest (r.state t)) ∧
      (Fair r.state r.label → Fair q.state q.label) := by
  let At t := { d // Follows ((machine small cfg).closed interrupts) d (r.state t) }
  have next t (d : At t) := d.2.step isas (r.step t)
  let state : ∀ t, At t := Nat.rec ⟨_, ⟨_, rfl, fun _ => .refl _⟩, safe⟩
    fun t d => ⟨_, (next t d).choose_spec.2⟩
  exact ⟨⟨fun t => (state t).1, r.label, fun t => (next t (state t)).choose_spec.1⟩, rfl, rfl,
    fun t => (state t).2.1.alike (state t).2.2.live, (·.follow rfl fun t => (state t).2)⟩

theorem subsetMonotone : Theorems.SubsetMonotone :=
  fun _ _ _ _ _ r sub safe => (isaWithin_below sub).follow r safe

end X86
