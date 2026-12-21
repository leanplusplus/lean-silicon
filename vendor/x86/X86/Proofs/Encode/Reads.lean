-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Select
public import X86.Proofs.Encode.Slots

/-! What each reader finds in the bytes of a form. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {sz : Size}

def Parses (d : Dialect) (h : Head) (t : TupleType) (size : Size16Up) (rest : List Byte)
    (A : ModrmAddress) : Prop :=
  ∀ o u bs, run (addressParser size) ⟨d, h, t, o, u⟩ (rest ++ bs) = some ((A, ⟨d, h, t, o, u⟩), bs)

/-- A valid form, with its ModRM byte and what follows. -/
structure Ctx (f : Form) where
  d : Dialect
  m : Byte
  rest : List Byte
  found : Option ModrmAddress
  valid : f.valid d
  digit : m.field 3 3 = f.reg.number % 8
  recorded : f.rm.bare = false → ∀ x, f.operands.recorded = some x →
    (f.head d).opcode.zext 3 ++ m = x
  notMem : f.rm.isMemory = false → m.field 6 2 = 3 ∧
    m.field 0 3 = f.rm.register.number % 8 ∧ rest = [] ∧ found = none
  notReg : f.rm.isMemory → m.field 6 2 ≠ 3
  mem : ∀ origin disp sib, f.rm = .mem origin disp sib →
    let size := f.operands.addressSize.getD d.mode.codeSize
    (size ≠ .b16 → sib → m.field 0 3 = 4) ∧ ∃ A, found = some A ∧
      originOf (f.head d).x4 A = origin ∧ A.base = baseOf origin ∧ A.disp = disp ∧
      Parses d { f.head d with modrm := some m } f.variant.tuple size rest A
  vsib : ∀ base index scale disp, f.rm = .vsib base index scale disp → m.field 0 3 = 4 ∧
    found = some ⟨false, base, some (index % 16), scale, disp⟩ ∧
    Parses d { f.head d with modrm := some m } f.variant.tuple .b32 rest
      ⟨false, base, some (index % 16), scale, disp⟩

inductive Phase | start | modrm | address
  deriving DecidableEq

structure Pos where
  phase : Phase
  used : List PrefixField
  imm : List Byte

def Pos.sawModrm (p : Pos) : Pos :=
  { p with phase := if p.phase = .address then .address else .modrm }
def Pos.sawRm (p : Pos) : Pos := { p with phase := .address }
def Pos.use (p : Pos) (g : PrefixField) : Pos := { p with used := g :: p.used }
def Pos.uses (p : Pos) (g : PrefixField) : Bool :=
  p.used.contains g || p.phase == .address && g == .x4

variable {f : Form} {c : Ctx f} {p q r : Pos}

abbrev Ctx.h (c : Ctx f) : Head := f.head c.d

def Ctx.stateWith (c : Ctx f) (t : TupleType) (p : Pos) : DecodeState :=
  ⟨c.d, { c.h with modrm := if p.phase = .start then none else some c.m }, t,
    if p.phase = .address then c.found else none, c.h.setFields.filter (!p.uses ·)⟩

abbrev Ctx.state (c : Ctx f) : Pos → DecodeState := c.stateWith f.variant.tuple

def Ctx.bytes (c : Ctx f) (p : Pos) : List Byte :=
  byteIf (p.phase == .start && !f.rm.bare) c.m ++
    (if p.phase = .address then [] else c.rest) ++ p.imm

def Reads (c : Ctx f) (m : DecodeM α) (p : Pos) (a : α) (q : Pos) : Prop :=
  run m (c.state p) (c.bytes p) = some ((a, c.state q), c.bytes q)

theorem modrm_any {t} (e : f.rm.bare = false) : run modrm (c.stateWith t p) (c.bytes p) =
    some ((c.m, c.stateWith t p.sawModrm), c.bytes p.sawModrm) := by
  obtain ⟨ph, u, i⟩ := p
  cases ph <;> simp [modrm, Ctx.stateWith, Ctx.bytes, Pos.sawModrm, run_bind, run_head, run_pure,
    byteIf, e, run_parse, Parser.feed_byte, changeHead, run_change, Pos.uses] <;> rfl

namespace Reads

theorem bind {m : DecodeM α} {k : α → DecodeM β} {a b} (x : Reads c m p a q)
    (y : Reads c (k a) q b r) :
    Reads c (m >>= k) p b r := by simp only [Reads] at *; simp [run_bind, x, y]
theorem pure {a : α} : Reads c (Pure.pure a) p a p := run_pure a
theorem map {m : DecodeM α} {g : α → β} {a} (x : Reads c m p a q) :
    Reads c (do return g (← m)) p (g a) q := x.bind pure
theorem to {m : DecodeM α} {a b} (x : Reads c m p a q) (e : a = b) : Reads c m p b q := e ▸ x
theorem head : Reads c DecodeM.head p (c.state p).head p := run_head
theorem state : Reads c DecodeM.state p (c.state p) p := run_state
theorem long : Reads c in64BitMode p c.d.is64Bit p := run_long
theorem dialect : Reads c DecodeM.dialect p c.d p := run_dialect
theorem require {b} (e : b = true) : Reads c (DecodeM.require b) p () p := e ▸ pure
theorem yes {b : Bool} {x y : DecodeM α} {a} (e : b = true) (h : Reads c x p a q) :
    Reads c (if b then x else y) p a q := by simp [e, h]
theorem no {b : Bool} {x y : DecodeM α} {a} (e : b = false) (h : Reads c y p a q) :
    Reads c (if b then x else y) p a q := by simp [e, h]
theorem modrm (e : f.rm.bare = false) : Reads c DecodeM.modrm p c.m p.sawModrm :=
  modrm_any e

theorem consume {g} : Reads c (DecodeM.consume g) p () (p.use g) := by
  simp only [Reads, DecodeM.consume, run_change, Ctx.state, Ctx.stateWith, List.filter_filter]
  have : (fun a => a != g && !p.uses a) = fun a => !(p.use g).uses a := by
    funext x; simp [Pos.uses, Pos.use, bne, Bool.and_assoc]; rfl
  rw [this]; rfl

/-- A field that is clear counts as used. -/
theorem skip {m : DecodeM α} {a g} (x : Reads c m p a q) (e : g ∉ c.h.setFields) :
    Reads c m p a (q.use g) := by
  have : c.state (q.use g) = c.state q := by
    simp only [Ctx.state, Ctx.stateWith, Pos.use]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have : x ≠ g := fun h => e (h ▸ hx)
    simp [Pos.uses, this]
  rw [Reads, this]; exact x

end Reads

/-- The constant comes next. -/
abbrev Ready (f : Form) (p : Pos) : Prop := (p.phase == .address || f.rm.bare) = true

theorem ready (e : Ready f p) : c.bytes p = p.imm := by
  simp only [Ready, Bool.or_eq_true, beq_iff_eq] at e
  rcases e with e | e
  · simp [Ctx.bytes, e, byteIf]
  · simp [Ctx.bytes, e, byteIf, c.notMem (by simp_all [RmField.bare])]

/-- Only the size decides 66 and W. -/
def plainSize (map : Nat) (v : Variant) : Bool :=
  (v.encoding == .legacy || map == 4) && prefixIn v.conditions != .p66 && !v.conditions.any setsW

def longOnly (v : Variant) : Bool := v.conditions.contains .only64 && !v.conditions.any setsW

def setBy (o : Operands) : PrefixField → Bool
  | .lock => o.lock
  | .x4 => false
  | .vvvv => o.vvvv.isSome
  | .v4 => o.vvvv.isSome || o.rm.any (·.vectorIndex.isSome)
  | .aaa => o.mask.isSome
  | .z => o.zeroing
  | .evexB => o.broadcast || o.rounding.isSome
  | .nd => o.nd

theorem form_base : f.rm.base = f.operands.rm.bind (·.base) := by
  unfold Form.rm
  cases f.operands.rm; rotate_left; · rfl
  cases e : f.variant.conditions.findSome? rmBits; · rfl
  obtain ⟨x, -, e⟩ := List.exists_of_findSome?_eq_some e
  cases x <;> cases e <;> rfl

/-- The form holds `o` in the fields of `T`, and suits the marks. -/
structure Carries (c : Ctx f) (T : Slots) (o : Operands) : Prop where
  same : fields T f.operands = fields T o
  needs : ∀ n ∈ o.needs, f.grants c.d n
  modrm : T.contains .modrm → f.rm.bare = false
  size : T.contains .size → plainSize (mapOf f.opcodeKey) f.variant
  low : f.opcode % align T = 0
  rep : T.contains .rep → f.variant.encoding = .legacy
  noLength : T.contains .noLength → f.lengthBits = 0#2
  vsib : T.contains .vsib → f.operands.vvvv = none ∨ f.variant.encoding ≠ .evex
  long : T.contains .long → longOnly f.variant
  seg : o.seg.isSome → f.rm.base = o.rm.bind (·.base)

structure Passes (T : Slots) (o : Operands) (p q : Pos) (rest : List Byte) : Prop where
  imm : q.imm = rest
  uses : ∀ g, (p.uses g || setBy o g) → q.uses g
  phase : (p.phase == .address || T.contains .operand) → q.phase = .address

/-- In a form that holds `o`, the reader finds a value of which `P` holds. -/
def Finds (T : Slots) (m : DecodeM α) (P : α → Prop) (o : Operands) : Prop :=
  ∀ f (c : Ctx f) p rest,
    Carries c T o → (T.contains .immFirst → Ready f p) → p.imm = o.imm ++ rest →
    ∃ a q, P a ∧ Reads c m p a q ∧ Passes T o p q rest

structure Puts (T : Slots) (m : DecodeM α) (a : α) (o : Operands) : Prop where
  only : Only T o
  finds : Finds T m (· = a) o

/-- What a processor sees that ignores rounding control or byte 66. -/
def relax (o : Operands) : Operands :=
  { o with rounding := none, size := none, length := o.length.map fun _ => .v128 }

structure Twin (T : Slots) (m : DecodeM α) (o : Operands) : Prop where
  only : Only T (relax o)
  finds : Finds T m (fun _ => True) (relax o)

variable {T U : Slots} {m x y z : DecodeM α} {a : α} {o o' : Operands}

theorem granted (l : Only T o) (n : ∀ n ∈ o.needs, f.grants c.d n) : marked T o := by
  refine (Bool.or_eq_true_iff.1 l.marked).resolve_left fun e => ?_
  obtain ⟨x, m, e⟩ := List.any_eq_true.1 e
  have := n x m
  cases x <;> first | cases e; done | cases this

theorem no_base (l : Only T o) (n : marked T o) (e : T.contains .seg = false) :
    o.rm.bind (·.base) = none := by
  have : T.contains .memory = false :=
    Bool.eq_false_iff.2 fun k => nomatch e.symm.trans (formed_at l.formed k)
  simp only [marked, this, Bool.and_eq_true] at n
  have := n.1.1.1.1.1.1.2
  revert this
  rcases o.rm with _ | _ | _ | _ | _ <;> first | exact fun _ => rfl | nofun

theorem Carries.less (h : Carries c U o') (k : ∀ s, s ∉ [.immFirst, .notReg, .vexOnly] →
    T.contains s → U.contains s) (e : fields T o' = fields T o) (n : ∀ n ∈ o.needs, n ∈ o'.needs)
    (a : align T = 1 ∨ align U = align T)
    (s : o.seg.isSome → o'.seg.isSome ∧ o'.rm.bind (·.base) = o.rm.bind (·.base)) : Carries c T o :=
  ⟨(fields_less (fun s m => k s (by revert s; decide)) h.same).trans e, fun x m =>
    h.needs x (n x m),
    (h.modrm <| k _ (by decide) ·), (h.size <| k _ (by decide) ·),
    a.elim (· ▸ Nat.mod_one _) (· ▸ h.low), (h.rep <| k _ (by decide) ·),
    (h.noLength <| k _ (by decide) ·), (h.vsib <| k _ (by decide) ·), (h.long <| k _ (by decide) ·),
    fun e => (h.seg (s e).1).trans (s e).2⟩

theorem Carries.split (h : Carries c (seq T U) (o.merge o')) (l : Only T o) (l' : Only U o')
    (ok : apart T U) : Carries c T o ∧ Carries c U o' := by
  have a := align_seq l.formed l'.formed ok
  have b := no_base l (granted l fun n m => h.needs n (List.mem_append_left _ m))
  have b' := no_base l' (granted l' fun n m => h.needs n (List.mem_append_right _ m))
  have s := (apart_at ok .seg).imp (fun e => And.intro (l.clear (·.seg) none rfl e) (b e))
    fun e => And.intro (l'.clear (·.seg) none rfl e) (b' e)
  have r := l.one_rm l' ok
  refine ⟨h.less (fun _ n => seq_left (by rintro rfl; simp at n))
      (fields_merge l' fun s m e => (apart_at ok s m).resolve_left (by simp only [e]; nofun)).1
      (fun _ => List.mem_append_left _) (a.imp (·.1) (·.2)) ?_,
    h.less (fun _ n => seq_right (by rintro rfl; simp at n))
      (fields_merge l fun s m e => (apart_at ok s m).resolve_right (by simp only [e]; nofun)).2
      (fun _ => List.mem_append_right _) (a.symm.imp (·.1) (·.2)) ?_⟩ <;>
    rcases s with s | s <;> rcases r with r | r <;> simp_all [Operands.merge]

theorem setBy_merge {g} (e : setBy (o.merge o') g) : setBy o g || setBy o' g := by
  cases g <;> cases r : o.rm <;> simp_all [setBy, Operands.merge] <;> grind

theorem Finds.bind {k : α → DecodeM β} {P Q} (h : Finds T m P o) (r : ∀ a, P a → Finds U (k a) Q o')
    (l : Only T o) (l' : Only U o') (ok : apart T U) :
    Finds (seq T U) (m >>= k) Q (o.merge o') := by
  intro f c p rest car ready i
  obtain ⟨x, y⟩ := car.split l l' ok
  rw [first_seq] at ready
  obtain ⟨a, q, pa, ra, i, u, ph⟩ := h f c p _ x (by grind) (i.trans (List.append_assoc ..))
  obtain ⟨b, r, qb, rb, j, v, ph'⟩ := r a pa f c q rest y (by grind) i
  refine ⟨b, r, qb, ra.bind rb, j, fun g e => v g ?_, ?_⟩
  · have := u g; have := @setBy_merge o o' g; grind
  · rw [in_seq (s := .operand) nofun]; grind

theorem Finds.widen {e P} (h : Finds T m P o) (k : widens e T U) : Finds U m P o := by
  intro f c p rest car ready i
  obtain ⟨a, q, pa, ra, i, u, ph⟩ := h f c p rest
    (car.less (fun _ n => widens_more k (by rintro rfl; simp at n) (by rintro rfl; simp at n)) rfl
      (fun _ => id) (.inr (widens_low k).2) fun e => ⟨e, rfl⟩)
    (fun e => ready (widens_more k nofun nofun e)) i
  refine ⟨a, q, pa, ra, i, u, fun e => ph ?_⟩
  simp only [widens, Bool.and_eq_true, List.all_cons] at k
  have := k.1.1.2.1
  grind

theorem Finds.pure {P} (e : P a) : Finds [] (Pure.pure a) P blank := fun _ _ p _ _ _ i =>
  ⟨a, p, e, .pure, i, fun g e => by cases g <;> simpa [setBy, blank] using e, by simp⟩

theorem Finds.map {g : α → β} {P} (h : Finds T m (fun a => P (g a)) o) :
    Finds T (do return g (← m)) P o := fun f c p r x y z =>
  let ⟨a, q, e, k, s⟩ := h f c p r x y z; ⟨g a, q, e, k.map, s⟩

theorem Finds.mono {P Q : α → Prop} (h : Finds T m P o) (k : ∀ a, P a → Q a) : Finds T m Q o :=
  fun f c p r x y z => let ⟨a, q, e, s⟩ := h f c p r x y z; ⟨a, q, k a e, s⟩

theorem needing_merge {n} : (needing n).merge o = { o with needs := n :: o.needs } := by
  simp [Operands.merge, needing, blank]

theorem Only.need {n} (l : Only T o) (k : Need.steady T n) : Only T ((needing n).merge o) := by
  rw [needing_merge]
  refine ⟨l.1, congrArg (fun x => { x with needs := n :: o.needs }) l.2, ?_⟩
  have := l.3
  simp only [Encode.marked, List.any_cons, List.all_cons, k] at *
  grind

/-- `m` acts as `x` if the need is granted. -/
theorem Finds.need {n P} (h : Finds T x P o)
    (k : ∀ f (c : Ctx f) p a q, f.grants c.d n → Reads c x p a q → Reads c m p a q) :
    Finds T m P ((needing n).merge o) := by
  rw [needing_merge]
  intro f c p rest car ready i
  obtain ⟨a, q, pa, ra, i, u, ph⟩ := h f c p rest
    { car with needs := fun n m => car.needs n (.tail _ m) } ready i
  exact ⟨a, q, pa, k f c p a q (car.needs n (.head _)) ra, i, u, ph⟩

namespace Puts

theorem pure {b} (e : a = b) : Puts [] (Pure.pure a) b blank := ⟨.blank, .pure e⟩

theorem bind {k : α → DecodeM β} {b} (h : Puts T m a o) (r : Puts U (k a) b o') (ok : apart T U) :
    Puts (seq T U) (m >>= k) b (o.merge o') :=
  ⟨h.only.both r.only ok, h.finds.bind (fun _ e => e ▸ r.finds) h.only r.only ok⟩

/-- A reader for which nothing is written. -/
theorem skip {k : α → DecodeM β} {b} (h : Puts T m a blank) (r : Puts U (k a) b o)
    (ok : apart T U) : Puts (seq T U) (m >>= k) b o := blank_merge (a := o) ▸ h.bind r ok

theorem map {g : α → β} (h : Puts T m a o) : Puts T (do return g (← m)) (g a) o :=
  ⟨h.only, .map (h.finds.mono fun _ => congrArg g)⟩

theorem to {b} (h : Puts T m a o) (e : a = b) : Puts T m b o := e ▸ h

/-- A reader that ends the line. -/
theorem last (h : Puts T m a o) : Puts T m a (o.merge blank) := merge_blank.symm ▸ h

theorem widen (h : Puts T m a o) (k : widens none T U) : Puts U m a o :=
  ⟨h.only.widen k nofun, h.finds.widen k⟩

theorem impossible (k : wellFormed T) : Puts T m a impossible :=
  ⟨.impossible k, fun _ _ _ _ car => nomatch car.needs _ (.head _)⟩

/-- A part that no reader reads. -/
theorem need {n} (h : Puts T m a o) (k : Need.steady T n) : Puts T m a ((needing n).merge o) :=
  ⟨h.only.need k, h.finds.need fun _ _ _ _ _ _ => id⟩

end Puts

theorem Twin.pure : Twin [] (Pure.pure a) blank := ⟨.blank, .pure trivial⟩

theorem relax_merge : relax (o.merge o') = (relax o).merge (relax o') := by
  simp only [relax, Operands.merge]
  cases o.length <;> rfl

theorem Twin.bind {k : α → DecodeM β} (h : Twin T m o) (r : ∀ a, Twin U (k a) o') (a : α)
    (ok : apart T U) : Twin (seq T U) (m >>= k) (o.merge o') :=
  ⟨relax_merge ▸ h.only.both (r a).only ok,
    relax_merge ▸ h.finds.bind (fun a _ => (r a).finds) h.only (r a).only ok⟩

theorem Twin.map {g : α → β} (h : Twin T m o) : Twin T (do return g (← m)) o :=
  ⟨h.only, .map h.finds⟩

theorem Twin.last (h : Twin T m o) : Twin T m (o.merge blank) := merge_blank.symm ▸ h

theorem Twin.other (h : Puts T m a (relax o)) : Twin T m o :=
  ⟨h.only, h.finds.mono fun _ _ => trivial⟩

theorem Twin.same (h : Puts T m a o)
    (k : !T.contains .rounding && !T.contains .size && !T.contains .length) : Twin T m o := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
  refine .other (a := a) ?_
  have e := h.only.clear (·.length) none rfl k.2
  rwa [relax, ← h.only.clear (·.rounding) none rfl k.1.1, ← h.only.clear (·.size) none rfl k.1.2,
    (congrArg (Option.map _) e).trans e.symm]

end X86.Encode
