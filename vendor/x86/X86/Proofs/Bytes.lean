-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory
public import X86.Proofs.Basics

/-! What a byte of memory holds after a sequence of writes. -/

@[expose] public section
namespace X86
variable {π : Type} {p : Profile}

theorem Policy.admits_pick (x : Policy) (wish : Bool) : x.admits (x.pick wish) = true := by
  cases x <;> cases wish <;> rfl

theorem written_cons (a b x) (bytes : Bytes) :
    byteAfter a b (x :: bytes) = byteAfter a (if a = x.1 then x.2 else b) bytes := by
  simp [byteAfter]

theorem Contents.write_cons (t : Contents) (x) (bytes : Bytes) :
    t.write (x :: bytes) = Contents.write (t.set x.1 x.2) bytes := rfl

theorem Contents.get_write (t : Contents) (bytes a) :
    (t.write bytes).get a = byteAfter a (t.get a) bytes := by
  induction bytes generalizing t with
  | nil => rfl
  | cons x bytes ih => rw [write_cons, ih, Table.get_set', written_cons]

theorem Contents.holds_iff {t : Contents} {bytes : Bytes} :
    t.holds bytes = true ↔ ∀ x ∈ bytes, t.get x.1 = x.2 := by simp [holds]

theorem written_outside {bytes : Bytes} {a b} (h : a ∉ bytes.loc) : byteAfter a b bytes = b := by
  induction bytes generalizing b with
  | nil => rfl
  | cons x bytes ih => simp_all [written_cons, Bytes.loc]

theorem Memory.drained_iff {m : Memory π} {i} : m.drained i = true ↔ m.buffer.get i = [] :=
  List.isEmpty_iff

theorem Memory.seenBy_eq (m : Memory π) (i) :
    m.view i = (m.pending i).foldl Contents.write m.contents :=
  Table.ext _ _ fun a => List.foldl_hom (fun t : Contents => t.get a) fun t bytes =>
    (t.get_write bytes a).symm

theorem Memory.seenBy_drained {m : Memory π} {i} (h : m.drained i = true) :
    m.view i = m.contents := by simp [seenBy_eq, pending, drained_iff.1 h]

theorem Loc.place_loc {w : Nat} (loc : Loc) (v : Bits w) : (loc.place v).loc = loc := by
  simp [place, Bytes.loc, Function.comp_def]

theorem Loc.oldBytes_change {w : Nat} (loc : Loc) (old new : Bits w) :
    oldBytes (loc.change old new) = loc.place old := by simp [oldBytes, change, place]

theorem Loc.newBytes_change {w : Nat} (loc : Loc) (old new : Bits w) :
    newBytes (loc.change old new) = loc.place new := by simp [newBytes, change, place]

theorem Bits.toNat_lane {w : Nat} (v : Bits w) (i : Nat) :
    (v.lane 8 i).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  simp [lane, slice, zext, Nat.shiftRight_eq_div_pow]

theorem digits_iff (f : PAddr → Byte) (x : Nat) (loc : Loc) (k : Nat) :
    (∀ y ∈ loc.zipIdx k, (f y.1).toNat = x / 2 ^ (8 * y.2) % 256) ↔
      x / 2 ^ (8 * k) % 2 ^ (8 * loc.length) =
        (loc.map f).foldr (fun b v => b.toNat + 2 ^ 8 * v) 0 := by
  induction loc generalizing k with
  | nil => simp [Nat.mod_one]
  | cons a loc ih =>
    have := (f a).isLt
    have e (k : Nat) : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := Nat.pow_add 2 (8 * k) 8
    rw [List.zipIdx_cons, List.forall_mem_cons, ih, List.length_cons, e, e, Nat.mul_comm _ 256,
      Nat.mul_comm _ 256, Nat.mod_mul, Nat.mul_comm 256 (2 ^ (8 * k)), ← Nat.div_div_eq_div_mul]
    simp only [List.map_cons, List.foldr_cons, Bits.toNat]
    omega

theorem value_lt (bs : List Byte) :
    bs.foldr (fun b v => b.toNat + 2 ^ 8 * v) 0 < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => exact Nat.one_pos
  | cons b bs ih =>
    have := b.isLt
    have e : 2 ^ (8 * (bs.length + 1)) = 2 ^ (8 * bs.length) * 256 := Nat.pow_add 2 _ 8
    simp only [List.foldr_cons, List.length_cons, e, Bits.toNat] at ih ⊢
    omega

theorem Contents.holds_place {t : Contents} {loc : Loc} {w : Nat} (hw : w = 8 * loc.length)
    {v : Bits w} : t.holds (loc.place v) = true ↔ v = t.read w loc := by
  subst hw
  have lt := value_lt (loc.map t.get)
  have := digits_iff t.get v.toNat loc 0
  rw [List.length_map] at lt
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt v.isLt] at this
  rw [read, Bits.ofBytes, Bits.ofList, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
    ← this, holds_iff, Loc.place, List.forall_mem_map]
  simp only [BitVec.toNat_eq, Bits.toNat_lane]

theorem Contents.holds_write (t : Contents) {bytes : Bytes} (d : bytes.loc.Nodup) :
    (t.write bytes).holds bytes = true := by
  induction bytes generalizing t with
  | nil => rfl
  | cons x bytes ih =>
    have ⟨a, b⟩ := List.nodup_cons.1 d
    refine holds_iff.2 (List.forall_mem_cons.2 ⟨?_, holds_iff.1 (ih _ b)⟩)
    rw [get_write, written_cons, if_pos rfl, written_outside a]

theorem Contents.read_write_place (t : Contents) {loc : Loc} {w : Nat} (hw : w = 8 * loc.length)
    (d : loc.Nodup) (v : Bits w) : (t.write (loc.place v)).read w loc = v :=
  ((holds_place hw).1 (t.holds_write ((loc.place_loc v).symm ▸ d))).symm

theorem Contents.read_congr {t u : Contents} {loc : Loc} (w : Nat)
    (h : ∀ a ∈ loc, t.get a = u.get a) : t.read w loc = u.read w loc := by
  rw [read, List.map_congr_left h, read]

theorem Memory.stale_nil {m : Memory π} {i a}
    (h : ∀ c ∈ m.prefetched.get i, c.addr = a → c.val = (m.view i).get a) : m.stale i a = [] := by
  cases e : m.stale i a with
  | nil => rfl
  | cons c _ =>
    have ⟨held, differs⟩ := List.mem_filter.1 (show c ∈ m.stale i a from e ▸ .head _)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at differs
    exact absurd (h c held differs.1) differs.2

theorem Memory.settled {m : Memory π} {i} {loc : Loc}
    (free : ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) : m.unsettled i loc = false := by
  simpa [unsettled, overlap] using fun e held _ a inside => free a inside e held

theorem Memory.fetched_fresh {m : Memory π} {i} {loc : Loc} (h : ∀ a ∈ loc, m.stale i a = []) :
    m.fetched i loc = some (loc.map (m.view i).get) := by
  rw [fetched, List.flatMap_eq_nil_iff.2 h]; rfl

theorem Memory.setPrefetched_self [DecidableEq π] (m : Memory π) (i) :
    m.setPrefetched i (m.prefetched.get i) = m := by
  rw [setPrefetched, Table.set_get]

/-- A fetch only drops copies. -/
theorem Memory.Serve.fetch_kept [DecidableEq π] {m m' : Memory π} {i b} {loc : Loc}
    (served : m.Serve p i (.fetch loc b) m') :
    ∃ kept, kept.Sublist (m.prefetched.get i) ∧ m' = m.setPrefetched i kept := by
  cases served with
  | fetch => exact ⟨_, List.filter_sublist, rfl⟩
  | fetchEarly newer x _ _ held =>
    exact ⟨_, held ▸ (List.filter_sublist.cons x).append_left newer, rfl⟩
  | fetchKeeping | fetchPatched | fetchRewritten | fetchUnsettled =>
    exact ⟨_, .refl _, (setPrefetched_self ..).symm⟩

theorem Memory.Serve.fetch_fresh [DecidableEq π] {m m' : Memory π} {i b} {loc : Loc}
    (served : m.Serve p i (.fetch loc b) m')
    (h : ∀ c ∈ m.prefetched.get i, ∀ y ∈ c.bytes, y.1 ∈ loc → y.2 = (m.view i).get y.1)
    (free : ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) :
    b = some (loc.map (m.view i).get) ∧
      ∃ kept, kept.Sublist (m.prefetched.get i) ∧ m' = m.setPrefetched i kept := by
  refine ⟨?_, served.fetch_kept⟩
  have fresh : ∀ a ∈ loc, m.stale i a = [] := fun a x =>
    stale_nil fun c held e => e ▸ h c held _ (.head _) (e ▸ x)
  cases served with
  | fetch | fetchKeeping => exact fetched_fresh fresh
  | fetchEarly _ x _ bytes held _ first =>
    rw [Bytes.loc, List.map_map]
    exact congrArg some (List.map_congr_left fun y hy => h x (by simp [held]) y
      (List.mem_of_mem_take (first ▸ hy)) (List.mem_map_of_mem hy))
  | fetchPatched _ _ kept | fetchRewritten _ _ kept =>
    rw [List.flatMap_eq_nil_iff.2 fresh] at kept; cases kept
  | fetchUnsettled _ _ kept =>
    rw [List.flatMap_eq_nil_iff.2 fresh, settled free] at kept; cases kept

theorem Prefetched.miss_nil (x : Prefetched) : x.miss [] = x := by simp [miss]

/-- The addresses whose value `bytes` change. -/
abbrev Memory.changedBy (m : Memory π) (bytes : Bytes) : Loc :=
  Bytes.loc (bytes.filter fun y => y.2 != m.contents.get y.1)

theorem Memory.get_missing (m : Memory π) (bytes a) :
    (m.markMissed bytes).get a = (m.prefetched.get a).map (·.miss (m.changedBy bytes)) := rfl

theorem Memory.land_contents (m : Memory π) (b bytes) :
    (m.land b bytes).contents = m.contents.write bytes := rfl

theorem Memory.land_buffer (m : Memory π) (b bytes) : (m.land b bytes).buffer = m.buffer := rfl

theorem Memory.land_true (m : Memory π) (bytes) : m.land true bytes = m.overwrite bytes := rfl

theorem Memory.land_view (m : Memory π) (b bytes i) :
    (m.land b bytes).view i = (m.overwrite bytes).view i := rfl

/-- A write that lands changes only the `missed` flags of copies. -/
theorem Memory.land_prefetched (m : Memory π) (b bytes a) :
    (m.land b bytes).prefetched.get a =
      (m.prefetched.get a).map (·.miss (if b then [] else m.changedBy bytes)) := by
  cases b <;> simp [land, get_missing, Prefetched.miss_nil]

theorem written_inside {bytes : Bytes} {a} (h : a ∈ bytes.loc) (b c) :
    byteAfter a b bytes = byteAfter a c bytes := by
  induction bytes generalizing b c with
  | nil => cases h
  | cons x bytes ih =>
    by_cases e : a = x.1
    · simp [written_cons, e]
    · exact ih ((List.mem_cons.1 h).resolve_left e) _ _

theorem written_written (bytes : Bytes) (a b) :
    byteAfter a (byteAfter a b bytes) bytes = byteAfter a b bytes := by
  by_cases h : a ∈ bytes.loc
  · exact written_inside h _ _
  · exact written_outside h

theorem foldl_outside {q : List Bytes} {a b} (h : ∀ x ∈ q, a ∉ x.loc) :
    q.foldl (byteAfter a) b = b := by
  induction q generalizing b with
  | nil => rfl
  | cons x q ih => simp_all [written_outside]

theorem overlap_eq_false {l m : Loc} : overlap l m = false ↔ ∀ a ∈ l, a ∉ m := by simp [overlap]

theorem BufferEntry.passes_apart {e o : BufferEntry} (h : e.passes p o = true) :
    ∀ a ∈ e.bytes.loc, a ∉ o.bytes.loc := by
  simp only [passes, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact overlap_eq_false.1 h.2

theorem foldl_passes {older : List BufferEntry} {e : BufferEntry}
    (h : older.all (e.passes p) = true) (a b) :
    (older.map BufferEntry.bytes).foldl (byteAfter a) (byteAfter a b e.bytes) =
      byteAfter a ((older.map BufferEntry.bytes).foldl (byteAfter a) b) e.bytes := by
  by_cases m : a ∈ e.bytes.loc
  · have : ∀ x ∈ older.map BufferEntry.bytes, a ∉ x.loc :=
      List.forall_mem_map.2 fun o ho => BufferEntry.passes_apart (List.all_eq_true.1 h o ho) a m
    rw [foldl_outside this, foldl_outside this]
  · rw [written_outside m, written_outside m]

theorem Memory.get_seenBy (m : Memory π) (i a) :
    (m.view i).get a =
        ((m.buffer.get i).map BufferEntry.bytes).foldl (byteAfter a) (m.contents.get a) :=
  rfl

theorem Memory.codeView_free {m : Memory π} {i a} (free : ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc) :
    (m.codeView i).get a = (m.view i).get a :=
  (foldl_outside (List.forall_mem_map.2 fun e held => free e (List.mem_filter.1 held).1)).trans
    (foldl_outside (List.forall_mem_map.2 free)).symm

theorem Memory.Internal.seenBy [DecidableEq π] {m m' : Memory π} {i} (h : m.Internal p i m') :
    m'.view i = m.view i := by
  refine Table.ext _ _ fun a => ?_
  cases h with
  | propagate _ _ _ q r =>
    simp only [get_seenBy, q, setBuffer, land, overwrite, Table.get_set', Contents.get_write,
      if_true, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons, foldl_passes r]
  | repeatStore _ _ _ q r =>
    simp only [get_seenBy, q, land, overwrite, Contents.get_write, List.map_append, List.map_cons,
      List.foldl_append, List.foldl_cons, foldl_passes r, written_written]

theorem Memory.canUpdate_free {m : Memory π} {i loc who} (h : m.canRmw p i loc who = true) :
    ∀ a ∈ loc, ∀ e ∈ m.buffer.get i, a ∉ e.bytes.loc := by
  intro a ha e he
  have busy : m.drained i = false := by
    cases d : m.drained i
    · rfl
    · simp [drained_iff.1 d] at he
  cases who with
  | lock => simp [canRmw, busy] at h
  | implicit =>
    simp only [canRmw, avoids, busy, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, Bool.not_eq_true] at h
    exact overlap_eq_false.1 (h.2 _ (List.mem_map_of_mem he)) a ha

theorem newBytes_loc (changes : List ByteUpdate) : (newBytes changes).loc =
    changes.map (·.addr) := by
  simp [newBytes, Bytes.loc]

end X86
