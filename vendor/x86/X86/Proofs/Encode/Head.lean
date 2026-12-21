-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Feed

/-! Prefixes and opcodes, written and read. -/

@[expose] public section
namespace X86.Encode
open Insn Decode Parser

/-- What holds of every head that is read or written. -/
structure Tidy (h : Head) : Prop where
  r : h.r % 8 = 0 ∧ h.r < 32
  x : h.x = 0 ∨ h.x = 8
  b : h.b % 8 = 0 ∧ h.b < 32
  x4 : h.x4 = 0 ∨ h.x4 = 16
  vvvv : h.vvvv < 16
  v4 : h.v4 = 0 ∨ h.v4 = 16
  map : h.map < 8
  rex2 : h.rex2 → h.rex ∧ h.encoding = .legacy
  legacy : h.encoding = .legacy → h.pp = .np ∧ h.map < 4 ∧
    (h.rex = false → h.w = false ∧ h.r = 0 ∧ h.x = 0 ∧ h.b = 0) ∧
    (h.rex2 = false → h.r < 16 ∧ h.b < 16 ∧ h.x4 = 0)
  vex : h.encoding = .vex → h.map ≠ 4
  map4 : h.map = 4 → h.rex ∧ h.prefix66 = (h.pp == .p66) ∧ h.rep = h.pp.rep
  vector : h.encoding ≠ .legacy → h.map ≠ 4 → h.rex = false ∧ h.prefix66 = false ∧ h.rep = .none

/-- The byte is read as an opcode. -/
def startsOpcode (not64 : Bool) (e : Encoding) (map c : Nat) : Bool :=
  if e != .legacy then map != 0
  else if map == 0 then
    ![0xF0, 0xF2, 0xF3, 0x66, 0x67, 0x64, 0x65, 0x26, 0x2E, 0x36, 0x3E, 0xC4, 0xC5, 0x62,
      0x0F].contains c && (not64 || c / 16 != 4 && c != 0xD5)
  else map != 1 || c != 0x38 && c != 0x3A

variable {d : Dialect} {h h' : Head} {n : Nat} {bs : List Byte} {x : Head × List Byte}

theorem parse_cons (c) : (Head.parse d (n + 1) h).feed (c :: bs) =
    match h.withPrefix d c with
    | some h' => (Head.parse d n h').feed bs
    | none => (h.opcodeFrom d c).feed bs := by
  simp only [Head.parse, feed_bind', feed_byte, Option.bind_some]; split <;> simp [*]

theorem parse_more (e : (Head.parse d n h).feed bs = some x) :
    (Head.parse d (n + 1) h).feed bs = some x := by
  induction n generalizing h bs with
  | zero => cases bs <;> cases e
  | succ n ih =>
    cases bs; · cases e
    rw [parse_cons] at e ⊢
    split at e
    · exact ih e
    · exact e

theorem parse_byteIf {b c} (on : b = true → h.withPrefix d c = some h') (off : b = false → h' = h)
    (e : (Head.parse d n h').feed bs = some x) :
    (Head.parse d (n + 1) h).feed (byteIf b c ++ bs) = some x := by
  cases b
  · exact parse_more (off rfl ▸ e)
  · simp [byteIf, parse_cons, on, e]

def prefixesOf (h : Head) : Head :=
  { Head.empty with seg := h.seg, prefix3E := h.prefix3E, prefix67 := h.prefix67 }

theorem with3E : Head.empty.withPrefix d 0x3E#8 = some { Head.empty with
    seg := if d.allSegments || !d.is64Bit then some .ds else none, prefix3E := true } := by
  simp only [Head.withPrefix]
  cases d.is64Bit <;> cases d.allSegments <;> rfl

theorem withSeg {s} (ds : s ≠ .ds) (v : (d.is64Bit && !d.allSegments) = true → s = .fs ∨ s = .gs) :
    Head.empty.withPrefix d (segPrefix s) = some { Head.empty with seg := some s } := by
  simp only [Head.withPrefix]
  generalize d.is64Bit = long, d.allSegments = all at *
  cases long <;> cases all <;> cases s <;> first | rfl | simp at ds v

theorem parse_address (v : headValid d h)
    (on : h.prefix3E → h.seg = if d.allSegments || !d.is64Bit then some .ds else none)
    (off : h.prefix3E = false → h.seg ≠ some .ds)
    (e : (Head.parse d n (prefixesOf h)).feed bs = some x) :
    (Head.parse d (n + 2) .empty).feed (addressPrefixes h ++ bs) = some x := by
  have e := parse_byteIf (h := { prefixesOf h with prefix67 := false }) (c := 0x67#8)
    (b := h.prefix67) (by intro e; simp [Head.withPrefix, prefixesOf, e, field_eq]; rfl)
    (by intro e; simp [prefixesOf, e]) e
  simp only [addressPrefixes, List.append_assoc, prefixesOf] at e ⊢
  cases p : h.prefix3E <;> rw [p] at e
  · cases s : h.seg <;> rw [s] at e
    · exact parse_more e
    · refine Eq.trans (parse_cons _) ?_
      rw [withSeg (by simpa [s] using off p) (by intro a; simp_all [headValid])]
      exact e
  · refine Eq.trans (parse_cons _) ?_
    rw [with3E, ← on p]
    exact e

theorem slice_byte {n lo len} {x : Bits len} (e : n % 256 / 2 ^ lo % 2 ^ len = x.toNat) :
    (byte n).slice lo len = x := BitVec.eq_of_toNat_eq ((field_byte ..).trans e)

theorem pp_byte {n p} (e : n % 4 = ppBits p) : MandatoryPrefix.ofBits ((byte n).slice 0 2) = p := by
  rw [slice_byte (x := Bits.ofNat 2 (ppBits p)) (by simp; omega)]; cases p <;> rfl

theorem ll_byte {n} {l : Bits 2} (e : n / 4 % 2 = l.toNat) : ((byte n).slice 2 1).zext 2 = l := by
  apply BitVec.eq_of_toNat_eq
  have := field_byte n 2 1
  simp only [Bits.field] at this
  simp [Bits.zext, this, Bits.toNat] at *; omega

theorem bit_byte {n i b} (e : n % 256 / 2 ^ i % 2 = flag b) : (byte n).bit i = b := by
  cases b <;> simp_all [bit_eq, byte, flag]

theorem flag_lt (b) : flag b < 2 := by cases b <;> decide
theorem pp_lt (p) : ppBits p < 4 := by cases p <;> decide
theorem inverted_byte (n lo len) :
    inverted (byte n) lo len = (255 - n % 256) / 2 ^ lo % 2 ^ len := by
  simp [inverted_eq, byte]
theorem hasVex_of_64 (e : d.is64Bit = true) : d.mode.hasVex = true := by
  revert e; simp only [Dialect.is64Bit]; cases d.mode <;> decide
theorem long_of_apx (e : d.apx = true) : d.is64Bit = true := by simp_all [Dialect.apx]

theorem Head.ext' (e : h.lock = h'.lock ∧ h.prefix66 = h'.prefix66 ∧ h.prefix67 = h'.prefix67 ∧
    h.prefix3E = h'.prefix3E ∧ h.rep = h'.rep ∧ h.seg = h'.seg ∧ h.encoding = h'.encoding ∧
    h.rex = h'.rex ∧ h.rex2 = h'.rex2 ∧ h.w = h'.w ∧ h.r = h'.r ∧ h.x = h'.x ∧ h.b = h'.b ∧
    h.x4 = h'.x4 ∧ h.vvvv = h'.vvvv ∧ h.v4 = h'.v4 ∧ h.pp = h'.pp ∧ h.ll = h'.ll ∧ h.aaa = h'.aaa ∧
    h.z = h'.z ∧ h.evexB = h'.evexB ∧ h.nd = h'.nd ∧ h.map = h'.map ∧ h.opcode = h'.opcode ∧
    h.modrm = h'.modrm) : h = h' := by cases h; cases h'; simp_all

theorem parse_vex (t : Tidy h) (v : headValid d h) (e : h.encoding = .vex) (m : h.map ≠ 0)
    (m' : h.modrm = none) :
    (Head.parse d 1 (prefixesOf h)).feed (vexEscape h ++ h.opcode :: bs) = some (h, bs) := by
  obtain ⟨r, x, b, x4, vv, v4, mp, r2, -, vx, -, vec⟩ := t
  have := flag_lt h.w; have := pp_lt h.pp
  simp [headValid, escapeValid, noEvexFields, e] at v vx vec r2
  have long : d.is64Bit = true ∨ h.r = 0 ∧ h.x = 0 ∧ h.b = 0 ∧ h.vvvv < 8 := by
    cases h64 : d.is64Bit <;> simp_all
  unfold vexEscape
  split
  · rename_i c
    simp at c
    have : d.is64Bit = true ∨ (vvvvByte h (1 - bit3 h.r) h.ll.toNat).field 6 2 = 3 := by
      simp only [vvvvByte, field_byte, bit3]; cases long; simp [*]; right; omega
    simp [parse_cons, Head.withPrefix, field_eq (0xC5#8), List.lookup, Head.opcodeFrom, Head.vector,
      feed_bind', feed_byte, feed_pure, prefixesOf, Head.empty, Head.vex2, feed_ite, this, v,
      Head.vexOrEvex]
    apply Head.ext'
    simp [vvvvByte, inverted_byte, bit3, *]
    refine ⟨by omega, by omega, pp_byte (by omega), ll_byte (by omega)⟩
  · have : d.is64Bit = true ∨ (byte (notRxb h + h.map)).field 6 2 = 3 := by
      simp only [notRxb, field_byte, bit3]; cases long; simp [*]; right; omega
    have mp : (byte (notRxb h + h.map)).field 0 5 = h.map := by
      simp only [notRxb, field_byte]; omega
    have : h.map ∈ vectorMaps := by simp [vectorMaps]; omega
    simp [parse_cons, Head.withPrefix, field_eq (0xC4#8), List.lookup, Head.opcodeFrom, Head.vector,
      feed_bind', feed_byte, feed_pure, prefixesOf, Head.empty, Head.vex3, feed_ite, feed_require,
      Head.withPayload, Head.vexOrEvex, *]
    apply Head.ext'
    simp [vvvvByte, inverted_byte, bit3, notRxb, *]
    refine ⟨bit_byte (by omega), by omega, by omega, ?_, by omega, pp_byte (by omega),
      ll_byte (by omega)⟩
    split <;> simp_all <;> omega

theorem evex_first (a) (_ : a < 2) (b) (_ : b < 2) (c) (_ : c < 2) (e) (_ : e < 2) (f) (_ : f < 2)
    (m) (_ : m < 8) :
    let p := byte (128 * (1 - a) + 64 * (1 - b) + 32 * (1 - c) + 16 * (1 - e) + 8 * f + m)
    inverted p 7 1 = a ∧ inverted p 6 1 = b ∧ inverted p 5 1 = c ∧ inverted p 4 1 = e ∧
      p.field 3 1 = f := by simp only [inverted_byte, field_byte]; omega

theorem parse_evex (t : Tidy h) (v : headValid d h) (e : h.encoding = .evex) (m : h.map ≠ 0)
    (m' : h.modrm = none) :
    (Head.parse d 1 (prefixesOf h)).feed (evexEscape h ++ h.opcode :: bs) = some (h, bs) := by
  obtain ⟨r, x, b, x4, vv, v4, mp, r2, -, -, m4, vec⟩ := t
  have := flag_lt h.w; have := pp_lt h.pp; have := flag_lt h.z; have := flag_lt (h.evexB || h.nd)
  have := h.ll.isLt; have := h.aaa.isLt
  simp [headValid, escapeValid, e] at v vec r2
  have long : d.is64Bit = true ∨ h.r = 0 ∧ h.x = 0 ∧ h.b = 0 ∧ h.vvvv < 8 := by
    cases h64 : d.is64Bit <;> simp_all
  unfold evexEscape
  generalize hp : byte (notRxb h + _ + _ + _) = p
  generalize hq : vvvvByte .. = q
  generalize hz : byte (128 * _ + _ + _ + _ + _) = z
  simp only [notRxb, vvvvByte, bit3, bit4, Bits.toNat] at hp hq hz
  have : d.is64Bit = true ∨ p.field 6 2 = 3 := by
    simp only [← hp, field_byte]; cases long; simp [*]; right; omega
  have : p.field 0 3 = h.map := by simp only [← hp, field_byte]; omega
  have : d.apx = true ∨ d.cpu.has .avx512f = true ∧ p.field 0 4 ∈ vectorMaps := by
    rcases v.1.2 with a | a; simp [*]
    simp [← hp, field_byte, vectorMaps, a]; right; omega
  have : d.apx = true ∨ q.bit 2 = true := by
    rcases v.1.2 with a | a; simp [*]
    right; rw [← hq]; exact bit_byte (by show _ = 1; omega)
  have : MandatoryPrefix.ofBits (q.slice 0 2) = h.pp := hq ▸ pp_byte (by omega)
  have : q.bit 7 = h.w := hq ▸ bit_byte (by omega)
  have : z.bit 7 = h.z := hz ▸ bit_byte (by omega)
  have : z.bit 4 = (h.evexB || h.nd) := hz ▸ bit_byte (by omega)
  have : z.slice 5 2 = h.ll := hz ▸ slice_byte (by simp only [Bits.toNat]; omega)
  have : z.slice 0 3 = h.aaa := hz ▸ slice_byte (by simp only [Bits.toNat]; omega)
  have : inverted q 3 4 = h.vvvv := by rw [← hq, inverted_byte]; omega
  have : 16 * inverted q 2 1 = h.x4 := by rw [← hq, inverted_byte]; omega
  have : 16 * inverted z 3 1 = h.v4 := by rw [← hz, inverted_byte]; omega
  have k := evex_first _ (Nat.mod_lt (h.r / 8) (by decide)) _ (Nat.mod_lt (h.x / 8) (by decide)) _
    (Nat.mod_lt (h.b / 8) (by decide)) _ (Nat.mod_lt (h.r / 16) (by decide)) _
    (Nat.mod_lt (h.b / 16) (by decide)) _ mp
  simp only [hp] at k
  have : 8 * inverted p 6 1 = h.x := by omega
  have : (if d.is64Bit then 8 * inverted p 7 1 + 16 * inverted p 4 1 else 0) = h.r := by
    split; omega; simp_all
  have : (if d.is64Bit then 8 * inverted p 5 1 else 0) + 16 * p.field 3 1 = h.b := by
    split; omega; simp_all
  clear k
  simp [parse_cons, Head.withPrefix, field_eq (0x62#8), List.lookup, Head.opcodeFrom, Head.vector,
    feed_bind', feed_byte, feed_pure, prefixesOf, Head.empty, Head.evex, feed_ite, feed_require,
    Head.withPayload, Head.vexOrEvex, *]
  apply Head.ext'
  by_cases m4 : h.map = 4 <;> simp_all [Head.asLegacy]

def legacyOf (h : Head) : Head :=
  { prefixesOf h with lock := h.lock, prefix66 := h.prefix66, rep := h.rep }

theorem parse_legacyPrefixes (e : (Head.parse d n (legacyOf h)).feed bs = some x) :
    (Head.parse d (n + 4) (prefixesOf h)).feed (legacyPrefixes h ++ bs) = some x := by
  simp only [legacyPrefixes, List.append_assoc]
  refine parse_byteIf (h' := { prefixesOf h with lock := h.lock }) ?_ ?_ <|
    parse_byteIf (h' := { legacyOf h with rep := .none }) ?_ ?_ <|
    parse_byteIf (h' := { legacyOf h with rep := if h.rep == .rep then .rep else .none }) ?_ ?_ <|
    parse_byteIf ?_ ?_ e
  all_goals
    intro e
    simp only [legacyOf]
    generalize h.rep = r at *
    cases r <;> simp_all [Head.withPrefix, field_eq, prefixesOf, Head.withRex, Head.empty,
      bit_eq, List.lookup]

theorem notPrefix {c : Byte} (s : startsOpcode (!d.is64Bit) .legacy 0 c.toNat) :
    h.withPrefix d c = none ∧ h.opcodeFrom d c = pure { h with opcode := c } := by
  have ne : ∀ k : Nat, k < 256 → c.toNat ≠ k → (c == BitVec.ofNat 8 k) = false := by
    intro k lt ne; simp; rintro rfl; simp at ne; omega
  simp [startsOpcode] at s
  have : ¬(d.is64Bit = true ∧ c.field 4 4 = 4) := by
    have := c.isLt
    rcases s.2 with s | s <;> simp_all [field_eq, Bits.toNat]; omega
  have : (c == 0xD5#8 && d.apx) = false := by
    rcases s.2 with s | s
    · simp [Dialect.apx, s]
    · simp [ne _ _ s.2]
  simp only [Head.withPrefix, Head.opcodeFrom, List.lookup, this]
  simp [*]

theorem parse_escape (m : h.map < 4) (s : startsOpcode (!d.is64Bit) .legacy h.map h.opcode.toNat) :
    (Head.parse d 1 { h with map := 0, opcode := 0#8 }).feed
      ([[], [0x0F#8], [0x0F#8, 0x38#8]].getD h.map [0x0F#8, 0x3A#8] ++ h.opcode :: bs) =
      some (h, bs) := by
  have : h.map = 0 ∨ h.map = 1 ∨ h.map = 2 ∨ h.map = 3 := by omega
  rcases this with m | m | m | m <;> rw [m] at s
  · simp [m, parse_cons, notPrefix s, feed_pure]; exact Head.ext' (by simp [m])
  · have : h.opcode ≠ 0x38#8 ∧ h.opcode ≠ 0x3A#8 := by
      constructor <;> intro e <;> simp [e, startsOpcode] at s
    simp [m, parse_cons, Head.withPrefix, field_eq, List.lookup, Head.opcodeFrom, Head.escape,
      feed_bind', feed_byte, feed_pure, this]
    exact Head.ext' (by simp [m])
  all_goals
    simp [m, parse_cons, Head.withPrefix, field_eq, List.lookup, Head.opcodeFrom, Head.escape,
      feed_bind', feed_byte, feed_pure]
    exact Head.ext' (by simp [m])

theorem rex2_byte (m) (_ : m < 2) (a) (_ : a < 2) (b) (_ : b < 2) (c) (_ : c < 2) (w)
    (e) (_ : e < 2) (f) (_ : f < 2) (g) (_ : g < 2) :
    let p := byte (128 * m + 64 * a + 32 * b + 16 * c + (8 * flag w + 4 * e + 2 * f + g))
    p.field 7 1 = m ∧ p.field 6 1 = a ∧ p.field 5 1 = b ∧ p.field 4 1 = c ∧ p.field 2 1 = e ∧
      p.field 1 1 = f ∧ p.field 0 1 = g ∧ p.bit 3 = w := by
  have := flag_lt w
  simp only [field_byte]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, bit_byte (by omega)⟩

theorem parse_legacy (t : Tidy h) (v : headValid d h) (e : h.encoding = .legacy)
    (o : startsOpcode (!d.is64Bit) .legacy h.map h.opcode.toNat)
    (m' : h.modrm = none) :
    (Head.parse d 2 (legacyOf h)).feed (legacyEscape h ++ h.opcode :: bs) = some (h, bs) := by
  obtain ⟨r, x, b, x4, vv, v4, mp, r2, l, -⟩ := t
  have := flag_lt h.w
  simp [headValid, escapeValid, noEvexFields, e] at v l r2
  unfold legacyEscape
  split
  · rename_i c
    have v' := v.1.2
    simp [c] at v'
    generalize hp : byte _ = p
    simp only [wrxb, bit3, bit4] at hp
    have : ({ (legacyOf h).withRex p with
        rex := true, rex2 := true, map := p.field 7 1, r := 8 * p.field 2 1 + 16 * p.field 6 1,
        x4 := 16 * p.field 5 1, b := 8 * p.field 0 1 + 16 * p.field 4 1,
        opcode := h.opcode } : Head) = h := by
      apply Head.ext'
      have k := rex2_byte h.map v'.1.2 _ (Nat.mod_lt (h.r / 16) (by decide)) _
        (Nat.mod_lt (h.x4 / 16) (by decide)) _ (Nat.mod_lt (h.b / 16) (by decide)) h.w _
        (Nat.mod_lt (h.r / 8) (by decide)) _ (Nat.mod_lt (h.x / 8) (by decide)) _
        (Nat.mod_lt (h.b / 8) (by decide))
      simp only [hp] at k
      clear hp
      simp [legacyOf, prefixesOf, Head.empty, Head.withRex, *]
      omega
    simp only [Head.withRex] at this
    have nr : (legacyOf h).rex = false := rfl
    simp [parse_cons, Head.withPrefix, field_eq (0xD5#8), List.lookup, Head.opcodeFrom,
      Head.rex2From, feed_bind', feed_byte, feed_pure, feed_require, Head.withRex, this, v', nr]
  · rename_i c
    rw [List.append_assoc]
    refine parse_byteIf ?_ ?_ (parse_escape l.2.1 o) <;> intro rex
    · have : (byte (64 + wrxb h)).field 4 4 = 4 := by simp only [field_byte, wrxb, bit3]; omega
      simp [rex, c] at v l
      simp [Head.withPrefix, this, v]
      apply Head.ext'
      simp [legacyOf, prefixesOf, Head.empty, Head.withRex, field_byte, wrxb, bit3, *]
      exact ⟨bit_byte (by show _ = 1; omega), bit_byte (by omega), by omega, by omega, by omega⟩
    · apply Head.ext'
      simp_all [legacyOf, prefixesOf, Head.empty]

theorem parse_le {m} (le : n ≤ m) (e : (Head.parse d n h).feed bs = some x) :
    (Head.parse d m h).feed bs = some x := by
  induction le with
  | refl => exact e
  | step _ ih => exact parse_more ih

theorem parse_headBytes (t : Tidy h) (v : headValid d h)
    (o : startsOpcode (!d.is64Bit) h.encoding h.map h.opcode.toNat)
    (on : h.prefix3E → h.seg = if d.allSegments || !d.is64Bit then some .ds else none)
    (off : h.prefix3E = false → h.seg ≠ some .ds) (m : h.modrm = none) :
    (Head.parse d maxLength .empty).feed (headBytes h ++ bs) = some (h, bs) := by
  simp only [headBytes, List.append_assoc, List.cons_append, List.nil_append, escape]
  refine parse_address (n := 13) v on off ?_
  split <;> rename_i e <;> rw [e] at o
  · rw [List.append_assoc]
    exact parse_legacyPrefixes (n := 9) (parse_le (by decide) (parse_legacy t v e o m))
  · exact parse_le (by decide) (parse_vex t v e (by simpa [startsOpcode] using o) m)
  · exact parse_le (by decide) (parse_evex t v e (by simpa [startsOpcode] using o) m)

theorem parse_vectorByte {c m : Byte} (short : d.is64Bit = false)
    (o : c = 0xC4#8 ∨ c = 0xC5#8 ∨ c = 0x62#8) (f : m.field 6 2 ≠ 3) :
    (Head.parse d 1 h).feed (c :: m :: bs) =
      some ({ h with opcode := c, modrm := some m }, bs) := by
  rcases o with rfl | rfl | rfl <;>
    simp [parse_cons, Head.withPrefix, List.lookup, Head.opcodeFrom, Head.vector, feed_bind',
      feed_byte, feed_pure, short, f]

/-- LES, LDS and BOUND: the head includes the ModRM byte. -/
theorem parse_les {m : Byte} (t : Tidy h) (v : headValid d h) (short : d.is64Bit = false)
    (e : h.encoding = .legacy) (map : h.map = 0)
    (o : h.opcode = 0xC4#8 ∨ h.opcode = 0xC5#8 ∨ h.opcode = 0x62#8)
    (on : h.prefix3E → h.seg = if d.allSegments || !d.is64Bit then some .ds else none)
    (off : h.prefix3E = false → h.seg ≠ some .ds) (f : m.field 6 2 ≠ 3) :
    (Head.parse d maxLength .empty).feed (headBytes h ++ m :: bs) =
      some ({ h with modrm := some m }, bs) := by
  have l := t.legacy e
  have v' := v
  simp [headValid, escapeValid, noEvexFields, e, short, Dialect.apx] at v'
  have : legacyEscape h = [] := by simp [legacyEscape, byteIf, map, v']
  simp only [headBytes, List.append_assoc, List.cons_append, List.nil_append, escape, e, this]
  refine parse_address (n := 13) v on off
    (parse_legacyPrefixes (n := 9) (parse_le (n := 1) (by decide) ?_))
  rw [parse_vectorByte short o f]
  congr 2
  apply Head.ext'
  simp_all [legacyOf, prefixesOf, Head.empty]

end X86.Encode
