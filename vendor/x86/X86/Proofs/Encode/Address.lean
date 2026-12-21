-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Head

/-! Constants and addresses, written and read. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {s : DecodeState} {bs : List Byte}

def run (m : DecodeM α) (s : DecodeState) (bs : List Byte) :
    Option ((α × DecodeState) × List Byte) :=
  (m s).feed bs

theorem run_bind (m : DecodeM α) (f : α → DecodeM β) :
    run (m >>= f) s bs = (run m s bs).bind fun x => run (f x.1.1) x.1.2 x.2 := Parser.feed_bind ..
theorem run_pure (a : α) : run (pure a) s bs = some ((a, s), bs) := Parser.feed_ret ..
theorem run_state : run state s bs = some ((s, s), bs) := Parser.feed_ret ..
theorem run_change (f) : run (change f) s bs = some (((), f s), bs) := Parser.feed_ret ..
theorem run_parse (p : Parser α) :
    run (parse p) s bs = (p.feed bs).map fun x => ((x.1, s), x.2) := by
  simp only [run, parse, Parser.feed_bind, Parser.feed_ret]; cases p.feed bs <;> rfl
theorem run_invalid : run (DecodeM.invalid : DecodeM α) s bs = none := by cases bs <;> rfl
theorem run_mayReject (c) : run (mayReject c) s bs = none := by cases bs <;> rfl
theorem run_ite (c : Prop) [Decidable c] (p q : DecodeM α) :
    run (if c then p else q) s bs = if c then run p s bs else run q s bs := by split <;> rfl
theorem run_require (b) :
    run (DecodeM.require b) s bs = if b then some (((), s), bs) else none := by
  cases b <;> cases bs <;> rfl
theorem run_head : run head s bs = some ((s.head, s), bs) := Parser.feed_ret ..
theorem run_dialect : run dialect s bs = some ((s.dialect, s), bs) := Parser.feed_ret ..
theorem run_long : run in64BitMode s bs = some ((s.dialect.is64Bit, s), bs) := Parser.feed_ret ..
theorem run_modrm {m} (e : s.head.modrm = some m) : run modrm s bs = some ((m, s), bs) := by
  simp [modrm, run_bind, run_head, e, run_pure]

def addressSizeOf (d : Dialect) (p67 : Bool) : Size16Up :=
  if p67 then (if d.mode.codeSize == .b32 then .b16 else .b32) else d.mode.codeSize

theorem run_addressSize :
    run DecodeM.addressSize s bs = some ((addressSizeOf s.dialect s.head.prefix67, s), bs) := by
  simp only [DecodeM.addressSize, run_bind, run_head, run_dialect, Option.bind_some, addressSizeOf]
  cases s.head.prefix67 <;> cases s.dialect.mode.codeSize <;> exact run_pure ..

def Width (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

def valueOf (xs : List Byte) : Nat := xs.foldr (fun x v => x.toNat + 2 ^ 8 * v) 0

theorem valueOf_lt (xs) : valueOf xs < 2 ^ (8 * xs.length) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have : x.toNat < 256 := x.isLt
    show x.toNat + 256 * valueOf xs < 2 ^ (8 * xs.length + 8)
    rw [Nat.pow_add]; omega

theorem valueOf_lanes {n} (x : Bits n) (k j) :
    valueOf ((List.range' j k).map (x.lane 8)) = x.toNat / 2 ^ (8 * j) % 2 ^ (8 * k) := by
  induction k generalizing j with
  | zero => exact (Nat.mod_one _).symm
  | succ k ih =>
    have : (x.lane 8 j).toNat = x.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
      simp [Bits.lane, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]
    show (x.lane 8 j).toNat + 2 ^ 8 * valueOf ((List.range' (j + 1) k).map _) = _
    rw [ih, this, Nat.mul_succ 8 k, Nat.add_comm (8 * k), Nat.pow_add, Nat.mod_mul,
      Nat.div_div_eq_div_mul, Nat.mul_succ 8 j, Nat.pow_add]

theorem valueOf_toBytes {n} (w : n % 8 = 0) (x : Bits n) : valueOf x.toBytes = x.toNat := by
  rw [Bits.toBytes, List.range_eq_range', valueOf_lanes, show 8 * (n / 8) = n by omega]
  simp

theorem ofBytes_toBytes {n} (w : n % 8 = 0) (m) (x : Bits n) :
    Bits.ofBytes m x.toBytes = x.zext m := by
  show Bits.ofNat m (valueOf _) = _
  rw [valueOf_toBytes w]; exact BitVec.ofNat_toNat ..

theorem length_toBytes {n} (x : Bits n) : x.toBytes.length = n / 8 := by simp [Bits.toBytes]
theorem zext_self {n} (x : Bits n) : x.zext n = x := BitVec.setWidth_eq x

theorem signed_sound {n bits} {v : Bits n} {xs} (w : Width bits)
    (e : signedBytes bits v = some xs) :
    ∃ y, (Parser.signed bits).feed (xs ++ bs) = some (y, bs) ∧ y.zext n = v := by
  simp [signedBytes] at e
  refine ⟨_, ?_, e.1⟩
  have : bits / 8 = xs.length := by simp [← e.2, Bits.toBytes]
  simp only [Parser.signed, Parser.feed_bind', this, Parser.feed_bytes, Option.bind_some,
    Parser.feed_pure]
  rw [← e.2, ofBytes_toBytes (by unfold Width at w; omega), zext_self]

theorem signed_complete {n bits x} (le : bits ≤ n) (le' : n ≤ 64)
    (e : (Parser.signed bits).feed bs = some x) :
    ∃ xs, signedBytes bits (x.1.zext n) = some xs ∧ bs.length = xs.length + x.2.length := by
  simp [Parser.signed, Parser.feed_bind', Parser.feed_pure, Option.bind_eq_some_iff] at e
  obtain ⟨a, b, e, rfl⟩ := e
  have : ((Bits.sext 64 (Bits.ofBytes bits a)).zext n).zext bits = Bits.ofBytes bits a := by
    ext i hi
    simp [Bits.zext, Bits.sext, BitVec.getElem_signExtend, hi, show i < n by omega,
      show i < 64 by omega]
  simp [signedBytes, this, Bits.toBytes, Parser.feed_bytes_eq e]

theorem unsigned_sound {n} (w : n % 8 = 0) (v : Bits n) :
    (Parser.unsigned n).feed (v.toBytes ++ bs) = some (v.zext 64, bs) := by
  simp only [Parser.unsigned, Parser.feed_bind', ← length_toBytes v, Parser.feed_bytes,
    Option.bind_some, Parser.feed_pure, ofBytes_toBytes w]

theorem zext_zext {n} (le : n ≤ 64) (v : Bits n) : (v.zext 64).zext n = v := by
  ext i hi
  simp [Bits.zext, show i < 64 by omega, hi]

theorem unsigned_complete {n x} (e : (Parser.unsigned n).feed bs = some x) :
    (x.1.zext n).zext 64 = x.1 ∧ bs.length = (x.1.zext n).toBytes.length + x.2.length := by
  simp [Parser.unsigned, Parser.feed_bind', Parser.feed_pure, Option.bind_eq_some_iff] at e
  obtain ⟨a, b, e, rfl⟩ := e
  refine ⟨BitVec.eq_of_toNat_eq ?_, by rw [length_toBytes]; exact Parser.feed_bytes_eq e⟩
  have lt : valueOf a < 2 ^ n := Nat.lt_of_lt_of_le (valueOf_lt a) (Nat.pow_le_pow_right (by decide)
    (by have := Parser.feed_bytes_length e; simp only at this; omega))
  have : BitVec.toNat (Bits.ofBytes 64 a) = valueOf a % 2 ^ 64 := BitVec.toNat_ofNat ..
  simp only [Bits.zext, BitVec.toNat_setWidth, this]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) lt), Nat.mod_mod]

theorem ofBytes_one (b : Byte) : Bits.ofBytes 8 [b] = b := by simp [Bits.ofBytes, Bits.ofList]
theorem signed8 (b) : (Parser.signed 8).feed (b :: bs) = some (Bits.sext 64 b, bs) := by
  simp [Parser.signed, Parser.bytes, Parser.feed_bind', Parser.feed_pure, Parser.feed_byte,
    ofBytes_one]
theorem signed0 : (Parser.signed 0).feed bs = some (0#64, bs) := by
  simp [Parser.signed, Parser.bytes, Parser.feed_bind', Parser.feed_pure]; rfl

theorem run_displacement {m} (e : s.head.modrm = some m) (noBase bits) :
    run (displacement noBase bits) s bs =
      if m.field 6 2 = 1 then ((Parser.signed 8).feed bs).map fun x =>
        ((x.1 * Bits.ofNat 64 (dispScale s.head s.tuple), s), x.2)
      else ((Parser.signed (if noBase || m.field 6 2 == 2 then bits else 0)).feed bs).map fun x =>
        ((x.1, s), x.2) := by
  simp [displacement, run_bind, run_state, run_modrm e, run_ite, run_parse, run_pure, dispScale]
  split
  · cases (Parser.signed 8).feed bs <;> rfl
  · rfl

/-- What a written displacement reads as. -/
def Displaces (scale bits : Nat) (noBase : Bool) (rb : RmBytes) (rm : Nat) (sib : List Byte)
    (disp : Bits 64) : Prop :=
  rb.rm = rm ∧ rb.modBits < 3 ∧ ∃ tail, rb.rest = sib ++ tail ∧ ∀ s m bs, s.head.modrm = some m →
    m.field 6 2 = rb.modBits → dispScale s.head s.tuple = scale →
    run (displacement noBase bits) s (tail ++ bs) = some ((disp, s), bs)

theorem displaced_sound {rm sib form scale bits disp rb} (w : Width bits)
    (e : displaced rm sib form scale bits disp = some rb) :
    (form ≠ 0 → rb.modBits ≠ 0) ∧ Displaces scale bits false rb rm sib disp := by
  simp only [displaced] at e
  split at e
  · cases e
    refine ⟨by simp_all, rfl, by simp, [], by simp, fun s m bs e f _ => ?_⟩
    simp_all [run_displacement e, signed0]
  split at e
  · cases e
    refine ⟨by simp, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
    simp_all [run_displacement e, signed8]
  · obtain ⟨xs, e', rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨by simp, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
    obtain ⟨y, a, b⟩ := signed_sound (bs := bs) w e'
    simp_all [run_displacement e, zext_self]

theorem baseless_sound {rm sib scale bits disp rb} (w : Width bits)
    (e : baseless rm sib bits disp = some rb) :
    rb.modBits = 0 ∧ Displaces scale bits true rb rm sib disp := by
  obtain ⟨xs, e', rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨rfl, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
  obtain ⟨y, a, b⟩ := signed_sound (bs := bs) w e'
  simp_all [run_displacement e, zext_self]

theorem gpr_lt (r) : Gpr.number r < 32 := by cases r <;> decide
theorem ofNumber_number (r) : Gpr.ofNumber (Gpr.number r) = r := by cases r <;> rfl
theorem number_ofNumber : ∀ n < 32, Gpr.number (Gpr.ofNumber n) = n := by decide
theorem scale_lt (c) : Scale.shift c < 4 := by cases c <;> decide
theorem scale_code (c) : [Scale.x1, .x2, .x4][Scale.shift c]?.getD .x8 = c := by cases c <;> rfl

def originOf (x4 : Nat) (m : ModrmAddress) : AddrOrigin :=
  if m.ripRelative then .rip else .regs m.base (m.index.bind fun n =>
    if Gpr.ofNumber (n + x4) == .rsp then none else some (Index.mk (Gpr.ofNumber (n + x4)) m.scale))

def addressParser (sz : Size16Up) : DecodeM ModrmAddress :=
  if sz == .b16 then modrmAddress16 else modrmAddress32

theorem width16 : Width 16 := by simp [Width]
theorem width32 : Width 32 := by simp [Width]

/-- These bytes read as the address. -/
def Spells (d : Dialect) (h : Head) (scale : Nat) (p : DecodeM ModrmAddress) (xs : List Byte)
    (A : ModrmAddress) : Prop :=
  ∀ t o u bs, dispScale h t = scale →
    run p ⟨d, h, t, o, u⟩ (xs ++ bs) = some ((A, ⟨d, h, t, o, u⟩), bs)

/-- The ModRM byte holds the fields, if they fit. -/
def Holds (m : Byte) (rb : RmBytes) : Prop :=
  rb.modBits < 4 → rb.rm < 8 → m.field 6 2 = rb.modBits ∧ m.field 0 3 = rb.rm

theorem has_base {form low k f : Nat} (n : max form (flag (low == k)) ≠ 0 → f ≠ 0) :
    (f == 0 && low == k) = false := by
  cases e : low == k <;> simp_all [flag]

theorem ofNumber_low (r) : Gpr.ofNumber (Gpr.number r % 8 + upper (Gpr.number r)) = r := by
  cases r <;> rfl

theorem sib_fields (c) (index) {low} (_ : low < 8) :
    let b := byte (64 * Scale.shift c + 8 * (index % 8) + low)
    b.field 0 3 = low ∧ b.field 3 3 = index % 8 ∧ b.field 6 2 = Scale.shift c := by
  have := scale_lt c
  simp only [field_byte]; omega

section
variable {d : Dialect} {h : Head} {m : Byte} {how : Writing} {disp : Bits 64} {rb : RmBytes}
  (hm : h.modrm = some m) (mod : Holds m rb)
include hm mod

theorem withSib_sound {scale index base} (e : withSib how scale index disp base = some rb)
    (b : h.b = upper ((base.map Gpr.number).getD 0)) :
    rb.rm = 4 ∧ rb.modBits < 3 ∧
      Spells d h how.dispUnit modrmAddress32 rb.rest
        ⟨false, base, some (index % 8 + h.x), scale, disp⟩ := by
  cases base with
  | none =>
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width32 e
    have := mod (by omega) (by omega)
    refine ⟨rm, lt, fun t o u bs sc => ?_⟩
    simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, run_parse,
      Parser.feed_byte, sib_fields scale index (low := 5), scale_code, hm, this, rm, m0, rest, sc]
  | some base =>
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width32 e
    have := mod (by omega) (by omega)
    have nb := has_base m0
    refine ⟨rm, lt, fun t o u bs sc => ?_⟩
    simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, run_parse,
      Parser.feed_byte, sib_fields scale index (Nat.mod_lt (Gpr.number base) (by decide)),
      scale_code, hm, this, rm, nb, b, ofNumber_low, rest, sc]
    simpa using nb

theorem absolute_sound (e : baseless 5 [] 32 disp = some rb) :
    rb.rm = 5 ∧ rb.modBits < 3 ∧
      Spells d h how.dispUnit modrmAddress32 rb.rest ⟨d.is64Bit, none, none, .x1, disp⟩ := by
  obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width32 e
  have := mod (by omega) (by omega)
  refine ⟨rm, lt, fun t o u bs sc => ?_⟩
  simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, *]

theorem based_sound {base low} (l : low = Gpr.number base % 8) (n : low ≠ 4)
    (e : displaced low [] (max how.least (flag (low == 5))) how.dispUnit 32 disp = some rb)
    (b : h.b = upper (Gpr.number base)) :
    rb.rm = low ∧ rb.modBits < 3 ∧ Spells d h how.dispUnit modrmAddress32 rb.rest
      ⟨false, some base, none, byTwoBits m 6 .x1 .x2 .x4 .x8, disp⟩ := by
  obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width32 e
  have := mod (by omega) (by omega)
  have nb := has_base m0
  have hb : Gpr.ofNumber (low + h.b) = base := by rw [l, b, ofNumber_low]
  refine ⟨rm, lt, fun t o u bs sc => ?_⟩
  simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, hm, this, rm,
    nb, hb, rest, sc, n]
  simpa using nb

omit hm mod in
theorem rm16_sound {base n} {index : Option Index}
    (one : ¬index.any fun i => Scale.shift i.scale != 0)
    (e : rm16 base (index.map (·.reg)) = some n) :
    n < 8 ∧ bit4 (((index.map (·.reg)).map Gpr.number).getD 0) = 0 ∧
      originOf 0 ⟨false, some base, [6, 7, 6, 7][n]?, .x1, disp⟩ = .regs (some base) index ∧
      [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][n]? = some base := by
  unfold rm16 at e
  rcases index with _ | ⟨i, _ | _ | _ | _⟩ <;> simp [Scale.shift] at one <;>
    split at e <;> cases e <;> cases ‹Option.map _ _ = _› <;> exact ⟨by decide, rfl, rfl, rfl⟩

theorem address16_sound {origin} (e : address16 how disp origin = some rb)
    (x4 : h.x4 = 16 * bit4 (((indexOf origin).map Gpr.number).getD 0)) :
    rb.rm < 8 ∧ rb.modBits < 3 ∧ ∃ A, originOf h.x4 A = origin ∧ A.base = baseOf origin ∧
      A.disp = disp ∧ Spells d h how.dispUnit modrmAddress16 rb.rest A := by
  simp only [address16] at e
  split at e
  · obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width16 e
    have := mod (by omega) (by omega)
    refine ⟨by omega, lt, ⟨false, none, none, .x1, disp⟩, rfl, rfl, rfl, fun t o u bs sc => ?_⟩
    simp [modrmAddress16, run_bind, run_modrm, run_pure, run _ m, *]
  · split at e; · cases e
    obtain ⟨n, hn, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width16 e
    obtain ⟨n8, low, origin, base⟩ := rm16_sound (disp := disp) ‹_› hn
    have := mod (by omega) (by omega)
    have nb := has_base m0
    rw [x4, indexOf, low]
    refine ⟨by omega, lt, _, origin, rfl, rfl, fun t o u bs sc => ?_⟩
    simp only [modrmAddress16, run_bind, run_modrm (s := ⟨d, h, t, o, u⟩) hm, Option.bind_some,
      this, rm, nb, base, rest]
    simp [run_pure, run _ m, hm, this, sc]
  · cases e

theorem address32_sound {origin} (e : address32 d.is64Bit how disp origin = some rb)
    (b : h.b = upper (((baseOf origin).map Gpr.number).getD 0))
    (x : h.x + h.x4 = upper (((indexOf origin).map Gpr.number).getD 0)) :
    rb.rm < 8 ∧ rb.modBits < 3 ∧ (how.sib → rb.rm = 4) ∧ ∃ A, originOf h.x4 A = origin ∧
      A.base = baseOf origin ∧ A.disp = disp ∧
      Spells d h how.dispUnit modrmAddress32 rb.rest A := by
  have rsp : Gpr.ofNumber (4 + upper 0) = .rsp := rfl
  simp only [address32] at e
  split at e <;> split at e <;> rename_i c <;> simp at c
  · obtain ⟨rm, lt, r⟩ := absolute_sound (d := d) (how := how) hm mod e
    exact ⟨by omega, lt, by simp [c], _, by simp [originOf, c], rfl, rfl, r⟩
  · cases e
  · cases e
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
    exact ⟨by omega, lt, fun _ => rm, _,
      by simp [originOf, Nat.add_assoc, x, indexOf, ofNumber_low, c], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
    exact ⟨by omega, lt, fun _ => rm, _,
      by simp [originOf, Nat.add_assoc, x, indexOf, rsp], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := absolute_sound (d := d) (how := how) hm mod e
    exact ⟨by omega, lt, by simp [c], _, by simp [originOf, c], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
    exact ⟨by omega, lt, fun _ => rm, _,
      by simp [originOf, Nat.add_assoc, x, indexOf, rsp], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := based_sound (d := d) hm mod rfl c.1 e b
    exact ⟨by omega, lt, by simp [c], _, rfl, rfl, rfl, r⟩

theorem address_sound {size origin sib}
    (e : addressBytes d.is64Bit size how disp origin = some rb)
    (b : h.b = upper (RmField.mem origin disp sib).baseNumber)
    (x : h.x = 8 * bit3 (RmField.mem origin disp sib).indexNumber)
    (x4 : h.x4 = 16 * bit4 (RmField.mem origin disp sib).indexNumber) :
    rb.rm < 8 ∧ rb.modBits < 3 ∧ (size ≠ .b16 → how.sib → rb.rm = 4) ∧
      ∃ A, originOf h.x4 A = origin ∧ A.base = baseOf origin ∧ A.disp = disp ∧
        Spells d h how.dispUnit (addressParser size) rb.rest A := by
  simp only [addressBytes, addressParser] at e ⊢
  split at e <;> rename_i c
  · obtain ⟨rm, lt, r⟩ := address16_sound (d := d) hm mod e x4
    exact ⟨rm, lt, by simp_all, by rwa [if_pos c]⟩
  · obtain ⟨rm, lt, sib, r⟩ := address32_sound hm mod e b (by rw [x, x4]; rfl)
    exact ⟨rm, lt, fun _ => sib, by rwa [if_neg c]⟩

theorem vsib_sound {size scale index base} (wide : size ≠ .b16)
    (e : withSib how scale index disp base = some rb)
    (b : h.b = upper (RmField.vsib base index scale disp).baseNumber) (x : h.x = 8 * bit3 index) :
    rb.rm = 4 ∧ rb.modBits < 3 ∧ Spells d h how.dispUnit (addressParser size) rb.rest
      ⟨false, base, some (index % 16), scale, disp⟩ := by
  have : index % 16 = index % 8 + h.x := by simp only [x, bit3]; omega
  rw [this, addressParser, if_neg (by simpa using wide)]
  exact withSib_sound hm mod e b

end

def scales : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]

theorem short_back : scales.all fun c => (List.range 256).all fun n =>
    byte (Bits.toNat (Bits.sext 64 (byte n) * Bits.ofNat 64 c) / c) == byte n := by
  decide +kernel

theorem short_fits {c} (hc : c ∈ scales) (b : Byte) :
    byte (Bits.toNat (Bits.sext 64 b * Bits.ofNat 64 c) / c) = b := by
  simpa [byte] using
    List.all_eq_true.1 (List.all_eq_true.1 short_back c hc) b.toNat (List.mem_range.2 b.isLt)

theorem displacement_state {m noBase bits x} (hm : s.head.modrm = some m)
    (e : run (displacement noBase bits) s bs = some x) : x.1.2 = s := by
  rw [run_displacement hm] at e
  split at e <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e <;> rfl

/-- Writing takes no more bytes than reading took from `bs`, and gives these fields if `exact`. -/
def Written (o : Option RmBytes) (bs rest : List Byte) (exact : Prop) (form rm : Nat) : Prop :=
  ∃ rb, o = some rb ∧ rb.rest.length + rest.length ≤ bs.length ∧
    (exact → rb.modBits = form ∧ rb.rm = rm)

theorem Written.weaken {o bs' rest form rm rm'} {p q : Prop} (w : Written o bs rest p form rm)
    (le : bs.length ≤ bs'.length) (pq : q → p ∧ rm = rm') : Written o bs' rest q form rm' :=
  let ⟨rb, e, l, x⟩ := w
  ⟨rb, e, Nat.le_trans l le, fun k => (pq k).2 ▸ x (pq k).1⟩

/-- The upper bits of register number `n` are among those of `m`. -/
def Within (n m : Nat) : Prop := n < 32 ∧ bit3 n ≤ bit3 m ∧ bit4 n ≤ bit4 m

theorem within_low {n} (_ : n < 8) (k) : Within n k := by simp only [Within, bit3, bit4]; omega

theorem gpr_parts {low up} (_ : low < 8) (_ : up % 8 = 0 ∧ up < 32) :
    Gpr.number (Gpr.ofNumber (low + up)) % 8 = low ∧
      Within (Gpr.number (Gpr.ofNumber (low + up))) up := by
  rw [number_ofNumber _ (by omega)]
  simp only [Within, bit3, bit4]; omega

theorem field_lt (b : Byte) (i) : b.field i 3 < 8 := by rw [field_eq]; omega

def baseFrom (noBase : Bool) (n : Nat) : Option Gpr :=
  if noBase then none else some (Gpr.ofNumber n)

theorem base_within (noBase) {low up} (l : low < 8) (u : up % 8 = 0 ∧ up < 32) :
    Within (((baseFrom noBase (low + up)).map Gpr.number).getD 0) up := by
  cases noBase
  · exact (gpr_parts l u).2
  · exact within_low (Nat.succ_pos 7) _

/-- A way to write that needs no more than the ModRM byte `m` gave. -/
structure Modest (s : DecodeState) (m : Byte) (how : Writing) : Prop where
  scale : how.dispUnit = dispScale s.head s.tuple
  form : how.least ≤ m.field 6 2
  sib : how.sib → m.field 0 3 = 4

def Exact (m : Byte) (how : Writing) : Prop :=
  how.least = m.field 6 2 ∧ how.sib = (m.field 0 3 == 4)

section
variable {m : Byte} {disp : Bits 64} {s' : DecodeState} {rest : List Byte} {A : ModrmAddress}
  {how : Writing} (hm : s.head.modrm = some m)
include hm

theorem baseless_complete {bits} (w : bits ≤ 64) (f : m.field 6 2 = 0)
    (e : run (displacement true bits) s bs = some ((disp, s'), rest)) (rm sib) :
    Written (baseless rm sib bits disp) (sib ++ bs) rest True (m.field 6 2) rm := by
  simp [run_displacement hm, f] at e
  obtain ⟨_, e, rfl, -⟩ := e
  obtain ⟨xs, a, l⟩ := signed_complete (n := 64) w (by decide) e
  simp only [zext_self] at a l
  simp [Written, baseless, a, f]; omega

theorem read16 (e : run modrmAddress16 s bs = some ((A, s'), rest)) :
    let noBase := m.field 6 2 == 0 && m.field 0 3 == 6
    run (displacement noBase 16) s bs = some ((A.disp, s'), rest) ∧
      A = ⟨false, if noBase then none
        else [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][m.field 0 3]?,
        [6, 7, 6, 7][m.field 0 3]?, .x1, A.disp⟩ := by
  simp only [modrmAddress16, run_bind, run_modrm hm, Option.bind_some, run_pure,
    Option.bind_eq_some_iff] at e
  obtain ⟨x, e, q⟩ := e
  cases q
  exact ⟨e, rfl⟩

theorem read32 (n : m.field 0 3 ≠ 4) (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    let noBase := m.field 6 2 == 0 && m.field 0 3 == 5
    run (displacement noBase 32) s bs = some ((A.disp, s'), rest) ∧
      A = ⟨noBase && s.dialect.is64Bit, baseFrom noBase (m.field 0 3 + s.head.b), none, A.scale,
        A.disp⟩ := by
  have n : (m.field 0 3 == 4) = false := by simpa using n
  simp only [modrmAddress32, run_bind, run_modrm hm, run_head, Option.bind_some, n, run_long,
    run_pure, Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Bool.not_false,
    Bool.and_true] at e
  obtain ⟨x, e, q⟩ := e
  cases q
  exact ⟨e, rfl⟩

theorem readSib (n : m.field 0 3 = 4) (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    ∃ b tail, bs = b :: tail ∧
      let noBase := m.field 6 2 == 0 && b.field 0 3 == 5
      run (displacement noBase 32) s tail = some ((A.disp, s'), rest) ∧
        A = ⟨false, baseFrom noBase (b.field 0 3 + s.head.b), some (b.field 3 3 + s.head.x),
          A.scale, A.disp⟩ := by
  have n : (m.field 0 3 == 4) = true := by simpa using n
  simp only [modrmAddress32, run_bind, run_modrm hm, run_head, Option.bind_some, n, if_true] at e
  rcases bs with _ | ⟨b, bs⟩; · cases e
  simp only [run_parse, Parser.feed_byte, Option.map_some, Option.bind_some, run_modrm hm,
    run_long, run_pure, Option.bind_eq_some_iff, Bool.not_true, Bool.and_false] at e
  obtain ⟨x, e, q⟩ := e
  cases q
  exact ⟨_, _, rfl, e, rfl⟩

variable (r : m.field 6 2 ≠ 3) (sc : dispScale s.head s.tuple ∈ scales)
include r sc

theorem displaced_complete {bits form} (w : Width bits) (le : form ≤ m.field 6 2)
    (e : run (displacement false bits) s bs = some ((disp, s'), rest)) (rm sib) :
    Written (displaced rm sib form (dispScale s.head s.tuple) bits disp) (sib ++ bs) rest
      (form = m.field 6 2) (m.field 6 2) rm := by
  have : m.field 6 2 = 0 ∨ m.field 6 2 = 1 ∨ m.field 6 2 = 2 := by
    simp only [field_eq] at r ⊢; omega
  rw [run_displacement hm] at e
  rcases this with f | f | f <;> rw [f] at le e ⊢ <;>
    replace e := Option.map_eq_some_iff.1 e <;> obtain ⟨x, e, q⟩ := e <;> cases q
  · cases signed0.symm.trans e
    simp [Written, displaced, Nat.le_zero.1 le]
  · cases bs; · cases e
    cases (signed8 _).symm.trans e
    have : form <ᵇ 2 := by simp; omega
    simp only [Written, displaced, short_fits sc, this]
    split <;> simp_all <;> omega
  · obtain ⟨xs, a, l⟩ := signed_complete (n := 64) (bits := bits) (by unfold Width at w; omega)
      (by decide) e
    have : 0 < xs.length := by
      simp [signedBytes] at a; rcases w with rfl | rfl | rfl | rfl <;> simp [← a.2, Bits.toBytes]
    simp [zext_self] at a l
    simp only [Written, displaced, a]
    split; · simp_all
    split <;> simp_all <;> omega

theorem based_complete {bits low k : Nat} (w : Width bits) (ok : Modest s m how)
    (nb : (m.field 6 2 == 0 && low == k) = false)
    (e : run (displacement false bits) s bs = some ((disp, s'), rest)) (rm sib) :
    Written (displaced rm sib (max how.least (flag (low == k))) how.dispUnit bits disp) (sib ++ bs)
      rest (how.least = m.field 6 2) (m.field 6 2) rm := by
  have : flag (low == k) ≤ m.field 6 2 := by cases c : low == k <;> simp_all [flag]; omega
  have := ok.form
  rw [ok.scale]
  exact (displaced_complete hm r sc w (by omega) e rm sib).weaken (Nat.le_refl _)
    fun _ => ⟨by omega, rfl⟩

theorem withSib_complete {b : Byte} {noBase} (t : Tidy s.head) (ok : Modest s m how)
    (nb : (m.field 6 2 == 0 && b.field 0 3 == 5) = noBase)
    (e : run (displacement noBase 32) s bs = some ((disp, s'), rest)) (scale index) :
    Written (withSib how scale index disp (baseFrom noBase (b.field 0 3 + s.head.b))) (b :: bs) rest
      (how.least = m.field 6 2) (m.field 6 2) 4 := by
  cases noBase
  · simp only [baseFrom, withSib, Bool.false_eq_true, if_false, (gpr_parts (field_lt b 0) t.b).1]
    exact based_complete hm r sc width32 ok nb e 4 [_]
  · exact (baseless_complete hm (by decide) (by simp_all) e 4 [_]).weaken (Nat.le_refl _)
      fun _ => ⟨trivial, rfl⟩

theorem address16_complete (e : run modrmAddress16 s bs = some ((A, s'), rest)) :
    baseOf (originOf 0 A) = A.base ∧ (A.base.map Gpr.number).getD 0 < 8 ∧
      ((indexOf (originOf 0 A)).map Gpr.number).getD 0 < 8 ∧ ∀ how, Modest s m how →
      Written (address16 how A.disp (originOf 0 A)) bs rest (how.least = m.field 6 2)
        (m.field 6 2) (m.field 0 3) := by
  obtain ⟨e, q⟩ := read16 hm e
  rw [q]
  cases nb : (m.field 6 2 == 0 && m.field 0 3 == 6) <;> rw [nb] at e
  · have k := fun how ok => based_complete (how := how) hm r sc width16 ok nb e (m.field 0 3) []
    have lt := field_lt m 0
    generalize m.field 0 3 = n at *
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, k⟩
  · simp at nb
    rw [nb.2]
    exact ⟨rfl, Nat.succ_pos 7, Nat.succ_pos 7, fun _ _ =>
      (baseless_complete hm (by decide) nb.1 e 6 []).weaken (Nat.le_refl _) fun _ => ⟨trivial, rfl⟩⟩

theorem noSib_complete (t : Tidy s.head) (n : m.field 0 3 ≠ 4) (ok : Modest s m how)
    (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    Written (address32 s.dialect.is64Bit how A.disp (originOf s.head.x4 A)) bs rest
      (how.least = m.field 6 2) (m.field 6 2) (m.field 0 3) := by
  obtain ⟨e, q⟩ := read32 hm n e
  have sib : how.sib = false := by simpa [n] using ok.sib
  rw [q]
  cases nb : (m.field 6 2 == 0 && m.field 0 3 == 5) <;> rw [nb] at e
  · simpa [originOf, baseFrom, address32, (gpr_parts (field_lt m 0) t.b).1, n, sib] using
      based_complete hm r sc width32 ok nb e (m.field 0 3) []
  · simp at nb
    have := (baseless_complete hm (by decide) nb.1 e 5 []).weaken (q := how.least = m.field 6 2)
      (Nat.le_refl _) fun _ => ⟨trivial, nb.2.symm⟩
    cases s.dialect.is64Bit <;> simpa [originOf, baseFrom, address32, sib] using this

theorem noIndex_complete {b : Byte} {noBase long} (t : Tidy s.head) (ok : Modest s m how)
    (nb : (m.field 6 2 == 0 && b.field 0 3 == 5) = noBase)
    (e : run (displacement noBase 32) s bs = some ((disp, s'), rest)) :
    Written (address32 long how disp (.regs (baseFrom noBase (b.field 0 3 + s.head.b)) none))
      (b :: bs) rest (how.least = m.field 6 2 ∧ how.sib) (m.field 6 2) 4 := by
  have k := (withSib_complete hm r sc t ok nb e .x1 4).weaken
    (q := how.least = m.field 6 2 ∧ how.sib) (Nat.le_refl _) fun k => ⟨k.1, rfl⟩
  cases noBase <;> simp only [baseFrom, address32, Bool.false_eq_true, if_false, if_true] <;>
    split <;> rename_i c
  · exact k
  · rw [(gpr_parts (field_lt b 0) t.b).1]
    exact (based_complete hm r sc width32 ok nb e _ []).weaken (Nat.le_succ _) (by simp_all)
  · exact k
  · exact (baseless_complete hm (by decide) (by simp_all) e 5 []).weaken (Nat.le_succ _)
      (by simp_all)

theorem sib_complete (t : Tidy s.head) (n : m.field 0 3 = 4) (ok : Modest s m how)
    (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    Written (address32 s.dialect.is64Bit how A.disp (originOf s.head.x4 A)) bs rest
      (how.least = m.field 6 2 ∧ how.sib) (m.field 6 2) 4 := by
  obtain ⟨b, tail, rfl, e, q⟩ := readSib hm n e
  rw [q]
  simp only [originOf, Bool.false_eq_true, if_false, Option.bind_some]
  split <;> rename_i c
  · exact noIndex_complete hm r sc t ok rfl e
  · simp only [address32, c, Bool.false_eq_true, if_false]
    exact (withSib_complete hm r sc t ok rfl e ..).weaken (Nat.le_refl _) fun k => ⟨k.1, rfl⟩

omit r sc in
theorem address32_within (t : Tidy s.head) (e : run modrmAddress32 s bs = some ((A, s'), rest)) :
    s' = s ∧ baseOf (originOf s.head.x4 A) = A.base ∧
      Within ((A.base.map Gpr.number).getD 0) s.head.b ∧
      Within (((indexOf (originOf s.head.x4 A)).map Gpr.number).getD 0) (s.head.x + s.head.x4) := by
  by_cases n : m.field 0 3 = 4
  · obtain ⟨b, tail, rfl, e, q⟩ := readSib hm n e
    rw [q]
    refine ⟨displacement_state hm e, rfl, base_within _ (field_lt ..) t.b, ?_⟩
    simp only [originOf, Bool.false_eq_true, if_false, Option.bind_some, Nat.add_assoc]
    split
    · exact within_low (Nat.succ_pos 7) _
    · exact (gpr_parts (field_lt ..) (by have := t.x; have := t.x4; omega)).2
  · obtain ⟨e, q⟩ := read32 hm n e
    rw [q]
    refine ⟨displacement_state hm e, ?_, base_within _ (field_lt ..) t.b, within_low ?_ _⟩ <;>
      cases (m.field 6 2 == 0 && m.field 0 3 == 5) <;> cases s.dialect.is64Bit <;>
      first | rfl | exact Nat.succ_pos 7

theorem address_complete {size} (t : Tidy s.head) (x4 : size = .b16 → s.head.x4 = 0)
    (e : run (addressParser size) s bs = some ((A, s'), rest)) (sib) :
    let origin := originOf s.head.x4 A
    s' = s ∧ baseOf origin = A.base ∧
      Within (RmField.mem origin A.disp sib).baseNumber s.head.b ∧
      Within (RmField.mem origin A.disp sib).indexNumber (s.head.x + s.head.x4) ∧
      ∀ how, Modest s m how → Written (addressBytes s.dialect.is64Bit size how A.disp origin)
        bs rest (Exact m how) (m.field 6 2) (m.field 0 3) := by
  simp only [addressBytes, addressParser, RmField.baseNumber, RmField.base,
    RmField.indexNumber] at e ⊢
  split at e <;> rename_i c
  · obtain ⟨base, b, x, w⟩ := address16_complete hm r sc e
    simp only [x4 (by simpa using c), base, if_pos c]
    exact ⟨displacement_state hm (read16 hm e).1, trivial, within_low b _, within_low x _,
      fun how ok => (w how ok).weaken (Nat.le_refl _) fun k => ⟨k.1, rfl⟩⟩
  · obtain ⟨q, base, b, x⟩ := address32_within hm t e
    refine ⟨q, base, base ▸ b, x, fun how ok => ?_⟩
    rw [if_neg c]
    by_cases n : m.field 0 3 = 4
    · exact (sib_complete hm r sc t n ok e).weaken (Nat.le_refl _)
        fun k => ⟨⟨k.1, by simp [k.2, n]⟩, n.symm⟩
    · exact (noSib_complete hm r sc t n ok e).weaken (Nat.le_refl _) fun k => ⟨k.1, rfl⟩

theorem vsib_complete {size} (t : Tidy s.head) (wide : size ≠ .b16) (n : m.field 0 3 = 4)
    (e : run (addressParser size) s bs = some ((A, s'), rest)) (scale index) :
    s' = s ∧ Within (RmField.vsib A.base index scale A.disp).baseNumber s.head.b ∧
      A.index.getD 0 < 16 ∧ Within (A.index.getD 0) s.head.x ∧
      ∀ how, Modest s m how → Written (withSib how scale index A.disp A.base) bs rest
        (how.least = m.field 6 2) (m.field 6 2) (m.field 0 3) := by
  rw [addressParser, if_neg (by simpa using wide)] at e
  obtain ⟨b, tail, rfl, e, q⟩ := readSib hm n e
  have := t.x; have := field_lt b 3
  rw [q, n]
  refine ⟨displacement_state hm e, base_within _ (field_lt ..) t.b, ?_, ?_,
    fun how ok => withSib_complete hm r sc t ok rfl e ..⟩ <;>
    simp only [Within, bit3, bit4, Option.getD_some] <;> omega

end

theorem short_of_b16 {d p} (e : addressSizeOf d p = .b16) : d.is64Bit = false := by
  revert e; simp only [addressSizeOf, Dialect.is64Bit]; cases d.mode <;> cases p <;> decide

theorem long_of_b64 {d p} (e : addressSizeOf d p = .b64) : d.is64Bit = true := by
  revert e; simp only [addressSizeOf, Dialect.is64Bit]; cases d.mode <;> cases p <;> decide

end X86.Encode
