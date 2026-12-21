-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Encodable
public import X86.Encode.Field

/-! Parsers as functions of a list of bytes. -/

@[expose] public section
namespace X86.Decode
variable {α β : Type}

def Parser.feed : Parser α → List Byte → Option (α × List Byte)
  | .ret a, bs => some (a, bs)
  | .next k, b :: bs => (k b).feed bs
  | _, _ => none

namespace Parser

theorem feed_bind (p : Parser α) (f : α → Parser β) (bs) :
    (p.bind f).feed bs = (p.feed bs).bind fun x => (f x.1).feed x.2 := by
  induction p generalizing bs with
  | next k ih => cases bs <;> simp [Parser.bind, feed, ih]
  | _ => simp [Parser.bind, feed]

theorem feed_bind' (p : Parser α) (f : α → Parser β) (bs) :
    (p >>= f).feed bs = (p.feed bs).bind fun x => (f x.1).feed x.2 := feed_bind ..
theorem feed_pure (a : α) (bs) : (pure a : Parser α).feed bs = some (a, bs) := by
  cases bs <;> rfl
theorem feed_ret (a : α) (bs) : (ret a : Parser α).feed bs = some (a, bs) := by cases bs <;> rfl
theorem feed_byte (b bs) : byte.feed (b :: bs) = some (b, bs) := feed_ret ..
theorem feed_byte_nil : byte.feed [] = none := rfl
theorem feed_require (ok bs) : (require ok).feed bs = if ok then some ((), bs) else none := by
  cases ok <;> cases bs <;> rfl
theorem feed_ite (c : Prop) [Decidable c] (p q : Parser α) (bs) :
    (if c then p else q).feed bs = if c then p.feed bs else q.feed bs := by split <;> rfl

theorem run_iff (p : Parser α) (bs a) : p.run bs = some a ↔ p.feed bs = some (a, []) := by
  induction p generalizing bs with
  | next k ih => cases bs <;> simp [run, feed, ih]
  | _ => cases bs <;> simp [run, feed]

theorem feed_unlessOmitted (o) (p : Parser α) (bs) : (unlessOmitted o p).feed bs = p.feed bs := by
  induction p generalizing bs with
  | next k ih => cases bs <;> simp [unlessOmitted, feed, ih]
  | invalid => cases o <;> cases bs <;> rfl
  | _ => cases bs <;> rfl

theorem run_upTo (p : Parser α) (n bs a) :
    (p.upTo n).run bs = some a ↔ p.run bs = some a ∧ bs.length ≤ n := by
  induction p generalizing bs n with
  | next k ih => cases bs <;> cases n <;> simp [upTo, run, ih]
  | _ => cases bs <;> simp [upTo, run]

theorem feed_of_orLenient {d} {p q : Parser α} {bs x} (h : (p.orLenient d q).feed bs = some x) :
    p.feed bs = some x := by
  induction p generalizing bs q with
  | next k ih =>
    simp only [orLenient] at h
    split at h
    · cases bs; · cases h
      exact ih _ h
    · exact h
    · cases bs <;> cases h
  | invalid => cases q <;> cases bs <;> cases h
  | ret => exact h
  | _ => cases bs <;> cases h

/-- Parsing does not end before these bytes do, unless it rejects them. -/
def patient : Parser α → List Byte → Bool
  | _, [] => true
  | q, b :: bs =>
    match q.accepting with
    | .next j => patient (j b) bs
    | .invalid => true
    | _ => false

theorem feed_orLenient {d} {p q : Parser α} {bs a} (h : p.feed bs = some (a, []))
    (hq : q.patient bs) : (p.orLenient d q).feed bs = some (a, []) := by
  induction p generalizing bs q with
  | next k ih =>
    cases bs; · cases h
    simp only [orLenient]
    simp only [patient] at hq
    split at hq
    · simp only [*]; exact ih _ h hq
    · simp only [*]
    · cases hq
  | ret => exact h
  | _ => cases bs <;> cases h

theorem feed_bytes (xs bs : List Byte) : (bytes xs.length).feed (xs ++ bs) = some (xs, bs) := by
  induction xs with
  | nil => exact feed_pure ..
  | cons x xs ih => simp [bytes, feed_bind', feed_byte, ih, feed_pure]

theorem feed_bytes_eq {n bs x} (h : (bytes n).feed bs = some x) : bs.length = n + x.2.length := by
  induction n generalizing bs x with
  | zero => simp [bytes, feed_pure] at h; simp [← h]
  | succ n ih =>
    cases bs; · cases h
    simp [bytes, feed_bind', feed_byte, feed_pure, Option.bind_eq_some_iff] at h
    obtain ⟨a, b, h, rfl⟩ := h
    have := ih h; simp_all; omega

theorem feed_bytes_length {n bs x} (h : (bytes n).feed bs = some x) : x.1.length = n := by
  induction n generalizing bs x with
  | zero => simp [bytes, feed_pure] at h; simp [← h]
  | succ n ih =>
    cases bs; · cases h
    simp [bytes, feed_bind', feed_byte, feed_pure, Option.bind_eq_some_iff] at h
    obtain ⟨a, b, h, rfl⟩ := h
    simpa using ih h

end Parser

theorem field_eq (c : Byte) (lo len : Nat) : c.field lo len = c.toNat / 2 ^ lo % 2 ^ len := by
  simp [Bits.field, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]

theorem field_byte (n lo len : Nat) :
    (Encode.byte n).field lo len = n % 256 / 2 ^ lo % 2 ^ len := by
  simp [field_eq, Encode.byte]

theorem inverted_eq (c : Byte) (lo len : Nat) :
    inverted c lo len = (255 - c.toNat) / 2 ^ lo % 2 ^ len := by
  simp [inverted, field_eq]

theorem bit_eq (c : Byte) (i : Nat) : c.bit i = (c.toNat / 2 ^ i % 2 == 1) := by
  simp [Bits.bit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; rfl

end X86.Decode
