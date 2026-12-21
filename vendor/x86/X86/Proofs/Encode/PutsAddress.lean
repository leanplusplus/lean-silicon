-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsPrefix

/-! Readers of addresses. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {f : Form} {c : Ctx f} {p : Pos} {T : Slots} {o : Operands}

abbrev Ctx.size (c : Ctx f) : Size16Up :=
  addressSizeOf c.d (f.operands.addressSize.any (· != c.d.mode.codeSize))

theorem Reads.address {A} (e : f.rm.isMemory) (found : c.found = some A)
    (k : Parses c.d { c.h with modrm := some c.m } f.variant.tuple c.size c.rest A) :
    Reads c modrmAddress p A p.sawRm := by
  obtain ⟨ph, u, i⟩ := p
  by_cases a : ph = .address
  · cases a
    exact state.bind
      (by rw [show (c.state ⟨.address, u, i⟩).address = some A from found]; exact pure)
  refine state.bind ?_
  rw [show (c.state ⟨ph, u, i⟩).address = none from if_neg a]
  refine (isRegister (by simp [RmField.bare, e])).bind (.bind (require (by simp [e])) ?_)
  refine consume.bind (addressSize.bind ?_)
  have k := fun u => k none u i
  simp only [Reads, addressParser, run_ite] at k ⊢
  split <;> simp_all [run_bind, run_change, run_pure, Ctx.stateWith, Ctx.bytes, byteIf, Pos.sawRm,
    Pos.sawModrm, Pos.use, Pos.uses, Bool.and_comm, show (Phase.modrm == .address) = false from rfl]
  all_goals rfl

theorem Reads.mem {origin disp sib} (e : f.rm = .mem origin disp sib)
    (size : c.size = f.operands.addressSize.getD c.d.mode.codeSize) :
    Reads c DecodeM.mem p ⟨c.h.seg.getD
      (if f.rm.base == some .rsp || f.rm.base == some .rbp then .ss else .ds), origin, disp, c.size⟩
      p.sawRm := by
  obtain ⟨-, A, found, rfl, base, rfl, k⟩ := c.mem _ _ _ e
  rw [show f.rm.base = A.base by rw [e]; exact base.symm]
  exact (address (by rw [e]; rfl) found (size ▸ k)).bind (head.bind (head.map.bind addressSize.map))

/-- The fields of a memory operand. -/
theorem Carries.memory {s g x} (k : Carries c T o) (m : memSlots.all T.contains)
    (e : o.addressSize = some s ∧ o.seg = some g ∧ o.rm = some x)
    (n : o.needs = (addressSize s).needs) : f.rm = x ∧ f.operands.addressSize = some s ∧
      c.size = s ∧ f.operands.seg = some g := by
  simp only [List.all_cons, Bool.and_eq_true] at m
  have a := (keep_same.1 (congrArg (·.addressSize) k.same) m.2.2.2.2.2.2.1).trans e.1
  exact ⟨by rw [Form.rm, (keep_same.1 (congrArg (·.rm) k.same) m.2.1).trans e.2.2]; rfl, a,
    by rw [Ctx.size, a]; exact address_read (n ▸ k.needs),
    (keep_same.1 (congrArg (·.seg) k.same) m.2.2.2.2.2.1).trans e.2.1⟩

theorem Carries.mem {a : Address} {sib} (k : Carries c T o) (m : memSlots.all T.contains)
    (e : o.addressSize = some a.addressSize ∧ o.seg = some a.seg ∧
      o.rm = some (.mem a.origin a.disp sib)) (n : o.needs = (addressSize a.addressSize).needs) :
    Reads c DecodeM.mem p a p.sawRm :=
  let ⟨rm, size, read, seg⟩ := k.memory m e n
  (Reads.mem rm (by rw [read, size]; rfl)).to (by rw [seg_read seg, read])

theorem vsib_high (c : Ctx f) {base} {n : Bits 5} {scale disp}
    (e : f.rm = .vsib base n.toNat scale disp)
    (k : f.operands.vvvv = none ∨ f.variant.encoding ≠ .evex) :
    n.toNat % 16 + c.h.v4 = n.toNat := by
  have := n.isLt
  have v := c.valid
  simp only [Form.valid, Bool.and_eq_true] at v
  rcases k with k | k
  · simp only [Form.head, Form.vvvv, k, e, RmField.vectorIndex, Option.none_or, Option.getD_some,
      RegField.number, bit4, Bits.toNat]
    omega
  · have fits := v.1.1.1.2
    have plain := v.1.1.1.1.1.1.1
    have enc : c.h.encoding = f.variant.encoding := rfl
    cases h : f.variant.encoding <;>
      simp_all [headValid, escapeValid, noEvexFields, RmField.vectorIndex, RegField.fits,
        ltb_iff] <;>
      omega

theorem whole_only (c : Ctx f) (e : f.rm.isMemory) (b : f.operands.broadcast = false) :
    c.h.evexB = false := by
  cases r : f.operands.rounding.isSome
  · exact Bool.or_eq_false_iff.2 ⟨b, r⟩
  · cases e.symm.trans (register_only (rounds c r).1)

namespace Puts

theorem mem {a} : Puts memSlots DecodeM.mem a (Encode.mem a) := by
  obtain ⟨_, _, _, s⟩ := a
  cases s <;> exact of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    k.mem rfl ⟨rfl, rfl, rfl⟩ rfl

theorem vsib {a} : Puts (.vsib :: memSlots) DecodeM.vsib a (Encode.vsib a) := by
  obtain ⟨_, _, n, _, _, s⟩ := a
  cases s
  · exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ k => nomatch k.first⟩
  all_goals
    refine of (fun _ => .address) [.v4] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k => ?_
    obtain ⟨rm, -, size, seg⟩ := k.memory rfl ⟨rfl, rfl, rfl⟩ rfl
    obtain ⟨sib, found, parses⟩ := c.vsib _ _ _ _ rm
    have seg := seg_read (c := c) seg
    rw [rm] at seg
    refine (Reads.addressSize.to size).bind ((Reads.modrm (k.modrm rfl)).bind
      ((Reads.require (by rw [rmOf, sib]; rfl)).bind
      ((Reads.address (by rw [rm]; rfl) found (by rw [size]; exact parses)).bind
      (Reads.consume.bind
      (Reads.head.bind ((Reads.head.map.to seg).bind ((Reads.addressSize.to size).map.to ?_)))))))
    exact congrArg (Vsib.mk _ _ · _ _ _)
      ((congrArg (Bits.ofNat 5) (vsib_high c rm (k.vsib rfl))).trans (BitVec.ofNat_toNat 5 n))

theorem tileAddress {a} : Puts (.long :: memSlots) Decode.tileAddress a (Encode.tileAddress a) := by
  obtain ⟨g, base, stride, disp, s⟩ := a
  cases s <;> refine of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k => ?_
  · have v := c.valid
    simp only [Form.valid, Bool.and_eq_true, List.all_eq_true] at v
    have long := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 (k.long rfl)).1
    cases (v.1.1.1.1.1.1.2 _ long).symm.trans (off k.first)
  all_goals
    obtain ⟨rm, size, -⟩ := k.memory rfl ⟨rfl, rfl, rfl⟩ rfl
    exact (Reads.modrm (k.modrm rfl)).bind
      ((Reads.require (by rw [rmOf, (c.mem _ _ _ rm).1 (by rw [size]; nofun) rfl]; rfl)).bind
      ((k.mem (a := ⟨g, .regs base stride, disp, _⟩) rfl ⟨rfl, rfl, rfl⟩ rfl).bind .pure))

theorem skipOperand_at {x} : Puts memSlots skipOperand () (memoryAt x) :=
  Steps.ifMem (one (of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun {f} _ _ k =>
    (Reads.mem (by rw [Form.rm, show f.operands.rm = some _ from congrArg (·.rm) k.same]; rfl) (by
      rw [Ctx.size, show f.operands.addressSize = none from congrArg (·.addressSize) k.same]
      rfl)).map : Puts memSlots _ () (memoryAt x))) rfl
theorem skipOperand_memory : Puts memSlots skipOperand () anyMemory := skipOperand_at

theorem whole {g k : Address → α} {a} :
    Puts (.broadcast :: memSlots) (Field.memOrBroadcast g k) (g a) (Encode.mem a) := by
  obtain ⟨_, _, _, s⟩ := a
  cases s <;> exact of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
    Reads.state.bind (.no (Bool.and_eq_false_iff.2 (.inl (whole_only c
      (by rw [(k.memory rfl ⟨rfl, rfl, rfl⟩ rfl).1]; rfl) (congrArg (·.broadcast) k.same))))
      (k.mem rfl ⟨rfl, rfl, rfl⟩ rfl).map)

theorem lane {g k : Address → α} {a} :
    Puts (.broadcast :: memSlots) (Field.memOrBroadcast g k) (k a) (broadcast a) := by
  obtain ⟨_, _, _, s⟩ := a
  cases s <;> exact of (fun _ => .address) [.evexB] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
    have b := congrArg (·.broadcast) k.same
    Reads.state.bind (.yes (Bool.and_eq_true_iff.2
      ⟨Bool.or_eq_true_iff.2 (.inl b), (broadcasts c b).2⟩)
      (Reads.consume.bind (k.mem rfl ⟨rfl, rfl, rfl⟩ rfl).map))

end Puts
end X86.Encode
