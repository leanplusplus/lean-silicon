-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Encoder
public import X86.Proofs.Encode.GetsBase
public import X86.Proofs.Encode.PutsOperand
public import X86.Proofs.Encode.Sound

/-! Lines whose forms depend on more than their conditions. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {w : Seen} {E : Slots} {o : Operands} {fs : List Form} {first count : Nat}
  {us : List Variant}

theorem Picks.one {u} (p : Picks w first 1 [u]) : w.h.opcodeKey = first ∧ w.v = u :=
  ⟨by have := p.key; omega, List.mem_singleton.1 p.variant⟩

theorem Done.given {x} (g : Granted w [.fails] x) (l : Only [.fails] (needing x))
    (h : Done w [.fails] fs (needing x)) : Done w [] fs blank :=
  ⟨fun n seen _ ok => h.out n seen l { ok with needs := List.forall_mem_singleton.2 g }⟩

theorem Covers.Row.skinit : Covers forms
    ⟨0x0F01, 1, [⟨.legacy, [.mandatory .np, .modrm 0xDE, .has .svm], .unscaled⟩],
      pure (.svm .skinit)⟩ := by
  refine .gets (fun w p => .pure (.given (x := .fails (.has .svmLock)) ⟨rfl, nofun, ?_⟩
    ⟨rfl, rfl, rfl⟩ (.right (.entry (rows := [(_, _)]) p (by decide +kernel))))) rfl
  have e := w.earlier (cs := [.mandatory .np, .modrm 0xDE, .has .svmLock])
    (by rw [p.one.1, p.one.2]; decide +kernel)
  have t := w.holds
  simp_all [p.one.2]

theorem Covers.Row.tdcall : Covers forms
    ⟨0x0F01, 1, [⟨.legacy, [.mandatory .p66, .modrm 0xCC, .has .vmx], .unscaled⟩],
      pure (.confidential .tdcall)⟩ := by
  refine .gets (fun w p => .pure ?_) rfl
  cases k : test w.d w.h w.m .intel
  · exact .given (x := .holds .amd) ⟨rfl, (Bool.not_eq_false' _).mp k⟩ ⟨rfl, rfl, rfl⟩
      (.right (.entry (rows := [(_, _)]) p (by decide +kernel)))
  refine .given (x := .fails (.has .hypervisor)) ⟨rfl, nofun, ?_⟩ ⟨rfl, rfl, rfl⟩
    (.left (.entry (rows := [(_, _)]) p (by decide +kernel)))
  have e := w.earlier (cs := [.intel, .mandatory .p66, .modrm 0xCC, .has .hypervisor])
    (by rw [p.one.1, p.one.2]; decide +kernel)
  have t := w.holds
  simp_all [p.one.2]

theorem Done.low (h : o.low = w.h.opcodeKey % 256 % align E → Done w E fs o) : Done w E fs o :=
  ⟨fun n seen only ok =>
    (h ((key_parts w.parsed.tidy.map).2.2 ▸ ok.low)).out n seen only ok⟩

def movrsRead : DecodeM Instr := do
  return .move (.movrs (← DecodeM.opSizeOrByte) (← Field.reg) (← DecodeM.mem))

theorem Covers.movrs {u} (k : ∀ w, Picks w first 1 [u] → ∀ sz (r : Reg sz) a,
    (opSizeOrByte sz).low = first % 2 → Done w (seq byteSlots (seq regSlots (seq memSlots [])))
      (movrs sz [opSizeOrByte sz, reg r, mem a]) (join [opSizeOrByte sz, reg r, mem a])) :
    Covers forms ⟨first, 1, [u], movrsRead⟩ := by
  refine .gets (fun w p => .step .opSizeOrByte (fun sz => .step .reg (fun r => .step .mem
    (fun a => .pure (.low fun e => k w p sz r a ?_)) rfl) rfl) rfl) rfl
  have e : (opSizeOrByte sz).low + (0 + (addressSize a.addressSize).low) = _ % 256 % 2 := e
  have : (addressSize a.addressSize).low = 0 := by cases a.addressSize <;> rfl
  have := p.one.1
  omega

theorem Covers.Row.movrsWide : Covers forms
    ⟨0x048B, 1, [⟨.evex, [.lengthIn [.v128], .only64, .noRep, .has .movrs], .unscaled⟩],
      movrsRead⟩ :=
  .movrs fun _ p sz _ _ e => by
    cases sz <;> cases e <;> exact .right (.entry (rows := [(_, _)]) p (by decide +kernel))

theorem bytes_rexB {d code o} (r : o.rep = none)
    (b : (Form.head d ⟨code, ⟨.legacy, [], .unscaled⟩, o⟩).b ≠ 0) :
    Form.bytes 0 d ⟨code, ⟨.legacy, [.noRep, .rexB], .unscaled⟩, o⟩ =
      Form.bytes 0 d ⟨code, ⟨.legacy, [], .unscaled⟩, o⟩ := by
  have : [When.noRep, .rexB].all
      (Form.meets d ⟨code, ⟨.legacy, [.noRep, .rexB], .unscaled⟩, o⟩) = true := by
    show ((o.rep.getD .none == .none) && (_ != 0 && true)) = true
    simp [r]; exact b
  simp only [Form.bytes, Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    this]
  rfl

theorem Done.withRax {s : Size16Up} {r : Reg s.size} (n : (register r).number ≠ 0)
    (lt : (register r).number < 32) (h : Done w E (op 0x90 [] [opSize s, opcodeReg r]) o) :
    Done w E (exchangeWithRax s.size (.reg r) (.low .rax)) o := by
  have : exchangeWithRax s.size (.reg r) (.low .rax) = op 0x90
      (if (register r).number % 8 == 0 then [.noRep, .rexB] else []) [opSize s, opcodeReg r] := by
    cases s <;> rfl
  rw [this]
  split; rotate_left; · exact h
  refine ⟨fun k seen a b c d => ⟨_, .head _, ?_⟩⟩
  obtain ⟨_, m, e⟩ := h.out k seen a b c d
  have : upper (register r).number ≠ 0 := by simp [upper, bit3, bit4] at *; omega
  rw [bytes_rexB (by cases s <;> rfl) (by cases s <;> exact this)]
  exact List.mem_singleton.1 m ▸ e

/-- The register in the opcode is not RAX. -/
def notRax (first count : Nat) (us : List Variant) : Bool :=
  (List.range' first count).all (· % 8 != 0) || us.all (·.conditions.contains .rexB)

theorem Picks.notRax (p : Picks w first count us) (k : notRax first count us) :
    w.h.opcode.field 0 3 + w.h.b ≠ 0 := by
  have := (key_parts w.parsed.tidy.map).2.2
  simp only [Encode.notRax, Bool.or_eq_true, List.all_eq_true, List.mem_range'_1] at k
  rcases k with k | k
  · have := k _ p.key
    simp [field_eq] at *; omega
  · have := w.holds _ (List.contains_iff_mem.1 (k _ p.variant))
    simp_all [test]

def xchgSlots : Slots := seq sizeSlots (seq opcodeSlots [])

def xchgRead : DecodeM Instr := do
  return .exchange (.xchg (← DecodeM.opSize).size (.reg (← Field.opcodeReg)) (.low .rax))

theorem Covers.Row.xchg (n : notRax first count us)
    (k : covers xchgSlots first count us (opRows 0x90 [])) :
    Covers forms ⟨first, count, us, xchgRead⟩ := by
  refine .gets (fun w p => .step .opSize (fun s => .bind (Gets.Row.numbered fun r e =>
    .pure (.left (.withRax (e ▸ p.notRax n) ?_ (.entry p k)))) rfl) rfl)
    (List.all_eq_true.2 fun _ _ => rfl)
  have := field_lt w.h.opcode 0; have := w.parsed.tidy.b
  omega

theorem Done.Row.nop : Done w E (forms (.move .nop)) o :=
  .always fun d => by
    obtain ⟨_, mode, _, all⟩ := d
    cases mode <;> cases all <;> rfl

theorem Done.Row.ud2 : Done w E (forms (.move .ud2)) o :=
  .always fun d => by
    obtain ⟨_, mode, _, all⟩ := d
    cases mode <;> cases all <;> rfl

theorem Done.having {x} (p : Picks w first count us) (k : us.all (·.conditions.contains (.has x)))
    (h : ∀ d : Dialect, d.cpu.has x → fs.any fun f => (f.bytes 0 d).isSome) : Done w E fs o :=
  ⟨fun _ _ _ _ _ _ => List.any_eq_true.1
    (h _ (w.holds _ (List.contains_iff_mem.1 (List.all_eq_true.1 k _ p.variant))))⟩

theorem Done.Row.vmmcall (p : Picks w first count us)
    (k : us.all (·.conditions.contains (.has .svm))) : Done w E (forms (.svm .vmmcall)) o :=
  .having p k fun ⟨_, mode, _, all⟩ h => by
    simp only [forms, svmForms, op, List.any, Form.bytes, Form.valid, List.all, Form.meets, h]
    cases mode <;> cases all <;> rfl

theorem Done.Row.never (k : o.needs.any Need.never) : Done w E fs o := by
  refine ⟨fun _ _ _ ok => ?_⟩
  obtain ⟨x, m, n⟩ := List.any_eq_true.1 k
  have := ok.needs x m
  cases x <;> first | cases n; done | cases this

theorem Done.Row.notRegister (p : Picks w first count us)
    (k : us.all (·.conditions.contains .memory) && !E.contains .loose)
    (r : o.rm.any (·.isRegister)) : Done w E fs o := by
  refine ⟨fun _ _ _ ok => ?_⟩
  obtain ⟨x, e, r⟩ := (Option.any_eq_true ..).1 r
  obtain ⟨_, -, y⟩ := ok.rm
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k
  have := w.holds _ (k.1 _ p.variant)
  simp [test, (y x e).kind k.2 (by simp [RmField.bare, r]), r] at this

/-- What the need says of the processor. -/
def factsFrom : Need → Facts
  | .fails (.has x) => [(.has x, false)]
  | .holds .amd => [(.amd, true)]
  | _ => []

theorem Good.Row.given {i cs x} (a : Need.steady [.fails] x)
    (s : Selects [.fails] (fun _ => factsFrom x) (pure i) (opRows 0x0F01 cs))
    (k : (opRows 0x0F01 cs).all (calm [.fails]))
    (p : (opRows 0x0F01 cs).all fun r => portable [.fails] r.2 i) :
    Good i (op 0x0F01 cs [needing x]) := by
  refine .extra (.need (.widen (.pure rfl) rfl) a) s k p fun _ _ c => ?_
  have v := c.valid
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    Bool.and_eq_true, List.all_eq_true] at v
  have := v.1.1.1.1.1.2 _ (.head _)
  unfold factsFrom
  split
  · exact List.forall_mem_singleton.2 ((Bool.not_eq_true' _).mp this)
  · exact List.forall_mem_singleton.2 this
  · nofun

theorem Good.Row.xchg {sz left right}
    (a : Selects xchgSlots (fun _ => []) xchgRead (opRows 0x90 [.noRep, .rexB]))
    (b : Selects xchgSlots (fun low => factIf (low == 0) .rexB true) xchgRead (opRows 0x90 [])) :
    Good (.exchange (.xchg sz left right)) (exchangeWithRax sz left right) := by
  have one : ∀ (s : Size16Up) r, Good (.exchange (.xchg s.size (.reg r) (.low .rax))) (op 0x90
      (if (register r).number % 8 == 0 then [.noRep, .rexB] else []) [opSize s, opcodeReg r]) := by
    intro s r
    have h : Puts xchgSlots xchgRead _ (join [opSize s, opcodeReg r]) :=
      .bind .opSize (.bind .opcodeReg (.pure rfl) rfl) rfl
    split
    · exact .entry h a rfl rfl
    · have : (join [opSize s, opcodeReg r]).low = 0 + (register r).number % 8 := by cases s <;> rfl
      exact .extra h b rfl rfl (by simp_all [factIf])
  cases left; rotate_left; · exact .nil
  cases right; rotate_left; · exact .nil
  refine .onlyIf fun e => eq_of_beq e ▸ ?_
  cases sz
  · exact .nil
  · exact one .b16 _
  · exact one .b32 _
  · exact one .b64 _

end X86.Encode
