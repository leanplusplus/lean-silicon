-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.GetsParts

/-! What the basic readers return. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α : Type} {sz : Size} {w : Seen} {p : Spot}

namespace Yields

theorem amd {Q} (k : Q (w.d.cpu.hasQuirk .amdEncodings) p) : Yields w DecodeM.amd p Q :=
  map (dialect k)
theorem has {f Q} (k : Q (w.d.cpu.has f) p) : Yields w (DecodeM.has f) p Q := map (dialect k)

theorem mayReject {d Q} : Yields w (DecodeM.mayReject d) p Q :=
  fun _ bs _ _ _ _ e => by cases bs <;> cases e
theorem mayRejectUnless {d b Q} (k : b = true → Q () p) :
    Yields w (DecodeM.mayRejectUnless d b) p Q := ite (fun e => pure (k e)) fun _ => mayReject
theorem reservedIf {d b Q} (k : Q () p) : Yields w (DecodeM.reservedIf d b) p Q :=
  ite (fun _ _ bs _ _ _ _ e => by cases bs <;> cases e) fun _ => pure k
theorem amdMayIgnore {d f Q} : Yields w (DecodeM.amdMayIgnore d f) p Q :=
  bind (amd (bind (require fun _ => bind mayReject)))

theorem orInvalid {Q : α → Spot → Prop} :
    {o : Option α} → (∀ a, o = some a → Q a p) → Yields w (DecodeM.orInvalid o) p Q
  | none, _ => invalid
  | some _, k => pure (k _ rfl)

/-- Reading ModRM may leave the spot as it was. -/
theorem peek {Q} (n : p.stage ≠ .bare) (k : Q w.m p) : Yields w DecodeM.modrm p Q := by
  intro s bs a s' bs' t e
  obtain ⟨rfl, u⟩ := t.read n e
  obtain ⟨st, j⟩ := p
  refine ⟨⟨st, j⟩, ⟨u.1, u.2, u.3, fun c => u.4 ?_, u.5.imp_right ?_, u.6⟩, k⟩ <;> cases st <;>
    simp_all [Spot.sawModrm, Spot.hasModrm]

theorem hasEmbeddedRounding {Q} (n : w.h.evexB → p.stage ≠ .bare)
    (k : Q (w.h.evexB && w.m.field 6 2 == 3) p) : Yields w DecodeM.hasEmbeddedRounding p Q :=
  bind (head fun _ => ite (b := w.h.evexB) (fun b => map (peek (n b) (by rwa [b] at k)))
    fun b => pure (by rwa [b] at k))

theorem lengthCode {Q} (n : w.h.evexB → p.stage ≠ .bare) (k : Q (lengthOf w.h w.m) p) :
    Yields w DecodeM.lengthCode p Q :=
  bind (hasEmbeddedRounding n (ite (fun e => pure (by rwa [lengthOf, e] at k))
    fun e => map (head fun _ => by rwa [lengthOf, e] at k)))

theorem embedded {meaning Q} (n : p.stage ≠ .bare) (yes : Rounds w → ∀ x, Q (meaning x) p)
    (no : Q .mxcsr p) : Yields w (Field.embedded meaning) p Q :=
  bind (hasEmbeddedRounding (fun _ => n) (ite (fun e => bind (consume (map (head fun _ =>
    yes ((Bool.and_eq_true_iff.1 e).imp_right eq_of_beq) _)))) fun _ => pure no))

theorem operand64 {Q} (k : Q (w.d.is64Bit && w.h.w) p) : Yields w DecodeM.operand64 p Q :=
  bind (long (map (head fun _ => k)))

theorem opSize {Q} (a : Gives w sizeSlots (Encode.opSize .b16) 0 → Q .b16 p)
    (b : Gives w sizeSlots (Encode.opSize .b32) 0 → Q .b32 p)
    (c : w.d.is64Bit → w.h.w → Q .b64 p) : Yields w DecodeM.opSize p Q := by
  refine bind (dialect (bind (head fun _ => map (operand64 ?_))))
  split
  · exact (Bool.and_eq_true_iff.1 ‹_›).elim c
  split <;> rename_i e
  · exact a (.size (by revert e; cases w.h.prefix66 <;> cases w.d.mode.codeSize <;> decide))
  · exact b (.size (by revert e; cases w.h.prefix66 <;> cases w.d.mode.codeSize <;> decide))

theorem addressSize {Q} (k : Q (addressSizeOf w.d w.h.prefix67) p) :
    Yields w DecodeM.addressSize p Q := by
  intro s bs a s' bs' t e
  rw [run_addressSize] at e; cases e
  exact ⟨_, t, by rw [t.dialect, t.head]; exact k⟩

theorem segFor {base Q} (k : Q (w.h.seg.getD (DecodeM.usualSeg base)) p) :
    Yields w (DecodeM.segFor base) p Q := map (head fun _ => k)

theorem regNumber {Q} (n : p.stage ≠ .bare) (k : ∀ x, Within x w.h.r → Q x p) :
    Yields w Field.regNumber p Q :=
  bind (peek n (map (head fun _ => k _ (joined _ _ w.parsed.tidy.r))))

theorem rmNumber {Q} (n : p.stage ≠ .bare) (k : Q (w.m.field 0 3 + w.h.b) p.sawModrm) :
    Yields w Field.rmNumber p Q := bind (modrm n (map (head fun _ => k)))

theorem opcodeNumber {Q} (k : Q (w.h.opcode.field 0 3 + w.h.b) p) :
    Yields w Field.opcodeNumber p Q := bind (head fun _ => map (head fun _ => k))

theorem vvvvNumber {Q} (k : ∀ n, n < 32 → VvvvOk w (.vec n) → Q n p) :
    Yields w Field.vvvvNumber p Q :=
  bind (consume (bind (consume (bind (head fun _ => bind (head fun _ =>
    map (long (VvvvOk.read.elim (k _)))))))))

theorem registerOnly {m Q} (n : p.stage ≠ .bare) (k : OnRegister w → Yields w m p Q) :
    Yields w (Field.registerOnly m) p Q :=
  bind (map (peek n (bind (require fun e => k (eq_of_beq e)))))

theorem gpr {m Q} (x : Yields w m p fun n q => n < 32 ∧
    ∀ g, Gpr.number g = n → (Encode.gpr g).fits w.d w.h → Q g q) : Yields w (Field.gpr m) p Q :=
  bind (x.mono fun n _ ⟨lt, k⟩ => bind (dialect (bind (require fun e => pure
    (k _ (number_ofNumber n lt) (by rw [Encode.gpr, number_ofNumber n lt]; exact e))))))

theorem byteRegs (d h) : ∀ n < 32,
    let g : Reg .b8 := ((if h.rex then none else List.lookup n
      [(4, HighByte.ah), (5, .ch), (6, .dh), (7, .bh)]).map .high).getD (.low (Gpr.ofNumber n))
    (register g).number = n ∧ (register g).fits d h := by
  intro n lt
  by_cases k : n / 4 = 1
  · obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    all_goals cases e : h.rex <;> exact ⟨rfl, by first | exact e | exact congrArg (!·) e⟩
  · have : (n == 4) = false ∧ (n == 5) = false ∧ (n == 6) = false ∧ (n == 7) = false := by
      simp; omega
    simp [List.lookup, this, register, number_ofNumber n lt, k, RegField.number, RegField.fits]

theorem register {m} {Q : Reg sz → Spot → Prop} (x : Yields w m p fun n q => n < 32 ∧
    ∀ g, (register g).number = n → (register g).fits w.d w.h → Q g q) :
    Yields w (Field.register sz m) p Q := by
  cases sz
  · exact bind (x.mono fun n _ ⟨lt, k⟩ => bind (head fun _ => pure
      ((byteRegs w.d w.h n lt).elim (k _))))
  all_goals exact map (gpr (x.mono fun _ _ ⟨lt, k⟩ => ⟨lt, fun g => k (.low g)⟩))

theorem belowEight {m Q} (x : Yields w m p fun n => Q (Bits.ofNat 3 n)) :
    Yields w (Field.belowEight m) p Q :=
  bind (x.mono fun _ _ k => bind (head fun _ => bind (amd (bind (require fun _ =>
    bind (mayRejectUnless fun _ => pure k))))))

theorem maskOrTileReg {Q} (n : p.stage ≠ .bare) (k : ∀ x, Q x p) :
    Yields w Field.maskOrTileReg p Q :=
  bind (regNumber n fun _ _ => bind (dialect (bind (belowEight (pure
    (bind (mayRejectUnless fun _ => pure (k _))))))))

theorem maskField {Q} (k : ∀ x, Gives w [.mask] (mergeMask x) 0 → Q x p) :
    Yields w Field.maskField p Q :=
  bind (consume (map (head fun _ => k _ (.maskBits fun e c => e (by simp only [c]; rfl)))))

theorem apxBit {g on Q} (yes : on = true → w.d.cpu.has .apxNciNddNf → Q true p) (no : Q false p) :
    Yields w (Field.apxBit g on) p Q :=
  ite (fun e => bind (has (bind (require fun a => bind (consume (pure (yes e a)))))))
    fun _ => pure no

theorem nd {Q} (yes : Gives w [.nd] Encode.nd 0 → Q true p) (no : Q false p) :
    Yields w Field.nd p Q :=
  bind (head fun _ => apxBit
    (fun e a => yes ((Gives.ndBit e).needing (c := .holds (.has _)) ⟨rfl, a⟩ rfl)) no)

theorem nf {Q} (yes : Gives w [.mask] Encode.nf 0 → Q true p) (no : Q false p) :
    Yields w Field.nf p Q :=
  bind (head fun _ => apxBit (fun e a => yes ((Gives.maskBits (x := some 4#3)
    fun n c => n ((eq_of_beq e).symm.trans c)).needing (c := .holds (.has _)) ⟨rfl, a⟩ rfl)) no)

theorem unsigned {n Q} (k : ∀ v : Bits 64, (v.zext n).zext 64 = v → Q v (p.sawImm (n / 8))) :
    Yields w (DecodeM.parse (Parser.unsigned n)) p Q := by
  intro s bs a s' bs' t e
  rw [run_parse] at e
  obtain ⟨x, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a, l⟩ := unsigned_complete c
  exact ⟨_, At.take t (length_toBytes _ ▸ l), k _ a⟩

theorem signed {n bits Q} (le : bits ≤ n) (le' : n ≤ 64) (k : ∀ (v : Bits 64) j,
    Gives w immSlots (Encode.signed bits (v.zext n)) j → Q v (p.sawImm j)) :
    Yields w (DecodeM.parse (Parser.signed bits)) p Q := by
  intro s bs a s' bs' t e
  rw [run_parse] at e
  obtain ⟨x, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨xs, a, l⟩ := signed_complete le le' c
  exact ⟨_, At.take t l, k _ _ (by rw [Encode.signed, a]; exact .bytes (Nat.le_refl _))⟩

theorem imm8 {Q} (k : ∀ b, Q b (p.sawImm 1)) : Yields w Field.imm8 p Q :=
  map (unsigned fun _ _ => k _)

theorem controlByte {d n Q} (k : ∀ b, Q b (p.sawImm 1)) : Yields w (Field.controlByte d n) p Q :=
  bind (imm8 fun _ => bind (reservedIf (pure (k _))))

end Yields

abbrev Seen.size (w : Seen) : Size16Up := addressSizeOf w.d w.h.prefix67
abbrev Seen.state (w : Seen) : List PrefixField → DecodeState :=
  .mk w.d { w.h with modrm := some w.m } w.v.tuple none

theorem Seen.tidy {u} : Tidy (w.state u).head := { w.parsed.tidy with }

/-- The address was read from `n` bytes. -/
def Found (w : Seen) (A : ModrmAddress) (n : Nat) : Prop :=
  ¬OnRegister w ∧ ∃ u s bs rest, run (addressParser w.size) (w.state u) bs = some ((A, s), rest) ∧
    n = bs.length - rest.length

variable {A : ModrmAddress} {n : Nat}

theorem Written.short {o bs rest e a b} (x : Written o bs rest e a b) :
    ∃ rb, o = some rb ∧ rb.rest.length ≤ bs.length - rest.length :=
  let ⟨rb, e, l, _⟩ := x; ⟨rb, e, Nat.le_sub_of_add_le l⟩

theorem Written.exact {o bs rest e a b} (x : Written o bs rest e a b) (k : e) :
    ∃ rb, o = some rb ∧ rb.rest.length ≤ bs.length - rest.length ∧ rb.modBits = a ∧ rb.rm = b :=
  let ⟨rb, e, l, y⟩ := x; ⟨rb, e, Nat.le_sub_of_add_le l, y k⟩

theorem Found.mem {sib} (f : Found w A n) (k : sib = true → w.m.field 0 3 = 4) :
    baseOf (originOf w.h.x4 A) = A.base ∧
      RmOk w false w.size (.mem (originOf w.h.x4 A) A.disp sib) n := by
  obtain ⟨r, u, s, bs, rest, e, rfl⟩ := f
  obtain ⟨-, a, b, c, x⟩ := address_complete rfl r w.scale w.tidy
    (fun e => Yields.narrow (short_of_b16 e)) e sib
  exact ⟨a, rfl, b, c, nofun, (x _ ⟨rfl, Nat.zero_le _, k⟩).short, fun _ _ => beq_false_of_ne r,
    fun _ _ => (x _ ⟨rfl, Nat.le_refl _, both k eq_of_beq⟩).exact
      ⟨rfl, by cases sib; rfl; exact (beq_of_eq (k rfl)).symm⟩⟩

theorem Found.vsib (f : Found w A n) (wide : w.size ≠ .b16) (k : w.m.field 0 3 = 4) :
    RmOk w false w.size
      (.vsib A.base (Bits.ofNat 5 (A.index.getD 0 + w.h.v4)).toNat A.scale A.disp) n := by
  obtain ⟨r, u, s, bs, rest, e, rfl⟩ := f
  obtain ⟨-, a, b, c, x⟩ := vsib_complete rfl r w.scale w.tidy wide k e A.scale
    (Bits.ofNat 5 (A.index.getD 0 + w.h.v4)).toNat
  refine ⟨rfl, a, ?_, the (.index b), (x _ ⟨rfl, Nat.zero_le _, fun _ => k⟩).short,
    fun _ _ => beq_false_of_ne r, fun _ _ => (x _ ⟨rfl, Nat.le_refl _, fun _ => k⟩).exact rfl⟩
  have := w.parsed.tidy.x; have := w.parsed.tidy.x4; have := w.parsed.tidy.v4
  simp only [RmField.indexNumber, Within, bit3, bit4, BitVec.toNat_ofNat] at c ⊢
  omega

namespace Yields

theorem parseAddress {Q} (r : ¬OnRegister w) (k : ∀ A j, Found w A j → Q A ⟨.modrm, n + j⟩) :
    Yields w (addressParser w.size) ⟨.modrm, n⟩ Q := by
  intro ⟨d, h, t, a, u⟩ bs A s' rest ⟨t1, t2, t3, t4, t5, t6⟩ e
  rw [t5.resolve_right fun x => nomatch x.2.1] at t2
  cases t1; cases t2; cases t3; cases t4 nofun
  obtain ⟨rfl, -, -, -, x⟩ := address_complete rfl r w.scale w.tidy
    (fun e => Yields.narrow (short_of_b16 e)) e false
  obtain ⟨_, -, le, -⟩ := x ⟨_, 0, false⟩ ⟨rfl, Nat.zero_le _, nofun⟩
  exact ⟨_, ⟨rfl, rfl, rfl, fun _ => rfl, .inl rfl, by simp only at t6 ⊢; omega⟩,
    k A _ ⟨r, u, _, bs, rest, e, rfl⟩⟩

theorem keepAddress {Q} (k : Q () ⟨.address, n⟩) :
    Yields w (DecodeM.change fun d => { d with address := some A }) ⟨.modrm, n⟩ Q := by
  intro s bs a s' bs' t e
  rw [run_change] at e; cases e
  exact ⟨⟨.address, n⟩, ⟨t.1, t.2, t.3, absurd rfl, t.5.imp_right (nomatch ·.2.1), t.6⟩, k⟩

theorem fresh {Q} (c : p.stage ≠ .address) (k : ∀ s, s.address = none → Q s p) :
    Yields w DecodeM.state p Q := by
  intro s bs a s' bs' t e
  rw [run_state] at e; cases e
  exact ⟨_, t, k _ (t.fresh c)⟩

theorem modrmAddress {Q} (f : Early p) (k : ∀ A n, Found w A n → Q A (p.sawRm n)) :
    Yields w DecodeM.modrmAddress p Q := by
  have c : p.stage ≠ .address := fun h => by simp [Early, h] at f
  refine bind (fresh c fun s e => ?_)
  rw [e]
  refine bind (map (modrm f.open (bind (require fun r => bind (consume (bind (addressSize ?_)))))))
  have y := parseAddress (n := p.spent) (by simpa using r) (Q := fun A q =>
    Yields w (do DecodeM.change fun d => { d with address := some A }; return A) q Q)
    fun A j x => bind (keepAddress (pure (k A j x)))
  rw [Spot.sawModrm, if_neg c]
  exact ite (fun z => bind (by rwa [addressParser, z] at y))
    fun z => bind (by rwa [addressParser, z] at y)

theorem mem {Q} (f : Early p) (k : ∀ x d n, (∀ sib, (sib = true → w.m.field 0 3 = 4) →
    RmOk w false w.size (.mem x d sib) n) →
      Q ⟨w.h.seg.getD (DecodeM.usualSeg (baseOf x)), x, d, w.size⟩ (p.sawRm n)) :
    Yields w DecodeM.mem p Q :=
  bind (modrmAddress f fun _ _ x => bind (head fun _ => bind (segFor (map (addressSize (by
    have := k _ _ _ fun _ c => (x.mem c).2
    rwa [(x.mem (sib := false) nofun).1] at this))))))

end Yields
end X86.Encode
