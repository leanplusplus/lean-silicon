-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsAddress

/-! Readers of registers. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size} {f : Form} {c : Ctx f} {p q : Pos} {g : RegField}

theorem fitting (c : Ctx f) :
    f.reg.fits c.d c.h ∧ f.rm.register.fits c.d c.h ∧ f.vvvv.fits c.d c.h := by
  have := c.valid
  simp only [Form.valid, Bool.and_eq_true, List.all_cons] at this
  simp only [this, and_self]

theorem low_upper {n} (lt : n < 32) : n % 8 + upper n = n := by simp only [upper, bit3, bit4]; omega

theorem register_lt (r : Reg sz) : (register r).number < 32 := by
  cases r with
  | low r => simp only [register]; split <;> (try split) <;> exact gpr_lt r
  | high r => cases r <;> decide

theorem register_base (r : Reg sz) :
    (RmField.reg (register r)).baseNumber = (register r).number := by
  cases r <;> simp only [register] <;> (repeat' split) <;> rfl

theorem three_lt (v : Bits 3) : v.toNat < 32 := Nat.lt_trans v.isLt (by decide)
theorem ofNat_toNat {n} (v : Bits n) : Bits.ofNat n v.toNat = v := by simp [Bits.toNat]

namespace Reads

/-- ModRM holds the whole operand. -/
theorem rmByte (e : f.rm = .reg g) (lt : g.number < 32) : Reads c DecodeM.modrm p c.m p.sawRm := by
  obtain ⟨-, -, r, n⟩ := c.notMem (by rw [e]; rfl)
  have : .x4 ∉ c.h.setFields := by
    have : bit4 f.rm.indexNumber = 0 := by
      rw [e]; cases g <;> simp [RmField.indexNumber, bit4, RegField.number] at * <;> omega
    simp [Head.setFields, Form.head, this]
  have x := (modrm (c := c) (p := p) (by rw [e]; rfl)).skip this
  obtain ⟨ph, u, i⟩ := p
  have : (Pos.sawRm ⟨ph, u, i⟩).uses = ((Pos.sawModrm ⟨ph, u, i⟩).use .x4).uses := by
    funext g; cases ph <;> cases g <;> first | rfl | exact Bool.or_true _
  simp only [Reads, Ctx.stateWith, Ctx.bytes, this, r, n] at x ⊢
  cases ph <;> exact x

theorem rm_low (c : Ctx f) (e : f.rm = .reg g) : c.m.field 0 3 = g.number % 8 := by
  rw [(c.notMem (by rw [e]; rfl)).2.1, e]; rfl

theorem head_x (e : f.rm = .reg g) (n) (k : (RmField.reg g).indexNumber = n := by rfl) :
    (c.state p).head.x = 8 * bit3 n := by rw [← k, ← e]; rfl

theorem regNumber (e : f.reg = g) (b : f.rm.bare = false) (lt : g.number < 32) :
    Reads c Field.regNumber p g.number p.sawModrm :=
  (modrm b).bind (head.map.to (by subst e; rw [regOf, c.digit]; exact low_upper lt))

theorem rmNumber (e : f.rm = .reg g) (lt : g.number < 32) :
    Reads c Field.rmNumber p (g.number % 8 + upper (RmField.reg g).baseNumber) p.sawRm :=
  (rmByte e lt).bind (head.map.to (by rw [rmOf, rm_low c e, ← e]; rfl))

theorem registerOnly {m : DecodeM α} {a} (e : f.rm = .reg g) (h : Reads c m p.sawModrm a q) :
    Reads c (do DecodeM.require (← DecodeM.isRegister); m) p a q :=
  (isRegister (by rw [e]; rfl)).bind ((require (by rw [e]; rfl)).bind h)

theorem vvvvNumber (e : f.vvvv = g) (lt : g.number < 32) :
    Reads c Field.vvvvNumber p g.number ((p.use .vvvv).use .v4) :=
  consume.bind <| consume.bind <| head.bind <| head.bind <| long.map.to <| by
    have := c.valid
    cases h : c.d.is64Bit <;> simp_all [Form.valid, headValid, Ctx.stateWith, Form.head, bit4] <;>
      omega

theorem gpr {m r} (fit : (Encode.gpr r).fits c.d c.h) (x : Reads c m p (Gpr.number r) q) :
    Reads c (Field.gpr m) p r q :=
  x.bind (dialect.bind ((require fit).bind (pure.to (ofNumber_number r))))

theorem register {m} {r : Reg sz} (fit : (Encode.register r).fits c.d c.h)
    (x : Reads c m p (Encode.register r).number q) : Reads c (Field.register sz m) p r q := by
  cases sz
  · refine x.bind (head.bind ?_)
    rw [show (c.state q).head.rex = c.h.rex from rfl]
    cases h : c.h.rex <;> cases r <;> rename_i r <;> cases r <;>
      first | exact pure | (simp [Encode.register, RegField.fits, Gpr.number, h] at fit)
  all_goals cases r; exact map (gpr fit x)

theorem rm_fits (c : Ctx f) (e : f.rm = .reg g) : g.fits c.d c.h := by
  have := (fitting c).2.1; rwa [e] at this

theorem rmGpr {r} (e : f.rm = .reg (Encode.gpr r)) : Reads c Field.rmGpr p r p.sawRm :=
  gpr (rm_fits c e) ((rmNumber e (gpr_lt r)).to (low_upper (gpr_lt r)))

theorem onlyGpr {r} (e : f.rm = .reg (Encode.gpr r)) :
    Reads c (Field.gpr (Field.registerOnly Field.rmNumber)) p r p.sawRm :=
  gpr (rm_fits c e) (registerOnly e ((rmNumber e (gpr_lt r)).to (low_upper (gpr_lt r))))

theorem vvvvGpr {r} (e : f.vvvv = Encode.gpr r) :
    Reads c Field.vvvvGpr p r ((p.use .vvvv).use .v4) :=
  gpr (e ▸ (fitting c).2.2) (vvvvNumber e (gpr_lt r))

theorem belowEight {m} {v : Bits 3} (x : Reads c m p v.toNat q) :
    Reads c (Field.belowEight m) p v q :=
  have e : v.toNat <ᵇ 8 := ltb_iff.2 v.isLt
  x.bind <| head.bind <| dialect.map.bind <| (require (congrArg (· || _) e)).bind <|
    (yes e pure).bind (pure.to (ofNat_toNat v))

theorem rmBits {v : Bits 3} (e : f.rm = .reg (.plain v.toNat)) :
    Reads c (Field.threeBits 0) p v p.sawRm :=
  (rmByte e (three_lt v)).map.to (BitVec.eq_of_toNat_eq ((rm_low c e).trans
    (Nat.mod_eq_of_lt v.isLt)))

end Reads

theorem form_reg (e : f.operands.reg = some g) : f.reg = g := by rw [Form.reg, e]; rfl
theorem form_rm {x} (e : f.operands.rm = some x) : f.rm = x := by rw [Form.rm, e]; rfl
theorem form_vvvv (e : f.operands.vvvv = some g) : f.vvvv = g := by rw [Form.vvvv, e]; rfl

namespace Puts
variable {m : DecodeM α} {a : α}

theorem ofReg (h : ∀ {f} (c : Ctx f) p, f.reg = g → f.rm.bare = false → Reads c m p a p.sawModrm) :
    Puts regSlots m a (inReg g) := of afterModrm [] ⟨rfl, rfl, rfl⟩ rfl fun c p k =>
  h c p (form_reg (congrArg (·.reg) k.same)) (k.modrm rfl)

theorem ofRm (h : ∀ {f} (c : Ctx f) p, f.rm = .reg g → Reads c m p a p.sawRm) :
    Puts inRmSlots m a (inRm g) := of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun c p k =>
  h c p (form_rm (congrArg (·.rm) k.same))

theorem ofVvvv (h : ∀ {f} (c : Ctx f) p, f.vvvv = g → Reads c m p a ((p.use .vvvv).use .v4)) :
    Puts [.vvvv] m a (inVvvv g) := of id [.v4, .vvvv] ⟨rfl, rfl, rfl⟩ rfl fun c p k =>
  h c p (form_vvvv (congrArg (·.vvvv) k.same))

theorem ofOpcode (lt : g.number < 32) (h : ∀ {f} (c : Ctx f) p, g.fits c.d c.h →
    Reads c Field.opcodeNumber p g.number p → Reads c m p a p) :
    Puts [.rm, .low, .low8] m a (inOpcode g) := by
  have : ∀ n < 8,
      marked [.rm, .low, .low8] { blank with rm := some (.inOpcode (.plain 0)), low := n } := by
    decide
  refine of id [] ⟨rfl, rfl, this _ (Nat.mod_lt _ (by decide))⟩ rfl fun {f} c p k => ?_
  have e : f.rm = .inOpcode g := form_rm (congrArg (·.rm) k.same)
  have fit := (fitting c).2.1
  refine h c p (by rwa [e] at fit) (Reads.head.bind (Reads.head.map.to ?_))
  have : f.opcode % 8 = 0 := k.low
  have := low_upper lt
  rw [show (c.state p).head.opcode = byte (f.opcode + g.number % 8) from k.opcode, field_byte,
    show (c.state p).head.b = upper g.number from congrArg upper (congrArg (·.baseNumber) e)]
  omega

theorem skipOperand_register : Puts inRmSlots skipOperand () anyRegister := ofRm fun c _ e =>
  ((Reads.rmByte e (by decide)).map.to (b := true) (by simp [c.notMem (by rw [e]; rfl)])).bind .pure

theorem reg {r : Reg sz} : Puts regSlots Field.reg r (Encode.reg r) := ofReg fun c _ e b =>
  .register (e ▸ (fitting c).1) (.regNumber e b (register_lt r))
theorem regGpr {r} : Puts regSlots Field.regGpr r (Encode.regGpr r) := ofReg fun c _ e b =>
  .gpr (e ▸ (fitting c).1) (.regNumber e b (gpr_lt r))
theorem rmGpr {r} : Puts inRmSlots Field.rmGpr r (Encode.rmGpr r) := ofRm fun _ _ => .rmGpr
theorem onlyGpr {r} :
    Puts inRmSlots (Field.gpr (Field.registerOnly Field.rmNumber)) r (Encode.rmGpr r) :=
  ofRm fun _ _ => .onlyGpr
theorem opcodeGpr {r} : Puts [.rm, .low, .low8] Field.opcodeGpr r (Encode.opcodeGpr r) :=
  ofOpcode (gpr_lt r) fun _ _ => .gpr
theorem vvvvGpr {r} : Puts [.vvvv] Field.vvvvGpr r (Encode.vvvvGpr r) := ofVvvv fun _ _ => .vvvvGpr
theorem rmReg {r : Reg sz} : Puts inRmSlots Field.rmReg r (Encode.rmReg r) := ofRm fun c _ e =>
  .register (Reads.rm_fits c e) <| .registerOnly e <| (Reads.rmNumber e (register_lt r)).to <| by
    rw [register_base, low_upper (register_lt r)]
theorem opcodeReg {r : Reg sz} : Puts [.rm, .low, .low8] Field.opcodeReg r (Encode.opcodeReg r) :=
  ofOpcode (register_lt r) fun _ _ => .register

theorem vectorGpr : {r : _} → Puts inRmSlots Field.vectorGpr r (Encode.vectorGpr r)
  | .mem _ => impossible rfl
  | .reg r => ofRm fun c p e => (Reads.onlyGpr e).bind <| Reads.head.bind <|
    Reads.dialect.map.map.to <| by
      rw [show (c.state p.sawRm).head.x = 0 from Reads.head_x e 0]; simp
  | .anyRsp => of (fun _ => .address) [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c p k =>
    have e : f.rm = .reg (.vec 20) := form_rm (congrArg (·.rm) k.same)
    (Reads.gpr (r := .rsp) rfl (.registerOnly e (.rmNumber e (by decide)))).bind <|
      Reads.head.bind <| Reads.dialect.map.map.to <| by
        rw [Reads.head_x e 8,
          show ((c.state _).head.encoding == .evex) = true from Reads.rm_fits c e,
          show c.d.cpu.hasQuirk .amdEncodings from k.first]; rfl

theorem vecReg {v} : Puts regSlots Field.vecReg v (Encode.vecReg v) := ofReg fun c _ e b => by
  refine ((Reads.regNumber e b v.isLt).bind (Reads.head.map.to ?_)).map.to (ofNat_toNat v)
  have := (fitting c).1
  have := v.isLt
  simp_all [RegField.fits, RegField.number, Ctx.stateWith, Form.head]
  split <;> simp_all [Bits.toNat] <;> omega

theorem vvvvVec {v} : Puts [.vvvv] Field.vvvvVec v (Encode.vvvvVec v) := ofVvvv fun _ _ e =>
  (Reads.vvvvNumber e v.isLt).map.to (ofNat_toNat v)

theorem vecRm {v} : Puts inRmSlots Field.vecRm v (Encode.vecRm v) := ofRm fun c _ e => by
  refine (Reads.registerOnly e (Reads.head.bind ((Reads.rmNumber e v.isLt).map.to ?_))).map.to
    (ofNat_toNat v)
  have := Reads.rm_fits c e
  have := v.isLt
  simp_all [RegField.fits, RegField.number, Ctx.stateWith, Form.head, RmField.baseNumber,
    RmField.indexNumber, upper, bit3, bit4]
  split <;> simp_all [Bits.toNat] <;> omega

theorem digit {n} {k : Nat → DecodeM α} (e : k (n % 8) = Pure.pure a) :
    Puts regSlots (do k ((← modrm).field 3 3)) a (inReg (.plain n)) := ofReg fun c _ r b =>
  (Reads.modrm b).bind (by rw [c.digit, r]; exact e ▸ .pure)

theorem regBits {v : Bits 3} : Puts regSlots (Field.threeBits 3) v (inReg (.plain v.toNat)) :=
  ofReg fun c _ e b => (Reads.modrm b).map.to
    (BitVec.eq_of_toNat_eq (c.digit.trans (e ▸ Nat.mod_eq_of_lt v.isLt)))
theorem rmBits {v : Bits 3} : Puts inRmSlots (Field.threeBits 0) v (inRm (.plain v.toNat)) :=
  ofRm fun _ _ => .rmBits
theorem mmxRm {v} : Puts inRmSlots Field.mmxRm v (Encode.mmxRm v) := ofRm fun _ _ e =>
  .registerOnly e (Reads.rmBits e).map

theorem maskOrTileReg {v : Bits 3} :
    Puts regSlots Field.maskOrTileReg v (inReg (.plain v.toNat)) := ofReg fun _ _ e b =>
  have lt : v.toNat < 16 := Nat.lt_trans v.isLt (by decide)
  (Reads.regNumber e b (three_lt v)).bind <| Reads.dialect.bind <|
    (Reads.belowEight (v := v) (Reads.pure.to (by split; exact Nat.mod_eq_of_lt lt; rfl))).bind
      (Reads.yes (ltb_iff.2 lt) .pure).map

theorem vvvvBits {v : Bits 3} :
    Puts [.vvvv] (Field.belowEight Field.vvvvNumber) v (inVvvv (.plain v.toNat)) :=
  ofVvvv fun _ _ e => .belowEight (.vvvvNumber e (three_lt v))

theorem maskRm {v} : Puts inRmSlots Field.maskRm v (Encode.maskRm v) := ofRm fun c _ e =>
  .map <| .belowEight <| .registerOnly e <| (Reads.rmByte e (three_lt _)).map.to
    ((Reads.rm_low c e).trans (Nat.mod_eq_of_lt v.number.isLt))

theorem maskPair {v} : Puts regSlots Decode.maskPair v (Encode.maskPair v) := by
  have : (v ++ 0#1).toNat = 2 * v.toNat ∧ Bits.slice (v ++ 0#1) 1 2 = v := by revert v; decide
  rw [Encode.maskPair, ← this.1]
  exact maskOrTileReg.map.map.to this.2

theorem tileRm {v} : Puts inRmSlots Decode.tileRm v (Encode.tileRm v) := ofRm fun _ _ e =>
  .map <| .belowEight <| .registerOnly e <|
    (Reads.rmNumber e (three_lt _)).to (low_upper (three_lt _))

theorem evexTileRm {v} : Puts inRmSlots Decode.evexTileRm v (Encode.evexTileRm v) :=
  ofRm fun _ _ e => .bind (.belowEight <| .registerOnly e <|
      ((Reads.rmNumber e (three_lt _)).to (low_upper (three_lt _))).map.to
        (Nat.mod_eq_of_lt (Nat.lt_trans v.number.isLt (by decide)))) <|
    Reads.head.bind (Reads.yes (congrArg (· == 0) (Reads.head_x e 0)) .pure).map

theorem rowInReg : {v : _} → Puts [.vvvv] Decode.rowInReg v (Encode.rowInReg v)
  | .imm _ => impossible rfl
  | .reg (.low r) => by
    rw [Encode.rowInReg]
    cases lt : Gpr.number r <ᵇ 16
    · exact vvvvGpr.bind (impossible (T := []) rfl) rfl
    · refine ofVvvv fun c _ e => (Reads.vvvvGpr e).bind <| Reads.head.bind (Reads.yes ?_ .pure).map
      simp only [Ctx.stateWith, Form.head, e]
      cases r <;> first | rfl | cases lt

theorem registerPair {a b} :
    Puts (.nd :: .vvvv :: inRmSlots) Decode.registerPair (a, b) (Encode.registerPair a b) := by
  unfold Encode.registerPair
  cases e : a != .rsp && b != .rsp <;>
    refine of (fun _ => .address) [.v4, .vvvv, .nd] ⟨rfl, rfl, rfl⟩ rfl fun c p k => ?_
  · cases k.first
  refine Reads.consume.bind <| (Reads.vvvvGpr (form_vvvv (congrArg (·.vvvv) k.same))).bind <|
    (Reads.rmGpr (form_rm (congrArg (·.rm) k.same))).bind <| Reads.head.bind (Reads.require ?_).map
  rw [show (c.state _).head.nd = true from congrArg (·.nd) k.same]; exact e

theorem dfv {g} : Puts [.mask, .vvvv] Decode.dfv g (Encode.dfv g) := by
  unfold Encode.dfv
  split; rotate_left; · exact impossible rfl
  rename_i code e
  refine of id [.v4, .vvvv, .aaa] ⟨rfl, rfl, rfl⟩ rfl fun c p k => Reads.consume.bind <|
    (Reads.vvvvNumber (form_vvvv (congrArg (·.vvvv) k.same)) (Nat.sub_lt_succ ..)).bind <|
      Reads.head.map.to ?_
  rw [show (c.state _).head.aaa = Bits.ofNat 3 code from congrArg (·.mask.getD 0#3) k.same]
  obtain ⟨x, a, b, c, d⟩ := g
  clear k
  cases x <;> (try cases ‹Cond›) <;> cases e <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem segReg {s} : Puts regSlots Decode.segReg s (Encode.segReg s) := by
  cases s <;> exact digit (k := fun n => orInvalid [Seg.es, .cs, .ss, .ds, .fs, .gs][n]?) rfl
theorem loadableSeg {s} : Puts regSlots Decode.loadableSeg s (Encode.loadableSeg s) := by
  cases s <;> exact digit (k := fun n => orInvalid (List.lookup n _)) rfl

theorem x87Opcode {v} : Puts [.recorded, .modrm] Decode.x87Opcode v (Encode.x87Opcode v) :=
  of afterModrm [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k => Reads.head.bind <|
    (Reads.modrm (k.modrm rfl)).map.to (c.recorded (k.modrm rfl) v (congrArg (·.recorded) k.same))

theorem controlReg {r} : Puts (.lock :: regSlots) Decode.controlReg r (Encode.controlReg r) := by
  cases r <;> exact of afterModrm [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    .bind (Reads.head.bind <| Reads.dialect.map.bind <| .no (congrArg (·.lock && _) k.same) <|
      .regNumber (form_reg (congrArg (·.reg) k.same)) (k.modrm rfl) (by decide)) .pure

theorem controlReg_locked : {r : _} →
    Puts (.lock :: regSlots) Decode.controlReg r (lockedControlReg r)
  | .cr0 | .cr2 | .cr3 | .cr4 => impossible rfl
  | .cr8 => of afterModrm [.lock] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k =>
    have e : f.reg = .plain 0 := form_reg (congrArg (·.reg) k.same)
    .bind (a := 8) (Reads.head.bind <| Reads.dialect.map.bind <|
      .yes (Bool.and_eq_true_iff.2 ⟨congrArg (·.lock) k.same, k.first⟩) <| Reads.consume.bind <|
        Reads.head.bind <|
      (Reads.yes (congrArg (upper ·.number == 0) e) .pure).bind <|
        (Reads.modrm (k.modrm rfl)).map.to (by rw [regOf, c.digit, e]; rfl)) .pure

theorem debugReg {v} : Puts regSlots Decode.debugReg v (Encode.debugReg v) := ofReg fun _ _ e b =>
  .belowEight (.regNumber e b (three_lt v))

end Puts
end X86.Encode
