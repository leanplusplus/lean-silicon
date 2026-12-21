-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.GeneralField
public import X86.Encode.SimdField
public import X86.Encode.SystemField
public import X86.Proofs.Encode.Yields

/-! Single fields that can be written. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {sz : Size} {w : Seen} {T U : Slots}
variable {o : Operands} {n : Nat} {r : RegField} {l : Bool} {s : Size16Up}

def byteSlots : Slots := [.size, .w, .low, .low2]
def opcodeSlots : Slots := [.rm, .low, .low8]
def roundSlots : Slots := [.rounding, .static, .modrm]

abbrev OnRegister (w : Seen) : Prop := w.m.field 6 2 = 3
abbrev Rounds (w : Seen) : Prop := w.h.evexB ∧ OnRegister w

theorem the {α} {a : α} {P : α → Prop} (k : P a) : ∀ x, some a = some x → P x
  | _, rfl => k

theorem joined (m : Byte) (lo) {r} (t : r % 8 = 0 ∧ r < 32) : Within (m.field lo 3 + r) r := by
  simp only [Within, bit3, bit4, field_eq]; omega

theorem low_bits (m : Byte) {r} (t : r % 8 = 0 ∧ r < 32) : (m.field 0 3 + r) % 8 = m.field 0 3 ∧
    (m.field 0 3 + r) % 16 % 8 = m.field 0 3 := by have := field_lt m 0; omega

theorem evex_of (e : w.h.aaa ≠ 0#3 ∨ w.h.z ∨ w.h.evexB) : w.h.encoding = .evex :=
  Decidable.byContradiction fun n => by simp [evexOnly n] at e

namespace RmOk

theorem reg (f : r.fits w.d w.h) (b : Within (RmField.reg r).baseNumber w.h.b)
    (x : Within (RmField.reg r).indexNumber (w.h.x + w.h.x4))
    (k : l = false → OnRegister w ∧ r.number % 8 = w.m.field 0 3) : RmOk w l s (.reg r) 0 :=
  ⟨f, b, x, nofun, ⟨_, rfl, Nat.le_refl _⟩, fun e _ => beq_of_eq (k e).1,
    fun e _ => ⟨_, rfl, Nat.le_refl _, (k e).1.symm, (k e).2⟩⟩

theorem small (lt : n < 8) (k : l = false → OnRegister w ∧ n = w.m.field 0 3) :
    RmOk w l s (.reg (.plain n)) 0 :=
  reg rfl (within_low lt _) (within_low (Nat.succ_pos 7) _)
    fun e => ⟨(k e).1, (Nat.mod_eq_of_lt lt).trans (k e).2⟩

theorem register {g : Reg sz} (f : (register g).fits w.d w.h)
    (e : (register g).number = w.m.field 0 3 + w.h.b) (k : l = false → OnRegister w) :
    RmOk w l s (.reg (register g)) 0 := by
  have : (RmField.reg (Encode.register g)).baseNumber = (Encode.register g).number ∧
      (RmField.reg (Encode.register g)).indexNumber = 0 := by
    cases g <;> simp only [Encode.register] <;> (repeat' split) <;> exact ⟨rfl, rfl⟩
  exact reg f (this.1 ▸ e ▸ joined _ _ w.parsed.tidy.b) (this.2 ▸ within_low (Nat.succ_pos 7) _)
    fun c => ⟨k c, e ▸ (low_bits _ w.parsed.tidy.b).1⟩

theorem vec (k : OnRegister w) : RmOk w l s (.reg (.vec (Bits.ofNat 5
    ((w.m.field 0 3 + w.h.b) % 16 + if w.h.encoding == .evex then 2 * w.h.x else 0)).toNat)) 0 := by
  have := w.parsed.tidy.x; have := w.parsed.tidy.x4; have := w.parsed.tidy.b
  have := field_lt w.m 0
  refine reg ?_ ?_ ?_ fun _ => ⟨k, ?_⟩ <;> cases b : w.h.encoding <;>
    simp [RegField.fits, RegField.number, RmField.baseNumber, RmField.indexNumber, Within, bit3,
      bit4, b] <;> omega

theorem anyRsp (k : OnRegister w) (e : 4 = w.m.field 0 3 + w.h.b) (v : w.h.encoding = .evex)
    (x : w.h.x ≠ 0) : RmOk w l s (.reg (.vec 20)) 0 := by
  have := w.parsed.tidy.x; have := w.parsed.tidy.x4; have := w.parsed.tidy.b
  refine reg (beq_of_eq v) (within_low (by decide) _) ?_ fun _ => ⟨k, ?_⟩ <;>
    simp only [RegField.number, RmField.indexNumber, Within, bit3, bit4] <;> omega

theorem opcode (f : r.fits w.d w.h) (b : Within r.number w.h.b) : RmOk w l s (.inOpcode r) 0 :=
  ⟨f, b, within_low (Nat.succ_pos 7) _, nofun, ⟨_, rfl, Nat.le_refl _⟩, nofun, nofun⟩

theorem anyMemory : RmOk w true s (.mem (.regs (some .rbx) none) 0#64 false) 0 :=
  ⟨rfl, within_low (by decide) _, within_low (by decide) _, nofun,
    by cases s <;> exact ⟨_, rfl, Nat.le_refl _⟩, nofun, nofun⟩

end RmOk

theorem RegOk.small (lt : n < 8) : RegOk w (.plain n) := ⟨rfl, within_low lt _⟩

theorem RegOk.vec (x : Within n w.h.r) :
    RegOk w (.vec (Bits.ofNat 5 (n % if w.h.rex2 then 16 else 32)).toNat) := by
  have v := w.parsed.valid
  have := w.parsed.tidy.legacy
  have : w.h.encoding ≠ .evex → w.h.rex2 = true ∨ w.h.r < 16 := by
    cases k : w.h.encoding <;> cases r : w.h.rex2 <;> simp_all [headValid, escapeValid]
  clear v
  cases a : w.h.rex2 <;> cases b : w.h.encoding <;>
    simp_all [RegOk, RegField.fits, RegField.number, Within, bit3, bit4] <;> omega

theorem VvvvOk.read : let n := if w.d.is64Bit then w.h.vvvv + w.h.v4 else (w.h.vvvv + w.h.v4) % 8
    n < 32 ∧ VvvvOk w (.vec n) := by
  have := w.parsed.tidy.vvvv; have := w.parsed.tidy.v4; have := w.parsed.vvvv
  have := w.parsed.v4; have := w.high
  cases e : w.d.is64Bit <;> cases e : w.h.encoding <;>
    simp_all [VvvvOk, RegField.fits, RegField.number, RegField.needsRex, bit4] <;> omega

theorem VvvvOk.small (x : VvvvOk w (.vec n)) : VvvvOk w (.plain (Bits.ofNat 3 n).toNat) := by
  refine ⟨rfl, ?_, fun e => ?_, fun _ => ?_, rfl⟩ <;> (try have := x.2.2.1 e) <;>
    simp only [RegField.number, bit4, BitVec.toNat_ofNat] at * <;> omega

theorem VvvvOk.index (lt : n < 16) :
    VvvvOk w (.vec ((Bits.ofNat 5 (n + w.h.v4)).toNat / 16 * 16)) := by
  have := w.parsed.tidy.v4; have := w.parsed.v4
  cases e : w.h.encoding <;>
    simp_all [VvvvOk, RegField.fits, RegField.number, RegField.needsRex, bit4] <;> omega

namespace Gives

theorem up (g : Gives w T o n) (k : widens none T U) : Gives w U o n :=
  g.widen (e := none) k nofun nofun

theorem needing {c} (g : Gives w T o n) (x : Granted w [] c) (e : marked [] (needing c)) :
    Gives w T ((needing c).merge o) n := n.zero_add ▸ (need x e).merge g rfl

theorem require {b} (e : b = true) : Gives w [] (require b) 0 := e ▸ blank

theorem size {s} (k : ((s == .b16) != (w.d.mode.codeSize == .b16)) → w.h.prefix66) :
    Gives w sizeSlots (opSize16or32 s) 0 := ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with size := the k }⟩

theorem wide (a : w.d.is64Bit) (b : w.h.w) : Gives w [.w] (opSize .b64) 0 :=
  needing (o := { Encode.blank with w := true })
    ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with wide := fun _ => b }⟩ (c := .holds .only64) ⟨rfl, a⟩ rfl

theorem lowBit : Gives w [.low, .low2] { Encode.blank with low := flag (w.h.opcode.bit 0) } 0 :=
  ⟨by cases w.h.opcode.bit 0 <;> exact ⟨rfl, rfl, rfl⟩,
    .start (by generalize w.h.opcode = c; revert c; decide)⟩

theorem cond : Gives w [.low, .low16] (cond (Field.condOf (w.h.opcode.field 0 4))) 0 :=
  ⟨by cases Field.condOf (w.h.opcode.field 0 4) <;> exact ⟨rfl, rfl, rfl⟩,
    .start (by generalize w.h.opcode = c; revert c; decide)⟩

theorem addressSize : Gives w [.addr] (addressSize (addressSizeOf w.d w.h.prefix67)) 0 := by
  have g : Gives w [.addr] { Encode.blank with addressSize := addressSizeOf w.d w.h.prefix67 } 0 :=
    ⟨⟨rfl, rfl, rfl⟩, { Ok.blank (n := 0) rfl with
      addr := the (by cases w.h.prefix67; exact absurd rfl; exact fun _ => rfl)
      rm := ⟨0, Nat.le_refl _, fun _ => nofun⟩ }⟩
  cases e : addressSizeOf w.d w.h.prefix67 <;> rw [e] at g
  · exact g.needing (c := .holds .not64) ⟨rfl, congrArg (!·) (short_of_b16 e)⟩ rfl
  · exact g
  · exact g.needing (c := .holds .only64) ⟨rfl, long_of_b64 e⟩ rfl

theorem dataSeg : Gives w [.seg] (dataSeg (w.h.seg.getD .ds)) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with seg := the rfl }⟩

theorem rep {x} (k : x ≠ .none → w.h.rep ≠ .none) : Gives w [.rep] (rep x) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with rep := the k }⟩

theorem noTrack (k : w.h.prefix3E ∧ w.h.seg.getD .ds = .ds) :
    Gives w [.noTrack] (tracking .noTrack) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with noTrack := fun _ => k }⟩

theorem lock {x} (k : x == .locked → w.h.lock) : Gives w [.lock] (lock x) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with lock := k }⟩

theorem length {x} (k : x.code = lengthOf w.h w.m) : Gives w [.length] (length x) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with length := the k }⟩

theorem recorded : Gives w [.recorded, .modrm] (x87Opcode (w.h.opcode.zext 3 ++ w.m)) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with recorded := the rfl }⟩

theorem reg (k : RegOk w r) : Gives w regSlots (inReg r) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with reg := the k }⟩

theorem vvvv (k : VvvvOk w r) : Gives w [.vvvv] (inVvvv r) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with vvvv := the k }⟩

theorem maskBits {x} (k : x.getD 0#3 ≠ 0#3 → w.h.aaa ≠ 0#3) :
    Gives w [.mask] { Encode.blank with mask := x } 0 :=
  ⟨⟨rfl, rfl, rfl⟩,
    { Ok.blank rfl with mask := fun e => evex_of (.inl (k (e.resolve_right nofun))) }⟩

theorem zeroing {x} (k : w.h.z) : Gives w maskSlots (masking (.zero x)) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with mask := fun _ => evex_of (.inr (.inl k)) }⟩

theorem rounding {x} (k : Rounds w) :
    Gives w roundSlots { Encode.blank with rounding := some x } 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with rounding := fun _ => k }⟩

theorem longest (k : Rounds w) : Gives w [.length] (Encode.length .v512) 0 :=
  length (by simp [lengthOf, k.1, k.2])

theorem ndBit (k : w.h.nd) : Gives w [.nd] { Encode.blank with nd := true } 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with nd := fun _ => k }⟩

theorem notMmx (k : isMmx w.h = false) : Gives w [.split] (Encode.needing .notMmx) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank rfl with needs := List.forall_mem_singleton.2 ⟨k, rfl⟩ }⟩

theorem bytes {xs} (k : xs.length ≤ n) : Gives w immSlots { Encode.blank with imm := xs } n :=
  ⟨⟨rfl, rfl, rfl⟩,
    { Ok.blank (n := n) rfl with rm := ⟨0, (Nat.zero_add _).symm ▸ k, fun _ => nofun⟩ }⟩

theorem unsigned {v : Bits n} : Gives w immSlots (unsigned v) (n / 8) :=
  bytes (Nat.le_of_eq (length_toBytes v))

theorem narrowed {bits} {v : Bits n} (e : (v.zext bits).zext n = v) :
    Gives w immSlots (narrowed bits v) (bits / 8) :=
  unsigned.merge ((require (beq_of_eq e)).merge blank rfl) rfl

theorem inRm (k : RmOk w false w.d.mode.codeSize (.reg r) 0) : Gives w inRmSlots (inRm r) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank (n := 0) rfl with seg := nofun, rm := ⟨0, Nat.le_refl _, the k⟩ }⟩

theorem looseRm (k : RmOk w true w.d.mode.codeSize (.reg r) 0) :
    Gives w (.loose :: inRmSlots) (Encode.inRm r) 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank (n := 0) rfl with seg := nofun, rm := ⟨0, Nat.le_refl _, the k⟩ }⟩

theorem anyRegister : Gives w (.loose :: inRmSlots) anyRegister 0 :=
  looseRm (.small (Nat.succ_pos 7) nofun)

theorem anyMemory : Gives w (.loose :: memSlots) anyMemory 0 :=
  ⟨⟨rfl, rfl, rfl⟩, { Ok.blank (n := 0) rfl with
    seg := nofun, rm := ⟨0, Nat.le_refl _, the .anyMemory⟩, broadcast := nofun }⟩

theorem inOpcode (f : r.fits w.d w.h) (e : r.number = w.h.opcode.field 0 3 + w.h.b) :
    Gives w opcodeSlots (inOpcode r) 0 :=
  have t := w.parsed.tidy.b
  have : ∀ n < 8, marked opcodeSlots { Encode.inOpcode (.plain 0) with low := n } := by decide
  ⟨⟨rfl, rfl, this _ (Nat.mod_lt _ (Nat.succ_pos 7))⟩,
    { Ok.start (n := 0) (l := r.number % 8)
        (by rw [e, (low_bits _ t).1, field_eq, Nat.div_one]; rfl) with
      seg := nofun, rm := ⟨0, Nat.le_refl _, the (.opcode f (e ▸ joined _ _ t))⟩ }⟩

/-- An operand in memory. -/
def addressed (s : Size16Up) (seg : Seg) (x : RmField) (b : Bool) : Operands :=
  { Encode.addressSize s with seg := some seg, rm := some x, broadcast := b }

theorem address {x b} (e : s = addressSizeOf w.d w.h.prefix67) (k : RmOk w false s x n)
    (c : T.contains .broadcast → b = (x.isMemory &&
      (w.h.evexB && (DecodeM.broadcastBytes w.v.tuple).isSome))) (a : align T = 1) :
    Ok w T (addressed s (w.h.seg.getD (DecodeM.usualSeg x.base)) x b) n := by
  have g := (e ▸ addressSize : Gives w [.addr] (Encode.addressSize s) 0).ok
  clear e
  cases s <;> exact { Ok.blank (n := n) a with
    addr := g.addr, seg := the rfl, rm := ⟨n, Nat.le_refl _, the (k.mono fun _ => rfl)⟩,
    broadcast := c, needs := fun x m => (g.needs x m).mono nofun }

end Gives
end X86.Encode
