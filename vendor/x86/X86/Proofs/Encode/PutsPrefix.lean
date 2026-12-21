-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.PutsRule
public import X86.Encode.GeneralField
public import X86.Encode.SimdField
public import X86.Encode.SystemField

/-! Readers of prefixes and opcode bits. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α : Type} {sz : Size} {f : Form} {c : Ctx f} {p : Pos} {T : Slots} {o : Operands}

theorem Reads.now {m : DecodeM α} {a} (e : m (c.state p) = .ret (a, c.state p)) :
    Reads c m p a p := by
  rw [Reads, run, e]; exact Parser.feed_ret ..

theorem Carries.first (k : Carries c T o) (e : o.needs.headD .mmx ∈ o.needs := by exact .head _) :
    f.grants c.d (o.needs.headD .mmx) := k.needs _ e

theorem off {b : Bool} (e : (!b) = true) : b = false := Bool.not_eq_true' _ ▸ e

theorem Carries.sized (k : Carries c T o) (s : T.contains .size := by rfl)
    (w : T.contains .w := by rfl) : c.h.w = o.w ∧
    c.h.prefix66 = o.size.any fun s => (s == .b16) != (c.d.mode.codeSize == .b16) := by
  have := k.size s
  have := keep_same.1 (congrArg (·.size) k.same) s
  have := keep_same.1 (congrArg (·.w) k.same) w
  simp only [plainSize, Bool.and_eq_true, Bool.not_eq_true', bne] at *
  simp only [Form.head, Bool.or_false, Bool.true_and, bne, and_self, *]

def sizeIn (m : Mode) (o : Operands) : Size16Up :=
  if m.is64Bit && o.w then .b64
  else if (m.codeSize == .b16) != o.size.any fun s => (s == .b16) != (m.codeSize == .b16) then .b16
  else .b32

theorem Carries.opSize (k : Carries c T o) (s : T.contains .size := by rfl)
    (w : T.contains .w := by rfl) : Reads c DecodeM.opSize p (sizeIn c.d.mode o) p :=
  .now (by rw [sizeIn, ← (k.sized s w).1, ← (k.sized s w).2]; rfl)

theorem size_wide {m : Mode} (e : m.is64Bit) :
    sizeIn m (opSize .b64) = .b64 ∧ sizeIn m blank = .b32 := by
  cases m <;> first | exact ⟨rfl, rfl⟩ | cases e
theorem size_b16 (m : Mode) : sizeIn m (opSize .b16) = .b16 := by cases m <;> rfl
theorem size_b32 (m : Mode) : sizeIn m (opSize .b32) = .b32 := by cases m <;> rfl

theorem Carries.opcode (k : Carries c T o) (e : T.contains .low := by rfl) :
    c.h.opcode = byte (f.opcode + o.low) := by
  rw [← keep_same.1 (congrArg (·.low) k.same) e]; rfl

theorem Carries.bit {b} (k : Carries c T o) (e : o.low = flag b) (a : align T = 2 := by rfl)
    (l : T.contains .low := by rfl) : (c.state p).head.opcode.bit 0 = b := by
  have := a ▸ k.low
  have := flag_lt b
  exact (congrArg (·.bit 0) (k.opcode l)).trans (bit_byte (b := b) (by omega))

theorem Carries.byte (k : Carries c T blank) (a : align T = 2 := by rfl)
    (e : [Slot.size, .w, .low].all T.contains := by rfl) :
    Reads c DecodeM.opSizeOrByte p .b8 p := by
  simp only [List.all_cons, Bool.and_eq_true] at e
  refine Reads.head.bind (.no (k.bit rfl a e.2.2.1) (.bind (.require ?_) .pure))
  exact Bool.or_eq_true_iff.2 (.inr (congrArg (!·) (k.sized e.1 e.2.1).2))

theorem Carries.wide (k : Carries c T (opSizeOrByte sz)) (n : sz != .b8) (a : align T = 2 := by rfl)
    (e : [Slot.size, .w, .low].all T.contains := by rfl) : Reads c DecodeM.opSizeOrByte p sz p := by
  simp only [List.all_cons, Bool.and_eq_true] at e
  cases sz; · cases n
  all_goals refine Reads.head.bind (.yes (k.bit rfl a e.2.2.1) ((k.opSize e.1 e.2.1).map.to ?_))
  · exact congrArg _ (size_b16 _)
  · exact congrArg _ (size_b32 _)
  · exact congrArg _ (size_wide k.first).1

theorem Carries.stack {s} (k : Carries c sizeSlots (stackOpSize s)) :
    Reads c DecodeM.stackOpSize p s p := by
  refine k.opSize.bind (Reads.long.map.to ?_)
  cases s
  · rw [show sizeIn _ (stackOpSize .b16) = _ from size_b16 _, Bool.and_comm]; rfl
  · rw [show sizeIn _ (stackOpSize .b32) = _ from size_b32 _,
      show c.d.is64Bit = false from off k.first]; rfl
  · rw [show sizeIn _ (stackOpSize .b64) = _ from (size_wide k.first).2,
      show c.d.is64Bit from k.first]; rfl

theorem Reads.addressSize : Reads c DecodeM.addressSize p
    (addressSizeOf c.d (f.operands.addressSize.any (· != c.d.mode.codeSize))) p := run_addressSize

theorem address_read {s} (n : ∀ n ∈ (addressSize s).needs, f.grants c.d n) :
    addressSizeOf c.d (s != c.d.mode.codeSize) = s := by
  cases s <;> cases e : c.d.mode <;>
    simp_all [addressSizeOf, addressSize, needing, Form.grants, Form.meets, Dialect.is64Bit,
      Mode.is64Bit, Mode.codeSize]

theorem seg_read {s} (e : f.operands.seg = some s) : c.h.seg.getD
    (if f.rm.base == some .rsp || f.rm.base == some .rbp then .ss else .ds) = s := by
  have v := c.valid
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    Bool.and_eq_true] at v
  have v := v.1.1.2
  simp only [Form.head, Form.segOverride, e, Option.filter_some] at v ⊢
  split
  · simp_all
  · split <;> split <;> simp_all

theorem rounds (c : Ctx f) (e : f.operands.rounding.isSome) :
    f.rm.isRegister ∧ f.operands.length.all (· == .v512) := by
  have := c.valid
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    Bool.and_eq_true] at this
  cases r : f.operands.rounding <;> simp_all

theorem broadcasts (c : Ctx f) (e : f.operands.broadcast) :
    f.rm.isMemory ∧ (broadcastBytes f.variant.tuple).isSome := by
  have := c.valid
  simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
    Bool.and_eq_true] at this
  simpa [e] using this.1.2

theorem register_only {x : RmField} (e : x.isRegister) : x.isMemory = false := by
  cases x <;> first | rfl | cases e

def afterLength (f : Form) (ph : Phase) : Phase :=
  if f.operands.broadcast || f.operands.rounding.isSome then afterModrm ph else ph

theorem afterLength_keeps {ph} (e : ph == .address || false) : afterLength f ph = .address := by
  cases ph <;> first | cases e; done | simp [afterLength, afterModrm]

theorem Reads.hasRounding : Reads c hasEmbeddedRounding p f.operands.rounding.isSome
    ⟨afterLength f p.phase, p.used, p.imm⟩ := by
  refine head.bind ?_
  unfold afterLength
  cases h : f.operands.broadcast || f.operands.rounding.isSome
  · exact no h (pure.to (by simp_all))
  · cases k : f.operands.rounding.isSome
    · have := (broadcasts c (by simpa [k] using h)).1
      exact yes h ((isRegister (by simp [RmField.bare, this])).to (by rw [this]; rfl))
    · have := (rounds c k).1
      exact yes h ((isRegister (by simp [RmField.bare, this])).to (by rw [register_only this]; rfl))

theorem Reads.lengthCode : Reads c lengthCode p
    (if f.operands.rounding.isSome then 2 else f.length.code)
    ⟨afterLength f p.phase, p.used, p.imm⟩ := by
  refine hasRounding.bind ?_
  cases k : f.operands.rounding
  · refine head.map.to ?_
    show f.lengthBits.toNat = f.length.code
    rw [Form.lengthBits, k]; cases f.length <;> rfl
  · exact pure

theorem Reads.embedded {g} : Reads c (Field.embedded g) p
    (if f.operands.rounding.isSome then g (.ofBits f.lengthBits) else .mxcsr)
    ⟨afterLength f p.phase, (if f.operands.rounding.isSome then [.evexB] else []) ++ p.used,
      p.imm⟩ := by
  refine hasRounding.bind ?_
  cases f.operands.rounding.isSome
  · exact pure
  · exact consume.bind head.map

theorem Reads.maskField {k : Option Writemask} (e : f.operands.mask = k.map
    (·.reg.number)) : Reads c Field.maskField p k (p.use .aaa) := by
  refine consume.bind (head.map.to ?_)
  rw [show (c.state _).head.aaa = f.operands.mask.getD 0#3 from rfl, e]
  rcases k with _ | k; rfl; cases k <;> rfl

namespace Puts

theorem require {b} : Puts [] (DecodeM.require b) () (Encode.require b) := by
  cases b; exact impossible rfl; exact pure rfl

theorem consume {g} : Puts [] (DecodeM.consume g) () blank :=
  of id [g] .blank (by cases g <;> rfl) fun _ _ _ => .consume

theorem opSize : {s : _} → Puts sizeSlots DecodeM.opSize s (Encode.opSize s)
  | .b16 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.opSize.to (size_b16 _)
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.opSize.to (size_b32 _)
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.opSize.to (size_wide k.first).1

theorem opSizeOrByte_byte :
    Puts [.size, .w, .low, .even] DecodeM.opSizeOrByte .b8 (Encode.opSizeOrByte .b8) :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.byte

theorem opSizeOrByte_wide (k : sz != .b8) :
    Puts [.size, .w, .low, .odd] DecodeM.opSizeOrByte sz (Encode.opSizeOrByte sz) := by
  cases sz; · cases k
  all_goals exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.wide rfl

theorem opSizeOrByte :
    Puts [.size, .w, .low, .low2] DecodeM.opSizeOrByte sz (Encode.opSizeOrByte sz) := by
  cases sz; · exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.byte
  all_goals exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.wide rfl

theorem opSize32or64 : {s : _} → Puts [.w] DecodeM.opSize32or64 s (Encode.opSize32or64 s)
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    ((Reads.long.bind Reads.head.map).to (off k.first)).map
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    ((Reads.long.bind Reads.head.map).to (Bool.and_eq_true_iff.2
      ⟨k.first, Bool.or_eq_true_iff.2 (.inl (congrArg (·.w) k.same))⟩)).map

theorem stackOpSize {s} : Puts sizeSlots DecodeM.stackOpSize s (Encode.stackOpSize s) := by
  cases s <;> exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => k.stack

theorem branchOpSize {s} : Puts sizeSlots DecodeM.branchOpSize s (Encode.branchOpSize s) := by
  cases s <;> refine of id [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
    Reads.long.bind (Reads.dialect.map.bind ?_)
  · have : !c.d.is64Bit || c.d.cpu.hasQuirk .amdEncodings := k.first
    exact .no (by grind) (Carries.stack (s := .b16) { k with needs := nofun })
  · exact .no (congrArg (· && _) (off k.first)) k.stack
  · cases c.d.is64Bit && !c.d.cpu.hasQuirk .amdEncodings
    · exact k.stack
    · exact .pure

theorem tableOpSize : {s : _} → Puts sizeSlots DecodeM.tableOpSize s (Encode.tableOpSize s)
  | .b16 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    Reads.long.bind (.no (off k.first) (k.opSize.to (size_b16 _)))
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    Reads.long.bind (.no (off k.first) (k.opSize.to (size_b32 _)))
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.long.bind (.yes k.first .pure)

theorem modeSize : {s : _} → Puts [] Decode.modeSize s (Encode.modeSize s)
  | .b32 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => (Reads.long.to (off k.first)).map
  | .b64 => of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => (Reads.long.to k.first).map

theorem addressSize {s} : Puts [.addr] DecodeM.addressSize s (Encode.addressSize s) := by
  cases s <;> exact of id [] ⟨rfl, rfl, rfl⟩ rfl fun {f} _ _ k => Reads.addressSize.to <| by
    rw [show f.operands.addressSize = some _ from congrArg (·.addressSize) k.same]
    exact address_read k.needs

theorem dataSeg {s} : Puts [.seg] DecodeM.dataSeg s (Encode.dataSeg s) :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k => Reads.head.map.to <| by
    have := seg_read (c := c) (congrArg (·.seg) k.same)
    rwa [k.seg rfl] at this

/-- A reader that may look at ModRM to learn what EVEX.b means. -/
theorem rounding {m : DecodeM α} {a} (gs) (l : Only T o) (k : setsOnly o gs)
    (n : T.contains .operand = false) (h : ∀ {f} (c : Ctx f) p, Carries c T o →
      Reads c m p a ⟨afterLength f p.phase, gs ++ p.used, p.imm⟩) : Puts T m a o :=
  ⟨l, .of gs k fun c p car => ⟨a, _, rfl, h c p car, n ▸ afterLength_keeps⟩⟩

theorem lengthCode {l : Length} : Puts [.length] DecodeM.lengthCode l.code (Encode.length l) :=
  rounding [] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c _ k => Reads.lengthCode.to <| by
    have e : f.operands.length = some l := congrArg (·.length) k.same
    split
    · have := (rounds c ‹_›).2
      rw [e] at this; rw [eq_of_beq this]
    · rw [Form.length, e]; rfl

theorem length {l} : Puts [.length] DecodeM.length l (Encode.length l) :=
  lengthCode.map.to (by cases l <;> rfl)
theorem vexLength {l} : Puts [.length] DecodeM.vexLength l (Encode.vexLength l) :=
  lengthCode.map.to (by cases l <;> rfl)

theorem lock {l} : Puts [.lock] Field.lock l (Encode.lock l) :=
  of id [.lock] ⟨rfl, rfl, rfl⟩ rfl fun c _ k => Reads.consume.bind <| Reads.head.map.to <| by
    rw [show (c.state _).head.lock = (l == .locked) from congrArg (·.lock) k.same]; cases l <;> rfl

theorem cond {x} : Puts [.low, .low16] Field.cond x (Encode.cond x) :=
  of id [] ⟨rfl, rfl, by cases x <;> rfl⟩ rfl fun {f} c _ k => Reads.head.map.to <| by
    have : f.opcode % 16 = 0 := k.low
    have : condCode x < 16 := by cases x <;> decide
    rw [show (c.state _).head.opcode = byte (f.opcode + condCode x) from k.opcode, field_byte,
      show _ % 2 ^ 4 = condCode x by omega]
    cases x <;> rfl

theorem nd_on : Puts [.nd] Field.nd true Encode.nd :=
  of id [.nd] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <| .yes (congrArg (·.nd) k.same) <|
    Reads.dialect.map.bind <| (Reads.require k.first).bind <| Reads.consume.map
theorem nd_off : Puts [.nd] Field.nd false blank :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <| .no (congrArg (·.nd) k.same) .pure
theorem nf_on : Puts [.mask] Field.nf true Encode.nf :=
  of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
    .yes (congrArg (·.mask.getD 0#3 == 4#3) k.same) <|
    Reads.dialect.map.bind <| (Reads.require k.first).bind <| Reads.consume.map
theorem nf_off : Puts [.mask] Field.nf false blank :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
    .no (congrArg (·.mask.getD 0#3 == 4#3) k.same) .pure

theorem mergeMask {k} : Puts maskSlots Field.mergeMask k (Encode.mergeMask k) :=
  of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
    (Reads.require (congrArg (!·.zeroing) k.same)).bind (.maskField (congrArg (·.mask) k.same))

theorem masking : {k : _} → Puts maskSlots Field.masking k (Encode.masking k)
  | .none => of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
    .no (congrArg (·.zeroing) k.same) (Reads.maskField (k := none) (congrArg (·.mask) k.same)).map
  | .merge w => of id [.aaa] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
    .no (congrArg (·.zeroing) k.same) (Reads.maskField (k := w) (congrArg (·.mask) k.same)).map
  | .zero w => of id [.aaa, .z] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.bind <|
    .yes (congrArg (·.zeroing) k.same) <| Reads.consume.bind <|
      (Reads.maskField (k := w) (congrArg (·.mask) k.same)).bind Reads.pure.map

theorem embedded {g} : Puts [.rounding] (Field.embedded g) .mxcsr blank :=
  rounding [] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c p k => by
    have := Reads.embedded (c := c) (p := p) (g := g)
    rwa [show f.operands.rounding = none from congrArg (·.rounding) k.same] at this

theorem er : {r : _} → Puts [.rounding, .static] Field.er r (Encode.er r)
  | .mxcsr => embedded.widen rfl
  | .masked | .sae => impossible rfl
  | .static r => rounding [.evexB] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c p k => by
    have := Reads.embedded (c := c) (p := p) (g := .static)
    rw [Form.lengthBits,
      show f.operands.rounding = some (.static r) from congrArg (·.rounding) k.same] at this
    cases r <;> exact this

theorem sae : {r : _} → Puts [.rounding] Field.sae r (Encode.sae r)
  | .mxcsr => embedded
  | .masked | .static _ => impossible rfl
  | .sae => rounding [.evexB] ⟨rfl, rfl, rfl⟩ rfl rfl fun {f} c p k => by
    have := Reads.embedded (c := c) (p := p) (g := fun _ => .sae)
    rwa [show f.operands.rounding = some .sae from congrArg (·.rounding) k.same] at this

theorem ignoredEr : {r : _} → Puts [.rounding] Field.ignoredEr r (Encode.ignoredEr r)
  | .mxcsr => embedded
  | .masked | .sae | .static _ => impossible rfl

theorem bf16Sae : {r : _} → Puts [.rounding] Decode.bf16Sae r (Encode.bf16Sae r)
  | .masked | .sae | .static _ => impossible rfl
  | .mxcsr => ⟨⟨rfl, rfl, rfl⟩, .of [] rfl fun c p k =>
    have e (p) :=
      (Reads.hasRounding (c := c) (p := p)).to (b := false) (congrArg (·.rounding.isSome) k.same)
    ⟨_, _, rfl, .bind (e p) (.bind .pure (.bind (e _) .pure)),
      fun a => afterLength_keeps (by rw [afterLength_keeps a]; rfl)⟩⟩

theorem noRounding : Puts [] hasEmbeddedRounding false (needing .noRounding) :=
  rounding [] ⟨rfl, rfl, rfl⟩ rfl rfl fun _ _ k =>
    Reads.hasRounding.to (Option.isSome_eq_false_iff.2 k.first)

theorem encoding {e} : Puts [] Field.encoding e (Encode.encoding e) :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k => Reads.head.map.to (eq_of_beq k.first)

theorem tracking {t} : Puts [.noTrack] Decode.tracking t (Encode.tracking t) := by
  cases t <;> refine of id [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k =>
    Reads.head.bind (Reads.head.map.map.to ?_)
  · rw [show (c.state _).head.prefix3E = false from off k.first]; rfl
  · have e : f.operands.noTrack = true := congrArg (·.noTrack) k.same
    have v := c.valid
    simp only [Form.valid, Form.segmentFits, Form.broadcastFits, Form.roundingFits,
      Bool.and_eq_true] at v
    have v := v.1.1.2
    have : f.operands.seg = none → f.segOverride = none := fun e => by rw [Form.segOverride, e]; rfl
    simp only [Ctx.stateWith, Form.head, e] at v ⊢
    cases s : f.operands.seg <;> cases t : f.segOverride <;> simp_all <;> split <;> rfl

theorem rep {r} : Puts [.rep] Decode.rep r (Encode.rep r) :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun {f} c _ k => Reads.head.map.to <| by
    simp [Ctx.stateWith, Form.head, k.rep rfl,
      show f.operands.rep = some r from congrArg (·.rep) k.same]

theorem times : {n : _} → Puts [.rep] Decode.times n (Encode.times n)
  | .once => (rep (r := .none)).map
  | .counted => (rep (r := .rep)).map

theorem checkComxLength : Puts [.noLength] Decode.checkComxLength () blank :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun _ _ k =>
    Reads.head.bind (.yes (congrArg (· == 0#2) (k.noLength rfl)) .pure)

theorem checkMsrImmW : Puts [.w, .long] Decode.checkMsrImmW () blank :=
  of id [] ⟨rfl, rfl, rfl⟩ rfl fun c _ k =>
    have e : c.h.w = false := Bool.or_eq_false_iff.2
      ⟨congrArg (·.w) k.same, off (Bool.and_eq_true_iff.1 (k.long rfl)).2⟩
    Reads.head.bind <| Reads.head.bind <| (Reads.require (congrArg (!· || _) e)).bind <|
      Reads.head.bind (.yes (congrArg (!·) e) .pure)

theorem zeroUpper : Puts [] Decode.zeroUpper .vzeroupper blank :=
  of id [] .blank rfl fun c _ _ => Reads.head.bind <| Reads.long.bind <| .no (by
    have := c.valid
    cases e : c.d.is64Bit <;> simp_all [Form.valid, headValid, Ctx.stateWith, Ctx.h]; omega) .pure

end Puts

theorem Twin.opSize {s} : Twin sizeSlots DecodeM.opSize (Encode.opSize s) := by
  cases s <;> exact ⟨⟨rfl, rfl, rfl⟩, .of [] rfl fun _ _ k => ⟨_, _, trivial, k.opSize, by simp⟩⟩

theorem Twin.tableOpSize : {s : _} → Twin sizeSlots DecodeM.tableOpSize (Encode.tableOpSize s)
  | .b16 | .b32 => ⟨⟨rfl, rfl, rfl⟩, .of [] rfl fun _ _ k =>
    ⟨_, _, trivial, Reads.long.bind (.no (off k.first) k.opSize), by simp⟩⟩
  | .b64 => .other (Puts.tableOpSize (s := .b64))

theorem Twin.length {l} : Twin [.length] DecodeM.length (Encode.length l) :=
  .other (Puts.length (l := .v128))
theorem Twin.vexLength {l} : Twin [.length] DecodeM.vexLength (Encode.vexLength l) :=
  .other (Puts.vexLength (l := .v128))

theorem Twin.sae : {r : _} → Twin [.rounding] Field.sae (Encode.sae r)
  | .mxcsr | .sae => .other .embedded
  | .masked | .static _ => .other (a := .sae) (.impossible rfl)

end X86.Encode
