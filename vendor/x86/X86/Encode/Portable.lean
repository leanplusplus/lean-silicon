-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Encoder

/-! Bytes that decode alike on every processor with at least the features of a given one. -/

@[expose] public section
namespace X86
open Insn Decode

/-- `d` can do all that `base` can, with the same code size. Vendor and segments may differ. -/
structure Decode.Dialect.Extends (d base : Dialect) : Prop where
  codeSize : d.mode.codeSize = base.mode.codeSize
  vex : base.mode.hasVex = true → d.mode.hasVex = true
  features : ∀ f, base.cpu.has f = true → d.cpu.has f = true
  avx10 : base.cpu.avx10Version ≤ d.cpu.avx10Version
  apx : base.apxEnabled = true → d.apxEnabled = true

namespace Encode

/-- A processor with just these features. -/
def baseline (m : Mode) (features : List Feature) : Dialect :=
  { cpu := { vendor := .intel, cpuid := fun _ _ => ⟨0#32, 0#32, 0#32, 0#32⟩,
             result := fun _ n _ => 0#n, lacksMsr := fun _ => true, features := features.contains,
             vmx := .absent }
    mode := m, apxEnabled := false, allSegments := false }

/-- The need still holds on a processor with more features. One that asks for a condition to fail
may not. -/
def Need.lasts : Need → Bool
  | .fails _ => false
  | _ => true

/-- The forms whose needs still hold on a processor with more features. -/
def lastingForms (i : Instr) : List Form := (forms i).filter (·.operands.needs.all Need.lasts)

/-- The dialect with each vendor and each treatment of segments. -/
def variations (base : Dialect) : List Dialect :=
  [Vendor.intel, .amd].flatMap fun v => [false, true].map fun allSegments =>
    { base with cpu.vendor := v, allSegments := allSegments }

/-- The form's bytes, if every variation decodes them to the instruction: it allows the form, or
another lasting form with the same bytes. -/
def portableBytes (base : Dialect) (i : Instr) (least : Nat) (f : Form) : Option (List Byte) :=
  (f.bytes least base).filter fun bytes => (variations base).all fun d =>
    f.valid d || ((lastingForms i).filterMap (Form.bytes least d)).contains bytes

end Encode
open Encode

/-- The encodings that decode to the instruction on either vendor and with more features. -/
def portableEncodings (base : Dialect) (i : Instr) : List (List Byte) :=
  everyWidth (portableBytes base i) (lastingForms i)

/-- One of the portable encodings, chosen as by `encode`. -/
def encodePortably (base : Dialect) (i : Instr) : Option (List Byte) :=
  best (portableBytes base i 0) (lastingForms i)

end X86
