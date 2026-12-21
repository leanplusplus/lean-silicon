-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Decoder

/-! The decoder as a function of bytes. Not every `Instr` has an encoding. -/

@[expose] public section
namespace X86
open Decode

/-- The instruction that exactly these bytes surely encode. -/
def decodeBytes (d : Dialect) (bytes : List Byte) : Option Instr := (decode d).run bytes

/-- Some bytes encode `i` on every processor with this dialect. A processor may also run
instructions whose only encodings depend on a choice. -/
def Instr.Encodable (d : Dialect) (i : Instr) : Prop := ∃ bytes, decodeBytes d bytes = some i

end X86
