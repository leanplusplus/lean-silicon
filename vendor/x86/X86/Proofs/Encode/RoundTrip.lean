-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Theorems
public import X86.Proofs.Encode.Portable
public import X86.Proofs.Encode.Forms.General
public import X86.Proofs.Encode.Forms.Arithmetic
public import X86.Proofs.Encode.Forms.X87
public import X86.Proofs.Encode.Forms.SimdMove
public import X86.Proofs.Encode.Forms.SimdInt
public import X86.Proofs.Encode.Forms.SimdShuffle
public import X86.Proofs.Encode.Forms.SimdFloat
public import X86.Proofs.Encode.Forms.SimdMath
public import X86.Proofs.Encode.Forms.SimdConvert
public import X86.Proofs.Encode.Forms.System
public import X86.Proofs.Encode.Lines.OneByte
public import X86.Proofs.Encode.Lines.X87Escape
public import X86.Proofs.Encode.Lines.Map0F
public import X86.Proofs.Encode.Lines.Map0F38
public import X86.Proofs.Encode.Lines.Map0F3A
public import X86.Proofs.Encode.Lines.Map4
public import X86.Proofs.Encode.Lines.Map5
public import X86.Proofs.Encode.Lines.Map6
public import X86.Proofs.Encode.Lines.Map7

/-! The round trip. -/

@[expose] public section
namespace X86
open Encode

theorem Encode.allForms : (i : Instr) → Good i (forms i)
  | .move i => decodes.move i
  | .exchange i => decodes.exchange i
  | .stack i => decodes.stack i
  | .bitOps i => decodes.bitOps i
  | .branch i => decodes.branch i
  | .far i => decodes.far i
  | .string i => decodes.string i
  | .port i => decodes.port i
  | .flag i => decodes.flag i
  | .segment i => decodes.segment i
  | .cache i => decodes.cache i
  | .arithmetic i => decodes.arithmetic i
  | .shift i => decodes.shift i
  | .x87 i => decodes.x87 i
  | .mmxMove i => decodes.mmxMove i
  | .simdMove i => decodes.simdMove i
  | .simdInt i => decodes.simdInt i
  | .simdCompare i => decodes.simdCompare i
  | .simdShuffle i => decodes.simdShuffle i
  | .opmask i => decodes.opmask i
  | .simdFloat i => decodes.simdFloat i
  | .simdMath i => decodes.simdMath i
  | .simdConvert i => decodes.simdConvert i
  | .crypto i => decodes.crypto i
  | .amx i => decodes.amx i
  | .state i => decodes.state i
  | .system i => decodes.system i
  | .privileged i => decodes.privileged i
  | .wait i => decodes.wait i
  | .tsx i => decodes.tsx i
  | .cet i => decodes.cet i
  | .uintr i => decodes.uintr i
  | .vmx i => decodes.vmx i
  | .svm i => decodes.svm i
  | .confidential i => decodes.confidential i

theorem Encode.allLines : Every (Covers forms) Decode.lines :=
  encodes.oneByteLines.append encodes.x87EscapeLines |>.append encodes.map0FLines
    |>.append encodes.map0F38Lines |>.append encodes.map0F3ALines |>.append encodes.map4Lines
    |>.append encodes.map5Lines |>.append encodes.map6Lines |>.append encodes.map7Lines

theorem Encode.least_mem : (all : List (List Byte)) → ∀ bs, leastBytes all = some bs → bs ∈ all
  | x :: rest, _, rfl => by
    cases e : (leastBytes rest).filter _
    · exact .head _
    · exact .tail _ (least_mem rest _ (Option.filter_eq_some_iff.1 e).1)

theorem Encode.best_mem {write : Nat → Form → _} {fs bs} (e : best (write 0) fs = some bs) :
    bs ∈ everyWidth write fs := by
  refine List.mem_append_left _ ?_
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
  · exact (List.filter_sublist.filterMap _).subset (least_mem _ _ e)
  · exact least_mem _ _ e

theorem Encode.best_some {write fs f} (m : f ∈ fs) (e : (write f).isSome) :
    ∃ bs, best write fs = some bs := by
  obtain ⟨bs, e⟩ := Option.isSome_iff_exists.1 e
  have m : bs ∈ fs.filterMap write := List.mem_filterMap.2 ⟨f, m, e⟩
  unfold best
  cases k : fs.filterMap write
  · cases k ▸ m
  · cases leastBytes (List.filterMap write _) <;> exact ⟨_, rfl⟩

theorem encodingsDecode : Theorems.EncodingsDecode := fun d i bs m =>
  let ⟨n, _, m⟩ := List.mem_flatMap.1 m
  let ⟨f, m, e⟩ := List.mem_filterMap.1 m
  (allForms i).all f m n d bs e

theorem encodeDecodes : Theorems.EncodeDecodes := fun d i bs e =>
  encodingsDecode d i bs (best_mem e)

theorem encodeComplete : Theorems.EncodeComplete := fun _ _ ⟨_, e⟩ =>
  let ⟨_, m, e⟩ := complete_of allLines e
  best_some m e

theorem portableEncodingsDecode : Theorems.PortableEncodingsDecode := fun _ d i bs x m =>
  encodingsDecode d i bs (encodings_of_portable x m)

theorem encodePortablyDecodes : Theorems.EncodePortablyDecodes := fun base d i bs x e =>
  portableEncodingsDecode base d i bs x (best_mem e)

theorem encodePortablyComplete : Theorems.EncodePortablyComplete := fun _ i h =>
  let ⟨_, m, e⟩ := (Somewhere.everywhere (allForms i) fun d x =>
    let ⟨_, e⟩ := h d x
    let ⟨f, m, e⟩ := complete_of allLines e
    ⟨f, m, Option.isSome_iff_exists.1 e⟩).portable
  let ⟨bs, e⟩ := best_some m e
  ⟨bs, best_mem e, e⟩

end X86
