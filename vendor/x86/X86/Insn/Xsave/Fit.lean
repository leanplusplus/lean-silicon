-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Xsave.Fields

/-! What a processor must report about its save area. SDM 1 13.2, 13.4.3 and 13.5. -/

@[expose] public section
namespace X86
open Insn

/-- The reported size holds every field. Components 0 and 1 have no reported size. -/
def Insn.XsaveComponent.fits (c : CpuModel) (k : XsaveComponent) : Bool :=
  k.number <ᵇ 2 || (k.contents ⟨c, .long64, .b64, .standard⟩).all fun x =>
    x.offset + x.bytes ≤ᵇ c.componentSize k.number

/-- In the standard layout, component `i` ends before `j` starts. -/
def CpuModel.savedBefore (c : CpuModel) (i j : Nat) : Bool :=
  XsaveFormat.standard.offset c i + c.componentSize i ≤ᵇ XsaveFormat.standard.offset c j

/-- The standard places follow the header and do not overlap. -/
def CpuModel.savedApart (c : CpuModel) (numbers : List Nat) : Bool :=
  numbers.all fun i => headerEnd ≤ᵇ XsaveFormat.standard.offset c i &&
    numbers.all fun j => i == j || c.savedBefore i j || c.savedBefore j i

/-- Every component fits, the user components lie apart (the others have no standard place), and
no component or layout reaches 64 KiB. -/
def CpuModel.saveAreaFits (c : CpuModel) : Bool :=
  let user := c.userComponents
  let every := user ||| c.supervisorComponents
  (XsaveComponent.among every).all (XsaveComponent.fits c) &&
    c.savedApart (XsaveFormat.extended user 63) &&
    max (XsaveFormat.standard.extent c user)
      ((XsaveFormat.compacted every).extent c every) <ᵇ 2 ^ 16 &&
    (List.range' 2 61).all fun i => c.componentSize i <ᵇ 2 ^ 16

end X86
