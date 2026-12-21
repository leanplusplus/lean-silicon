-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Intercept

/-! What an exit tells the host about an instruction. SDM 3C 30.2.1 and 30.2.5, APX 3.1.4.4.1. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- Where a fact goes in the instruction information, and in the wider field that APX adds. -/
structure InfoField where
  (start bits wideStart wideBits : Nat)

namespace InfoField
def scale : InfoField := ⟨0, 2, 0, 2⟩
def reg1 : InfoField := ⟨3, 4, 16, 5⟩
def addressSize : InfoField := ⟨7, 3, 2, 2⟩
def isRegister : InfoField := ⟨10, 1, 4, 1⟩
def operandSize : InfoField := ⟨11, 2, 5, 2⟩
def tableSize : InfoField := ⟨11, 1, 5, 1⟩
def segment : InfoField := ⟨15, 3, 7, 3⟩
def index : InfoField := ⟨18, 4, 24, 5⟩
def noIndex : InfoField := ⟨22, 1, 10, 1⟩
def base : InfoField := ⟨23, 4, 32, 5⟩
def noBase : InfoField := ⟨27, 1, 11, 1⟩
def reg2 : InfoField := ⟨28, 4, 40, 5⟩
def identity : InfoField := ⟨28, 2, 40, 2⟩
end InfoField

/-- Bits that no entry sets are undefined. -/
abbrev OperandInfo := List (InfoField × Nat)

namespace OperandInfo

def sizeNumber (size : Size16Up) : Nat := size.bytes / 4

def register (field : InfoField) (g : Gpr) : OperandInfo := [(field, g.number)]

def base : Option Gpr → OperandInfo
  | some g => (.noBase, 0) :: register .base g
  | none => [(.noBase, 1)]

def index : Option Index → OperandInfo
  | some i => (.noIndex, 0) :: (.scale, i.scale.shift) :: register .index i.reg
  | none => [(.noIndex, 1)]

def origin : AddrOrigin → OperandInfo
  | .rip => base none ++ index none
  | .regs b i => base b ++ index i

def fields (xs : OperandInfo) : Sem VmcsFields := do
  let narrow (old : Bits 64) :=
    xs.foldl (fun v x => v.splice x.1.start (Bits.ofNat x.1.bits x.2)) old
  let wide (old : Bits 64) :=
    xs.foldl (fun v x => v.splice x.1.wideStart (Bits.ofNat x.1.wideBits x.2)) old
  let first := (instructionInfo, narrow (← anyWithin (bitsBelow 32)))
  if xs.isEmpty then pure []
  else if (← cpu).vmx.hasField extendedInfo then do
    pure [first, (extendedInfo, wide (← anyBits 64))]
  else pure [first]

end OperandInfo

structure ExitReport where
  qualification : Bits 64
  linear : Option (Bits 64)
  info : OperandInfo
  /-- Other fields of the VMCS. -/
  details : VmcsFields

namespace ExitReport

def value (v : Bits 64) : ExitReport := ⟨v, none, [], []⟩

def nothing : ExitReport := value 0#64

def adding (x : ExitReport) (info : OperandInfo) : ExitReport := { x with info := info ++ x.info }

def displacement (a : Address) : Sem (Bits 64) := do
  let above ← if ← showsIf .vmxReportsFree (a.width != 64) then anyBits 64 else pure 0#64
  match a.origin with
  | .rip => do pure (above.splice 0 (Bits.zext a.width (a.disp + (← regs).rip)))
  | .regs _ _ => pure (above.splice 0 (Bits.zext a.width a.disp))

def memory (a : Address) : Sem ExitReport := do
  pure ((value (← displacement a)).adding
    ([(.isRegister, 0), (.addressSize, OperandInfo.sizeNumber a.addressSize),
      (.segment, a.seg.number)]
      ++ OperandInfo.origin a.origin))

def register (g : Gpr) : ExitReport :=
  nothing.adding ((.isRegister, 1) :: OperandInfo.register .reg1 g)

def operand : {sz : Size} → RegMem sz → Sem ExitReport
  | _, .reg (.low g) => pure (register g)
  | _, .reg (.high h) => pure (register h.gpr)
  | _, .mem a => memory a

def wordDest : RegMem16 → Sem ExitReport
  | .reg _ g => pure (register g)
  | .mem a => memory a

def second (g : Gpr) (first : Sem ExitReport) : Sem ExitReport := do
  pure ((← first).adding (OperandInfo.register .reg2 g))

/-- SGDT, SIDT, LGDT and LIDT are numbered from 0, as are SLDT, STR, LLDT and LTR. -/
def numbered (n : Nat) (first : Sem ExitReport) : Sem ExitReport := do
  pure ((← first).adding [(.identity, n)])

def table (n : Nat) (size : Size16Up) (a : Address) : Sem ExitReport := do
  pure ((← numbered n (memory a)).adding
    (if size == .b64 then [] else [(.tableSize, OperandInfo.sizeNumber size)]))

/-- MOV with CRn or DRn. `direction` is 0 for a write and 1 for a read. -/
def move (number direction : Nat) (g : Gpr) : ExitReport :=
  value (Bits.ofNat 64 (number + 16 * direction) ||| Bits.ofNat 64 g.number <<< 8)

def page (a : Address) : Sem ExitReport := do
  let r ← regs
  if (r.segment a.seg).usable || r.in64BitMode then do pure (value (← linearStart a))
  else do pure (value (← anyWithin (bitsBelow 32)))

def port (u : PortUse) : ExitReport :=
  let how := Bits.ofFlags 16 [(3, u.input), (4, u.string), (5, u.repeated), (6, u.immediate)]
  value (Bits.zext 64 (u.port.number ++ (how ||| Bits.ofNat 16 (u.port.bytes - 1))))

/-- Bit 54 of IA32_VMX_BASIC promises the information. SDM 3D A.1. -/
def string (x : ExitReport) (seg : Seg) (pointer : Gpr) (size : Size16Up) (info : OperandInfo) :
    Sem ExitReport := do
  let la ← linearStart (.inReg seg pointer size)
  let r ← regs
  let unusable := !(r.segment seg).usable
  let hidden ← if r.in64BitMode then showsIf .unusableHidesAddress unusable else pure unusable
  let told := (← cpu).vmx.reportsStringPorts
  pure { x with linear := if hidden then none else some la
                info := if told then (.addressSize, OperandInfo.sizeNumber size) :: info else [] }

end ExitReport

namespace VmxGuest
variable {α : Type} (g : VmxGuest)

/-- Exit in place of the instruction. -/
def exitWith (code : Nat) (x : ExitReport) : Sem α := do
  vmExit (.vmx
    { VmxExit.qualified code x.qualification with
      linear := x.linear, nextRip := some (← regs).rip
      details := (← x.info.fields) ++ x.details })

def exitAfter (first : Sem Unit) (code : Nat) (x : Sem ExitReport) : Sem Unit := do
  first
  exitWith code (← x)

/-- With the switch on, the faults of `first` and then the exit. -/
def runUnless (m : Sem Unit) (c : VmxControl) (first : Sem Unit) (code : Nat) (x : Sem ExitReport) :
    Sem Unit :=
  if g.vmcs.has c then exitAfter first code x else m

def needing (c : VmxControl) (m : Sem Unit) : Sem Unit :=
  if g.vmcs.has c then m else ud

def setField (field : Nat) (v : Bits 64) : Sem Unit :=
  setGuest { g with vmcs := g.vmcs.set field v }

end VmxGuest
end X86
