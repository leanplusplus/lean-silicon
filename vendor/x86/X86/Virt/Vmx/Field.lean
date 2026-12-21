-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Check
public import X86.Insn.ReadWrite
public import X86.Insn.System.Privileged

/-! Making a VMCS active, and reading and writing its fields. SDM 3C 27.1, 27.11 and 33.3. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VmxError

namespace VmxRoot

def hold (x : VmxRoot) (address : PAddr) (v : Vmcs) : VmxRoot :=
  { x with active := (address, v) :: x.active.filter (·.1 != address) }

def vmSucceed : Sem Unit := setOnlyFlag .cf false

def vmFailInvalid : Sem Unit := setOnlyFlag .cf true

/-- The processor's own bytes of a region, from `first`. -/
def occupyFrom (a : PAddr) (first : Nat) : Sem Unit := do
  occupy (a + first) ((← cpu).vmx.regionBytes - first)

def image (a : PAddr) : Sem VmcsImage := do
  pure (Bits.zext 32704 (← loadPhysical (8 * ((← cpu).vmx.regionBytes - 8)) (a + 8)))

/-- Bit 31 of the region marks a shadow VMCS. Software must leave its byte alone. -/
def activate (a : PAddr) : Sem Vmcs := do
  let v := (← cpu).vmx.read (← image a)
  misusedIf v.launched
  lease (a + 3) 1
  occupyFrom a 8
  pure v

def activated (x : VmxRoot) (a : PAddr) : Sem Vmcs :=
  ((x.active.lookup a).map pure).getD (activate a)

variable (fail : (error : Nat) → Sem Unit)

/-- An odd number names the upper half of a 64-bit field. `stray` is for an undocumented field. -/
def withField (number : Gpr) (stray : Sem Unit)
    (m : (field shift : Nat) → (kept : Bits 64) → Sem Unit) : Sem Unit := do
  let e ← readNative number
  let field := (e.setBit 0 false).toNat
  let s := (← cpu).vmx
  if !Bits.subsetOf e numberBits || (e.bit 0 && !hasUpperHalf field) then fail noSuchField
  else if s.hasField field then m field (if e.bit 0 then 32 else 0) (s.kept field)
  else if !s.undocumented e.toNat then fail noSuchField else do
    stray
    vmSucceed

def readField (v : Vmcs) (size : Size32Up) (dst : RegMem size.size) (number : Gpr) : Sem Unit :=
  withField fail number (do dst.write (← anyBits size.bits)) fun field shift kept => do
    dst.write ((v.get field &&& kept).slice shift size.bits)
    vmSucceed

def writeField (update : Vmcs → Sem Unit) (v : Vmcs) (size : Size32Up) (number : Gpr)
    (src : RegMem size.size) : Sem Unit := do
  let value := Bits.zext 64 (← src.read)
  withField fail number (pure ()) fun field shift kept => do
    if reportsExit field && !(← cpu).vmx.writesExitFields then fail readOnlyField else do
      update (v.set field ((v.get field).splice shift value &&& kept))
      vmSucceed

end VmxRoot
end X86
