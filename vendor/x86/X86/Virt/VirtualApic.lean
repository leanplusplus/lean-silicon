-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.ControlMemory

/-! A guest's interrupt controller as a page of memory that the processor keeps up to date.
SDM 3C 32, APM 2 15.29. -/

@[expose] public section
namespace X86
open Sem

/-- The address of the page. Registers have 32 bits and lie 16 bytes apart. -/
abbrev VirtualApic := PAddr

namespace VirtualApic
open Virt
variable (p : VirtualApic)

def apicId : Nat := 0x20
def version : Nat := 0x30
def tpr : Nat := 0x80
def apr : Nat := 0x90
def ppr : Nat := 0xA0
def eoi : Nat := 0xB0
def remoteRead : Nat := 0xC0
def ldr : Nat := 0xD0
def dfr : Nat := 0xE0
def svr : Nat := 0xF0
def isr : Nat := 0x100
def tmr : Nat := 0x180
def irr : Nat := 0x200
def esr : Nat := 0x280
def icrLow : Nat := 0x300
def icrHigh : Nat := 0x310
def timer : Nat := 0x320
def currentCount : Nat := 0x390
def divider : Nat := 0x3E0
def selfIpi : Nat := 0x3F0
def extended : Nat := 0x400
def extendedLvt : Nat := 0x500

/-- The register behind an MSR of x2APIC mode. -/
def ofMsr (index : Bits 32) : Nat := 16 * index.field 0 8

def read (register : Nat) : Sem (Bits 32) := loadPhysical 32 (p + register)

def write (register : Nat) (v : Bits 32) : Sem Unit := storePhysical (p + register) v

/-- The set held in eight registers. -/
def vectors (first : Nat) : Sem VectorSet := do
  let words ← parAll ((List.range 8).map fun k => p.read (first + 16 * k))
  pure (words.zipIdx.foldl (fun x w => x.splice (32 * w.2) w.1) 0#256)

/-- Change one member of a set atomically. -/
def assign (first : Nat) (vector : Bits 8) (on : Bool) : Sem Unit :=
  void (updatePhysical (p + first + 16 * vector.field 5 3)
    fun (x : Bits 32) => x.setBit (vector.field 0 5) on)

/-- The same by a load and a store, for registers that the processor owns. -/
def assignOwned (first : Nat) (vector : Bits 8) (on : Bool) : Sem Unit := do
  let register := first + 16 * vector.field 5 3
  p.write register ((← p.read register).setBit (vector.field 0 5) on)

/-- Wait for a write to reach the page, by an update that changes nothing. -/
def awaitWrite (register : Nat) : Sem Unit :=
  void (updatePhysical (p + register) fun (v : Bits 32) => v)

end VirtualApic

namespace Virt

/-- Stands for the controller's page, above all memory. -/
def apicWindow : PAddr := 2 ^ 64

/-- An access to the page, by offset and size. -/
structure ApicUse where
  (offset size : Nat)
  (reads writes locks : Bool)

end Virt
end X86
