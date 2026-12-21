-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.NestedWalk
public import X86.Virt.Common

/-! Access by physical address, and the memory that a processor leases for its guests. -/

@[expose] public section
namespace X86.Virt
open Sem
variable {n : Nat}

def misusedIf (b : Bool) : Sem Unit := when b (stuck .controlBlock)

/-- Bytes within one page of ordinary memory. -/
def physical (a : PAddr) (bytes : Nat) : Sem Loc := do
  let onApic := (← regs).paging.onApicAccessPage a
  misusedIf (onApic || pageBytes <ᵇ a % pageBytes + bytes || !(← ask (.virt (.isRam a))))
  pure (List.range' a bytes)

def loadPhysical (n : Nat) (a : PAddr) : Sem (Bits n) := do
  lift (Physical.loadPiece n ⟨0, ← physical a (n / 8)⟩)

def storePhysical (a : PAddr) (v : Bits n) : Sem Unit := do
  lift (Physical.storePiece .plain v ⟨0, ← physical a (n / 8)⟩)

/-- Atomic, and need not wait for older stores. Returns the old value. -/
def updatePhysical (a : PAddr) (f : Bits n → Bits n) : Sem (Bits n) := do
  implicitRmw (← physical a (n / 8)) f

def anyPart (x : Lease) : Sem Loc := do
  let skipped ← anyUpTo (x.size - 1)
  physical (x.start + skipped) (← anyUpTo (x.size - skipped))

def setLeases (f : List Lease → List Lease) : Sem Unit :=
  persistVirt fun v => { v with leases := f v.leases }

def release (pages : List PAddr) : Sem Unit :=
  setLeases (·.filter fun x => !pages.contains (x.start - x.start % pageBytes))

/-- Write any bytes to occupied memory, then remember any part of the lease. A store to any byte
is then noticed in some run. -/
def renew (x : Lease) : Sem Unit := do
  when x.occupied do
    let loc ← anyPart x
    ask (.store .plain (loc.place (← anyBits (8 * loc.length))))
  let loc ← anyPart x
  let seen := loc.place (← ask (.load loc))
  setLeases fun xs => { x with seen := seen } :: xs.filter (·.start != x.start)

def lease (start : PAddr) (size : Nat) : Sem Unit :=
  renew { start := start, size := size, occupied := false, seen := [] }

def occupy (start : PAddr) (size : Nat) : Sem Unit :=
  renew { start := start, size := size, occupied := true, seen := [] }

/-- What follows a store to leased memory is undefined. SDM 3C 27.11, APM 2 15.5.1. -/
def checkLeases : Sem Unit := do
  Sem.forM (fun x => do misusedIf (x.seen.loc.place (← ask (.load x.seen.loc)) != x.seen))
    (← regs).virt.leases

/-- The leases may go unchecked, since loading them would hold back later loads. -/
def mapBit (map : Bits 64) (i : Nat) : Sem Bool := do
  let byte ← loadPhysical 8 (map.toNat + i / 8)
  maySkip checkLeases
  pure (byte.bit (i % 8))

def anyMapBit (map : Bits 64) (bits : List Nat) : Sem Bool := do
  pure ((← parAll (bits.map (mapBit map))).any id)

end X86.Virt
