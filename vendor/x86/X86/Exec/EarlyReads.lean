-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.GuestPaging

/-! An executable version of the rules for reads that pass a page walk. -/

@[expose] public section
namespace X86

inductive ReadAheadOracle
  | watch (entry : Nat) (e : PageEntry)
  | fill (e : PageEntry) (a : FillOracle)
  | guestFill (e : PageEntry) (a : GuestFillOracle)
  | dirty (e : PageEntry) (a : GuestDirtyOracle)
  | read (target : Nat) (la : Bits 64) (values : List Byte) (missed : Nat) (code : Bool)

def ReadAhead.step (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging)
    (waiting : Bits 64)
    (acc : Access) (m : Mmu) (old : Option ReadAhead) : ReadAheadOracle →
      Option (MemEvent × Mmu × ReadAhead)
  | .watch k e => do
    let x ← (m.entries cpu r waiting acc)[k]?
    pure (Tlb.read (faults := false) (List.range' x.1 x.2.entryBytes) e, m,
      see x.1 (e.trim x.2) old)
  | .fill e a => do
    let x ← old
    let y ← Tlb.fill p cpu r m.tlb e a
    guardThen (!r.inGuest) (y.1, { m with tlb := y.2 }, x.note y.1)
  | .guestFill e a => do
    let x ← old
    let y ← GuestTlb.fill p cpu r m.guestTlb e a
    guardThen r.inGuest (y.1, { m with guestTlb := y.2 }, x.note y.1)
  | .dirty e a => do
    let x ← old
    let y ← GuestTlb.setDirty p cpu r m.guestTlb e (.linear waiting acc) a
    guardThen (r.inGuest && a.isNested) (y.1, { m with guestTlb := y.2 }, x.note y.1)
  | .read k la values missed code => do
    let x ← old
    let a ← (m.sources isRam r la)[k]?
    let inPage := !values.isEmpty && la.toNat % pageBytes + values.length ≤ᵇ pageBytes
    guardThen inPage
      ((Bytes.from a.2 values).read code, m,
        x.push ⟨a.1, la, false, false, code, .from a.2 values⟩ missed)

end X86
