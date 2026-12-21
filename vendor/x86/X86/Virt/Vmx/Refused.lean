-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem

/-! What an exit for a fault tells of the instruction. SDM 3C 30.2.1 and 30.2.5. -/

@[expose] public section
namespace X86

/-- Whether the program reads what it located for a write to `la`, on a path where memory is zero
and no page faults. Places located for a write lie above all others. The answer is open if the
place is read by an access of its own, or is not reached after a load was `guessed`. -/
def Prog.readsFirst {α : Type} (la : Bits 64) (guessed : Bool) : Prog α → Option Bool
  | .ask (.translate x acc) k =>
    readsFirst la guessed (k (.ok (x.toNat + if acc.stores then 2 ^ 64 else 0)))
  | .ask (.load loc) k | .ask (.rmw _ loc _) k =>
    match loc.any (· % 2 ^ 64 == la.toNat) with
    | true => if loc.contains la.toNat then none else some true
    | false => readsFirst la true (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.store _ bytes) k =>
    match bytes.loc.contains (la.toNat + 2 ^ 64) with
    | true => some false
    | false => readsFirst la guessed (k ())
  | .ask (.any _) k => readsFirst la guessed (k 0)
  | .ask (.choice _) k => readsFirst la guessed (k false)
  | .ask (.fence _) k | .ask (.persist _) k => readsFirst la guessed (k ())
  | .ret _ => if guessed then none else some false
  | _ => none

/-- An exit for the fault reports the length of the instruction. -/
def Exception.tellsLength : Exception → Bool
  | .divideError | .boundRange | .invalidTss _ | .segmentNotPresent _ | .stackFault _
  | .generalProtection _ | .pageFault _ _ _ | .x87Error | .alignmentCheck _ | .simdError => true
  | _ => false

/-- The same program, which says where the instruction ends before such faults, and before a nested
fault what `whole` does at the address. -/
def Prog.notingReads {α : Type} (whole : Prog α) (next : Bits 64) : Prog α → Prog α
  | .ask q k => .ask q fun a => notingReads whole next (k a)
  | .exit (.raise (.pageFault la acc (.nested f))) =>
    .ask (.virt (.notify (.refused next (whole.readsFirst la false)))) fun _ =>
      .exit (.raise (.pageFault la acc (.nested f)))
  | .exit (.raise e) =>
    if e.tellsLength then
      .ask (.virt (.notify (.refused next none))) fun _ => .exit (.raise e)
    else .exit (.raise e)
  | t => t

def Virt.notingReads (m : Sem Unit) : Sem Unit := fun c r =>
  let prog := m c r
  prog.notingReads r.rip prog

end X86
