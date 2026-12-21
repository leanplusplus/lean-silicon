-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.VirtualApic

/-! A guest's accesses to its APIC page go to the backing page instead. APM 2 15.29.3. -/

@[expose] public section
namespace X86.Virt
open Sem
variable {α : Type}

def toWindow : Translation → Translation
  | .pageFault (.nested f) =>
    if f.reachesApic then .ok (apicWindow + f.target.address % pageBytes)
    else .pageFault (.nested f)
  | a => a

/-- The place is in the window, but no register starts there. APM 2 16.3.2. -/
def offRegister : Translation → Bool
  | .ok a => apicWindow ≤ᵇ a && (a % 16 != 0 || a % pageBytes == 0)
  | _ => false

def fromWindow (page : VirtualApic) (loc : Loc) : Loc := loc.map (· % pageBytes + page)

def windowUse (loc : Loc) (reads writes : Bool) (t : Prog α) : Option (ApicUse × Prog α) :=
  if loc.all (· <ᵇ apicWindow) then none else
    some (⟨loc.headD 0 % pageBytes, loc.length, reads, writes, reads && writes⟩,
      if loc.all (apicWindow ≤ᵇ ·) then t else .exit (.stuck .system))

/-- The request, moved to `page`, if it names the window. A load may have been read ahead. -/
def inWindow (page : VirtualApic) : (q : Req) → Option (ApicUse × Prog q.Ans)
  | .load loc => windowUse loc true false
    (.ask (.virt (.isRam ((fromWindow page loc).headD 0))) fun _ =>
      .ask (.load (fromWindow page loc)) fun v => .ret (Bits.zext _ v))
  | .store kind bytes => windowUse bytes.loc false true
    (Prog.request (.store kind (bytes.map fun x => (x.1 % pageBytes + page, x.2))))
  | .rmw who loc f => windowUse loc true true
    (.ask (.rmw who (fromWindow page loc) fun x => Bits.zext _ (f (Bits.zext _ x)))
      fun v => .ret (Bits.zext _ v))
  | _ => none

/-- Each access is put to `admit`. A fault after a write is not modelled. -/
def redirected (page : VirtualApic) (admit : ApicUse → Prog Unit)
    (uses : List ApicUse) : Prog α → Prog (α × List ApicUse)
  | .ret a => .ret (a, uses)
  | .exit x => .exit (if uses.any (·.writes) then .stuck .system else x)
  | .ask (.translate la acc) k =>
    .ask (.translate la acc) fun a =>
      match offRegister (toWindow a) with
      | true => .exit (.stuck .system)
      | false => redirected page admit uses (k (toWindow a))
  | .ask q k =>
    match inWindow page q with
    | some x => (admit x.1).bind fun _ => x.2.bind fun a =>
      redirected page admit (uses ++ [x.1]) (k a)
    | none => .ask q fun a => redirected page admit uses (k a)

/-- Run an instruction whose accesses to the controller go to `page`, and return them. -/
def throughApicPage (page : VirtualApic) (admit : ApicUse → Sem Unit)
    (m : Sem Unit) : Sem (List ApicUse) := do
  let prog ← detach do
    watchingAccesses .debugTrapsInexact m
    regs
  let c ← cpu
  let r ← regs
  let ask := fun x => ((admit x).run c r).bind fun _ => .ret ()
  let x ← lift (redirected page ask [] prog)
  modifyRegs fun _ => x.1
  pure x.2

end X86.Virt
