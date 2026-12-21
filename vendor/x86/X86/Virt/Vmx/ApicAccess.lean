-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Event

/-! Accesses to the APIC-access page go to the virtual-APIC page or exit. SDM 3C 32.4. -/

@[expose] public section
namespace X86
open Sem Virt VirtualApic

def Virt.ApicUse.touch (x : ApicUse) (reads : Bool) (loc : Loc) : ApicUse :=
  let size := loc.foldl (fun n a => max n (a + 1 - (apicWindow + x.offset))) x.size
  { x with size := size, reads := x.reads || (reads && x.size == 0 && size != 0) }

/-- What the program does in the window, on a path where memory is zero and no page faults.
A fault tells nothing once a value was `guessed`. -/
def Prog.apicUse {α : Type} (guessed : Bool) (x : ApicUse) : Prog α → Option ApicUse
  | .ask (.translate la _) k => apicUse guessed x (k (.ok la.toNat))
  | .ask (.load loc) k => apicUse true (x.touch true loc) (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.rmw _ loc _) k =>
    let locks := x.locks || loc.any (apicWindow ≤ᵇ ·)
    apicUse true { x.touch true loc with locks := locks } (k (Bits.ofNat (8 * loc.length) 0))
  | .ask (.store _ bytes) k => apicUse guessed (x.touch false bytes.loc) (k ())
  | .ask (.any _) k => apicUse guessed x (k 0)
  | .ask (.choice _) k => apicUse guessed x (k false)
  | .ask (.platform (.portIn port)) k => apicUse guessed x (k (Bits.ofNat port.width.size.bits 0))
  | .ask (.fence _) k | .ask (.persist _) k | .ask (.virt (.notify _)) k =>
    apicUse guessed x (k ())
  | .ret _ => some x
  | .exit _ => if guessed && x.size == 0 then none else some x
  | _ => if x.size == 0 then none else some x

def Translation.apicOffset : Translation → Option Nat
  | .pageFault (.nested f) => if f.reachesApic then some (f.target.address % pageBytes) else none
  | _ => none

def Exception.reachesApic : Exception → Bool
  | .pageFault _ _ cause => (Translation.pageFault cause).apicOffset.isSome
  | _ => false

/-- A shadow stack on the controller's page may fault (Intel erratum SPR99). -/
def Virt.orSpurious (e : Exception) : Sem Exception :=
  match e with
  | .pageFault la acc _ =>
    if e.reachesApic && acc.isShadow then anyOf e [.pageFault la acc .permissions] else pure e
  | _ => pure e

def Exception.asWrite : Exception → Exception
  | .pageFault la acc (.nested f) =>
    let write := { f.target.access with kind := .write }
    .pageFault la acc (.nested { f with target.access := write })
  | e => e

def Choice.isProbe : Choice → Bool
  | .repProbesTarget => true
  | _ => false

def Req.written : Req → Loc
  | .store _ bytes => bytes.loc
  | .rmw _ loc _ => loc
  | _ => []

def Req.touched : Req → Loc
  | .load loc => loc
  | q => q.written

/-- What an operation has sent to the virtual-APIC page so far. -/
structure Redirected where
  write : Option ApicUse
  /-- Places whose use was not seen ahead, with the fault that exits. -/
  unseen : List (ApicUse × Exception)

def Redirected.add (s : Redirected) (x : ApicUse) (e : Exception) : Redirected :=
  ⟨if x.writes then some x else s.write, if x.size == 0 then (x, e) :: s.unseen else s.unseen⟩

namespace VmxGuest
variable {α : Type} (g : VmxGuest)

def writableRegisters : List Nat :=
  [apicId, tpr, eoi, ldr, dfr, svr, esr, divider] ++ (List.range 9).map (icrLow + 16 * ·)

def readableRegisters : List Nat :=
  version :: writableRegisters ++ (List.range 24).map (isr + 16 * ·)

def offers (registers : List Nat) (offset : Nat) : Bool :=
  offset == tpr || (g.delivers && [eoi, icrLow].contains offset) ||
    (g.vmcs.has .apicRegisters && registers.contains (offset - offset % 16))

/-- Either answer. Unlike `anyBool`, the first choice gives `true`. -/
def either : Prog Bool := (Prog.anyUpTo 1).bind fun k => .ret (k == 0)

/-- `numeric` ones use x87, vector, mask or tile registers. SDM 3C 32.4.4. -/
inductive Operation | basic | numeric | enter | other
  deriving DecidableEq

def readable (x : ApicUse) : Bool := !x.reads || g.offers readableRegisters x.offset

/-- IPI virtualization may let the command register be read (Intel erratum SPR164). -/
def fits (x : ApicUse) : Bool :=
  let sends := g.vmcs.has .ipiVirtualization
  let leaks := sends && [icrLow, icrHigh].contains (x.offset - x.offset % 16)
  let writable := !x.writes || g.offers writableRegisters x.offset || (sends && x.offset == icrLow)
  writable && (g.readable x || leaks) && x.offset % 16 + max x.size 1 ≤ᵇ 4

/-- A read of the place just written need not exit, and a lock may, against SDM 3C 32.4. -/
def virtualizes (kind : Operation) (doubtful : Bool) (write : Option ApicUse) (x : ApicUse) :
    Prog Bool :=
  let sameSize := fun (y : ApicUse) => x.size == y.size || x.size == 0 || y.size == 0
  let usual := g.fits x && write.all fun y => x.offset == y.offset && sameSize y
  let unsure := doubtful || !g.readable x || x.locks || (!x.writes && write.isSome)
  if x.size != 0 && !usual then .ret false
  else if kind == .numeric || (usual && unsure) then either
  else if x.size != 0 && kind == .basic then .ret true
  else (Prog.shows .apicExitsOptional).bind fun b => .ret (usual != b)

/-- The use that goes to the virtual-APIC page, if this one does. A shadow stack, ENTER's check
of the new top and the delivery of a fault that follows a write may exit. -/
def redirects (kind : Operation) (write : Option ApicUse) (acc : Access) (offset : Nat)
    (rest : Translation → Prog α) : Prog (Option ApicUse) :=
  let idle : ApicUse := ⟨offset, 0, !acc.stores, acc.stores, false⟩
  let seen := (rest (.ok (apicWindow + offset))).apicUse false idle
  let x := seen.getD idle
  let doubtful :=
    seen.isNone || acc.isShadow || (kind == .enter && x.size == 0) || g.apicWrite.isSome
  if acc.isFetch then .ret none else
  (g.virtualizes kind doubtful write x).bind fun b => .ret (if b then some x else none)

def noteWrite (x : ApicUse) : Prog Unit := .request (.virt (.notify (.writesApic x.offset)))

/-- An unseen use that turns out not to fit exits now. -/
def beforeRequest (s : Redirected) (q : Req) : Prog Unit :=
  let misfit := fun (x : ApicUse) => q.touched.contains (g.apic + x.offset) &&
    !(q.touched.head? == some (g.apic + x.offset) && g.fits { x with size := q.touched.length })
  match s.unseen.find? (misfit ·.1) with
  | some x => .exit (.raise x.2)
  | none =>
    Prog.forM noteWrite (s.write.filter fun x => q.written.contains (g.apic + x.offset)).toList

/-- ENTER counts as a write to the new top of the stack. A string instruction makes no extra
checks of the element that reaches the page. -/
def redirected (g : VmxGuest) (kind : Operation) (s : Redirected) : Prog α → Prog α
  | .ask (.translate la acc) k => .ask (.translate la acc) fun a =>
    match a with
    | .pageFault cause =>
      ((a.apicOffset.map (g.redirects kind s.write acc · k)).getD (.ret none)).bind fun found =>
        match found with
        | none => g.redirected kind s (k a)
        | some x =>
          g.redirected kind (s.add x (.pageFault la acc cause)) (k (.ok (g.apic + x.offset)))
    | _ => g.redirected kind s (k a)
  | .ask (.choice d) k =>
    if d.isProbe && g.oneElement then g.redirected kind s (k false)
    else .ask (.choice d) fun a => g.redirected kind s (k a)
  | .ask q k => (g.beforeRequest s q).bind fun _ => .ask q fun a => g.redirected kind s (k a)
  | .ret a =>
    (Prog.forM noteWrite (s.write.filter fun _ => kind == .enter).toList).bind fun _ => .ret a
  | .exit x => .exit x

/-- One operation: an instruction, an element of a string or a delivery. -/
def throughApic (kind : Operation) (m : Sem Unit) : Sem Unit := fun c r =>
  if g.vmcs.has .apicAccesses && g.vmcs.has .tprShadow then
    g.redirected kind ⟨none, []⟩ (watchingAccesses .debugTrapsInexact m c r)
  else m c r

/-- An exit may report any access of ENTER as a write. SDM 3C 30.2.1. -/
def enterThroughApic (m : Sem Unit) : Sem Unit :=
  onFault (g.throughApic .enter m) fun e => do
    when e.reachesApic (maybe (raise e.asWrite))
    raise e

end VmxGuest
end X86
