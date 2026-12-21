-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Space

/-! The address space that a VMCS describes, and what an exit reports of it. -/

@[expose] public section
namespace X86
open Insn Sem

/-- `supported` is IA32_VMX_EPT_VPID_CAP. SDM 3C 27.6.11, 3D A.10. -/
def Vmcs.space (v : Vmcs) (host : Regs) (supported : Bits 64) : GuestSpace :=
  let pointer : EptPointer := v.get eptPointer
  let controls : EptControls :=
    { fiveLevels := pointer.levels == 5, accessedDirty := pointer.setsFlags
      shadowStacks := pointer.checksShadowStacks
      writeBack := pointer.memoryType == writeBackType.toNat
      modeBased := v.has .modeBasedExecute, pagingWrite := v.has .pagingWrite
      executeOnly := supported.bit EptCapability.executeOnly
      pages2m := supported.bit EptCapability.pages2m
      pages1g := supported.bit EptCapability.pages1g }
  { asid := if v.has .enableVpid then Bits.zext 32 (v.get vpid) else 0#32
    nested := if v.has .ept then some (.ept (PageEntry.frame pointer 12) controls) else none
    host := host.hostPaging, pdptes := guestPdptes.map v.get, refused := none
    sharesMisses := false
    logRoom := if v.has .pml then some (logRoom (v.get pmlIndex)) else none
    apicPage :=
      if v.has .apicAccesses then some (.host ((v.get apicAccess).toNat / pageBytes)) else none }

namespace Virt

/-- A bit that a VMX exit leaves undefined, with its usual value. -/
def usualBit (b : Bool) : Sem Bool := usually .vmxReportsFree b

/-- What an exit saves. SDM 3C 30.3.4. -/
def savedPdptes : Sem VmcsFields := do
  let r := (← regs).paging
  let loose := if ← shows .vmxReportsFree then everyBit else 0#64
  let blur := fun (e : Bits 64) =>
    disturb (loose &&& if e.bit 0 then 0xE00#64 else ~~~1#64) e
  let top ← if r.holdsPdptes then Sem.mapM blur r.guest.pdptes
    else Sem.mapM (fun _ => anyBits 64) Vmcs.guestPdptes
  pure (Vmcs.guestPdptes.zip top)

end Virt

namespace NestedFault
variable (f : NestedFault)

/-- The linear address is reported unless there is none. -/
def linear (address : Bits 64) : Option (Bits 64) :=
  if f.target.purpose == .direct || f.cause == .misconfigured then none else some address

def pageBits (advanced : Bool) : GuestAccessKind → Sem (Bits 3)
  | .page user writable executable =>
    if advanced then pure (Bits.ofFlags 3 [(0, user), (1, writable), (2, !executable)])
    else anyBits 3
  | .largePage | .table | .direct => anyBits 3

/-- A write that reads its place first may also count as a read. SDM 3C 30.2.1. -/
def alsoRead : (readsFirst : Option Bool) → Sem Bool
  | some true => Virt.usualBit true
  | some false => pure false
  | none => anyBool

/-- All but the bits that depend on the instruction. SDM 3C Table 30-7, Intel erratum EMR96. -/
def qualification (pointer : EptPointer) (supported : Bits 64) (modeBased : Bool)
    (readsFirst : Option Bool) : Sem (Bits 64) := do
  let acc := f.target.access
  let table := f.target.purpose.isTable
  let read ← if !acc.stores || (table && pointer.setsFlags) then pure !acc.isFetch
    else alsoRead (if table then some true else readsFirst)
  let user ← if modeBased then pure f.user else Virt.usualBit f.user
  let checked := pointer.checksShadowStacks && f.cause == .permissions
  let shadow ← if checked then pure f.shadow else Virt.usualBit false
  let writable ← if acc.isFetch && f.shadow then anyOf true [f.writable] else pure f.writable
  let page ← pageBits (supported.bit EptCapability.advancedReports) f.target.purpose
  let known := f.target.purpose != .direct
  pure ((Bits.ofFlags 64
    [(0, read), (1, acc.stores), (2, acc.isFetch), (3, f.readable), (4, writable),
     (5, f.executable), (6, user), (7, known), (8, known && !table), (13, acc.isShadow),
     (14, shadow)]).splice 9 page)

end NestedFault
end X86
