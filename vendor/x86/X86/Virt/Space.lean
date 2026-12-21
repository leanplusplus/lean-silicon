-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Virt.ControlMemory
public import X86.Machine.Guest.TlbFlush
public import X86.Machine.Guest.GuestTlb

/-! How entries and exits switch address spaces. -/

@[expose] public section
namespace X86
open Insn Sem

def Regs.hostPaging (r : Regs) : HostPaging :=
  ⟨r.efer.lma, r.cr4.la57, r.cr4.pae, r.cr4.pse, r.efer.nxe, r.cr0.cd, r.pat⟩

/-- The log of dirty pages has 512 entries and is filled downwards. SDM 3C 31.3.6,
APM 2 15.25.15. -/
def logRoom (index : Bits 64) : Nat := if index.toNat <ᵇ 512 then index.toNat + 1 else 0

namespace Virt

def changeTlb (v : TlbOp) : Sem Unit := ask (.changeTlb v)

/-- Before an entry or exit, with whether long mode is on after it. -/
def leaveLongModeUnless (long : Bool) : Sem Unit := do
  whenShownIf .switchLosesRegisters ((← regs).efer.lma && !long)
    (Sem.forM ControlReg.forgetRegisters (List.range' 8 24))

def flushEach (flushes : List TlbFlush) : Sem Unit :=
  Sem.forM (fun f => changeTlb (.flush f)) flushes

/-- The flushes come before the walker sees the new registers. -/
def switchTo (s : GuestSpace) (flushes : List TlbFlush) : Sem Unit := do
  flushEach flushes
  setVirt fun v => { v with space := s }
  commit
  unlessShown .guestSwitchKeepsPrefetch discardPrefetch

/-- Older stores reach memory first. -/
def flush (f : TlbFlush) : Sem Unit := do
  fence .drain
  changeTlb (.flush f)

/-- Take over what is cached for the new space. -/
def adoptCached : Sem Unit := do
  changeTlb .vmEntry
  misusedIf (← ask (.virt .unflushed))

def enterSpace (s : GuestSpace) : Sem Unit := do
  unlessShown .entryKeepsBuffer (fence .drain)
  switchTo s (if s.asid == 0#32 then [.withoutVpids] else [])
  adoptCached

/-- An exit for a nested fault starts with this. -/
def noteNestedFault : Exception → Sem Unit
  | .pageFault la acc (.nested f) => do
    misusedIf (f.cause == .misplaced)
    let a := f.target.address
    let q := if f.target.purpose == .direct then Lookup.physical a acc.kind else .linear la acc
    let site := q.site (← regs).paging a
    when (f.cause == .notPresent || f.cause == .permissions)
      (setVirt fun v => { v with space.refused := some site })
  | _ => pure ()

def settleNestedFault (r : Regs) : Sem Unit :=
  Sem.forM (fun site => changeTlb (.settle site)) r.virt.space.refused.toList

/-- The host's own translations may date from before the entry. An exit that flushes waits for
older stores. An exit to PAE paging and an entry that fails need not. -/
def leaveSpace (refused : Option GuestSpace) : Sem Unit := do
  let left := (← startRegs).paging.space.or refused
  let now ← regs
  misusedIf (now.cr0.pg && left.any fun s => s.asid != 0#32 && !s.host.sameMode now.hostPaging)
  let shared := if left.any (·.asid == 0#32) then [TlbFlush.withoutVpids] else []
  when (← startRegs).virt.inGuest do
    let early ← showsIf .pdptesPassStores now.paging.usesPae
    when (!early && !(← showsIf .exitKeepsBuffer shared.isEmpty)) (fence .drain)
  switchTo .blank shared
  settleNestedFault now
  dropPdptes
  when (← regs).paging.usesPae (flushEach shared)
  changeTlb .newControls

/-- The processor may fill the free entries at any time. -/
def openLog (page index : Bits 64) : Sem Unit := do
  let free := 8 * logRoom index
  when (free != 0) (occupy page.toNat free)
  when (free != pageBytes) (lease (page.toNat + free) (pageBytes - free))

/-- No flag is set from here on. Returns the new index. -/
def closeLog (page index : Bits 64) : Sem (Bits 64) := do
  persistVirt fun v => { v with space.logRoom := some 0 }
  let pages ← ask (.virt .logged)
  Sem.forM (fun x => storePhysical (page.toNat + 8 * (index.toNat - x.2)) (Bits.ofNat 64 x.1))
    pages.reverse.zipIdx
  return (index - Bits.ofNat 64 pages.length) &&& 0xFFFF#64

end Virt

def NestedFault.physical (f : NestedFault) : Bits 64 := Bits.ofNat 64 f.target.address

end X86
