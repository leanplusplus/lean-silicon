-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.AvicWindow

/-! A guest's accesses to its interrupt controller under AVIC. APM 2 Table 15-22 and 15.29.10. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb VirtualApic
variable (g : SvmGuest)

/-- `count` registers from `first` on. -/
def among (first count register : Nat) : Bool := first ≤ᵇ register && register <ᵇ first + 16 * count

def isExtendedLvt : Nat → Bool := among extendedLvt 8

/-- Extended LVT entries may fault even with the feature (AMD erratum 1458). Unused numbers
among the extended registers usually fault (against APM 2 15.29.8.1; from 580H, Table 15-22). -/
def faults (register : Nat) (writes : Bool) : Sem Bool := do
  if isExtendedLvt register then
    if (← cpu).has .avicExtendedLvt then anyBool else pure true
  else if among (extended + 0x30) 5 register || extendedLvt <ᵇ register then do
    pure (!(← shows .avicFree))
  else pure ([apr, currentCount].contains register || extended ≤ᵇ register ||
    (writes && ([version, ppr].contains register || among isr 24 register)))

def traps (register : Nat) : Bool :=
  [apicId, esr, divider].contains register || among remoteRead 4 register ||
    among timer 7 register || isExtendedLvt register

def exitIfFaults (register : Nat) (writes : Bool) : Sem Unit := do
  when (← faults register writes) do
    vmExit (.svm ⟨SvmExit.noAcceleration, some (accessInfo register writes), none,
      ← avicNextRip, []⟩)

/-- The busy bit and reserved bits usually stay as written. -/
def tidyIcr : Sem Unit := whenShown .avicFree do
  let x := (← g.apic.read icrLow).zext 64
  let kept ← disturb (x &&& ~~~ApicMsr.icrBits.setBit 12 false) x
  g.apic.write icrLow (kept.zext 32)

/-- What follows a write that has reached the page. -/
def afterWrite (register : Nat) : Sem Unit := do
  if register == tpr then do g.writeTpr ((← g.apic.read tpr).field 4 4)
  else if register == eoi then g.writeEoi
  else if register == icrLow then do
    g.tidyIcr
    g.send ((← g.apic.read icrHigh) ++ (← g.apic.read icrLow))
  else when (traps register) (g.trap SvmExit.noAcceleration (accessInfo register true) none)

/-- Other accesses are undefined (APM 2 16.3.2). An exchange is usually refused as a write. Whether
it counts as a bus lock is not modelled. -/
def admit (x : ApicUse) : Sem Unit := do
  stuckUnless (x.offset % 16 == 0 && x.size == 4)
  when x.locks do
    stuckIf (g.vmcb.intercepts SvmExit.busLock || (← detectsBusLocks))
  whenShownIf .avicFree x.locks (exitIfFaults x.offset false)
  exitIfFaults x.offset x.writes

/-- A write that has no other effect is a plain store. Others act once they have reached the page,
which may be before older non-temporal stores. -/
def throughAvic (m : Sem Unit) : Sem Unit := do
  let uses ← throughApicPage g.apic g.admit m
  Sem.forM (fun x => do
    let waits ← anyBool
    if waits then fence .drain else g.apic.awaitWrite x.offset
    g.afterWrite x.offset
    when (!waits) (fence .drain))
    (uses.filter fun x => x.writes && ([tpr, eoi, icrLow].contains x.offset || traps x.offset))

def isVirtualMsr (index : Bits 32) : Bool := g.vmcb.flag x2AvicEnable && ApicMsr.inRange index

/-- The checks of x2APIC mode come first. The host must be in that mode. -/
def msrRegister (index : Bits 32) : Sem Nat := do
  stuckUnless (← ask .readApic).x2Mode
  (Msr.ofIndex index).checkPresent
  pure (ofMsr index)

def readApicMsr (index : Bits 32) : Sem (Bits 64) := do
  let register ← msrRegister index
  gpIf (register == selfIpi)
  when (register == eoi) (unlessShown .avicFree gp)
  exitIfFaults register false
  let high ← if register == icrLow then g.apic.read icrHigh else pure 0#32
  pure (high ++ (← g.apic.read register))

/-- A write to a read-only register may exit as the table says. -/
def checkedValue (index : Bits 32) (v : Bits 64) : Sem (Bits 64) := do
  let c ← cpu
  let masks := fun (reg : ApicMsr) => (reg.writable c, reg.doubtful c)
  match (ApicMsr.ofIndex index).map masks with
  | some (some bits, doubtful) => do
    gpIf (!Bits.subsetOf v bits)
    ApicMsr.keptOf v doubtful
  | some (none, _) => do
    unlessShown .avicFree gp
    pure v
  | none => do
    maybe gp
    pure v

/-- EOI need not reach the page. -/
def writeApicMsr (index : Bits 32) (v : Bits 64) : Sem Unit := do
  let register ← msrRegister index
  let kept ← checkedValue index v
  gpIf (← showsIf .avicFree ((register == svr && ApicMsr.suppressesEoi v) ||
    (register == icrLow && [.lowest, .reserved, .extInt].contains (DeliveryMode.of v))))
  mayGpIf (register == timer && v.field 8 5 != 0)
  exitIfFaults register true
  unlessShown .apicWriteKeepsBuffer (fence .drain)
  if register == selfIpi then do
    whenShown .avicFree (g.apic.write selfIpi (kept.slice 0 32))
    asMeasured (!legalVector (kept.slice 0 8))
    g.send (Icr.toSelf kept)
  else do
    when (register == icrLow) (g.apic.write icrHigh (kept.slice 32 32))
    let write := g.apic.write register (kept.slice 0 32)
    if register == eoi then maybe write else write
    g.afterWrite register

end SvmGuest
end X86
