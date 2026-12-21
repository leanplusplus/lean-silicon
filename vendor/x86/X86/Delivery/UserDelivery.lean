-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Delivery
public import X86.Sem.Progress

/-! Receiving user interrupts. A notification moves the posted vectors from the descriptor to the
processor, and delivery hands the highest one to the handler. SDM 3A 9.4.2 and 9.5. -/

@[expose] public section
namespace X86
open Sem

namespace UserDelivery

/-- Breakpoints watch the accesses. FRED may report a fault as nested; SDM 3A 8.3 is silent. -/
def asEvent (m : Sem Unit) : Sem Unit :=
  beforeFault (watchingAccesses .debugTrapsInexact m) do
    when (← regs).cr4.fred (maybe (persist fun r => { r with delivering := some .benign }))

def updateOwn (offset : Bits 64) (f : Bits 64 → Bits 64) : Sem (Bits 64) := do
  let r ← regs
  let loc ← locateLinear r (r.uintr.upidAddr + offset) 8 ⟨.write, .implicit, .b64⟩
    (raise (.generalProtection ⟨.none, true⟩))
  implicitRmw loc f

/-- Clear the mark that a notification is on its way, then take the posted vectors. -/
def collect : Sem Unit := do
  void (updateOwn 0#64 (·.setBit 0 false))
  let posted ← updateOwn 8#64 fun _ => 0#64
  setUintr fun u => { u with uirr := u.uirr ||| posted }

def stopAgain : Option Stop → Sem Unit
  | some s => do
    commit
    stop s
  | none => pure ()

/-- A processor that had stopped stops again, as SDM 3A 9.5.2 says of HLT. -/
def process (stopped : Option Stop) : Sem Unit := do
  notifyHost (.delivering (.external (← regs).uintr.uinv) (← regs).rip)
  asEvent collect
  unlessTrapped anyBool (stopAgain stopped)

/-- The notification is normally in service at the APIC, and is ended there. SDM 3A 9.5.1 does not
cover spurious interrupts or those of an external controller, which never enter service. They are
delivered as usual, or processed with or without ending another interrupt. -/
def notify (stopped : Option Stop) : Sem Unit := do
  let vector := (← regs).uintr.uinv
  if (← ask .readApic).isr.highest == some vector then do
    writeEoi
    process stopped
  else if ← anyBool then Delivery.run (.external vector)
  else do
    maybe writeEoi
    process stopped

/-- The top of the handler's frame, aligned down to 16. -/
def frameTop (r : Regs) : Bits 64 :=
  let adjust := r.uintr.stackAdjust
  (if adjust.bit 0 then adjust else r.gpr.get .rsp - adjust) &&& ~~~15#64

/-- A tagged stack pointer may be refused. -/
def enter : Sem Unit := do
  let r ← regs
  let vector := r.uintr.uirr.toNat.log2
  let words := [r.gpr.get .rsp, r.rflags, r.rip, Bits.ofNat 64 vector]
  jump r.uintr.handler
  when (Segmentation.tagged r (frameTop r - 8#64)) (maybe (raise (.stackFault .zero)))
  setGpr .rsp (frameTop r)
  void (par (fillSlots false (stackSlot 64) (words.map fun w => pure (.value w)) (pure ()))
    (when r.shadowActive (storeShadow (r.ssp - 8#64) r.rip)))
  moveStack (-32#64)
  when r.shadowActive (addSsp (-8#64))
  setTracker .waiting
  setUintr fun u => { u with uirr := u.uirr.setBit vector false, uif := false }
  setSystemFlags fun f => { f with tf := false, rf := false }
  modifyRegs fun s => { s with interruptShadow := .none }

def run : Sem Unit := do
  notifyHost .userInterrupt
  asEvent enter

end UserDelivery
end X86
