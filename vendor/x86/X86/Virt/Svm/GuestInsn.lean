-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Svm.Msr
public import X86.Virt.Svm.Intercept

/-! Instructions that act differently in an SVM guest. APM 2 15.14, 15.21, 15.30.5 and 15.33. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcb

def Req.locksBus : Req → Prog Bool
  | .rmw .lock loc _ =>
    if crossesLine (loc.headD 0) loc.length then .ret true
    else if Physical.aligned (loc.headD 0) loc.length then .ret false
    else Prog.shows .misalignedBusLock
  | _ => .ret false

/-- Count bus locks down from `left`, and do `spent` in place of one too many. A fault after a
lock is not modelled. -/
def Prog.countLocks {α : Type} (spent : Prog (α × Nat)) (left : Nat) (locked : Bool) :
    Prog α → Prog (α × Nat)
  | .ret a => .ret (a, left)
  | .exit x => .exit (if locked then .stuck .system else x)
  | .ask q k => q.locksBus.bind fun locks =>
    if locks && left == 0 then spent
    else .ask q fun a => countLocks spent (left - locks.toNat) (locked || locks) (k a)

namespace SvmGuest
variable (g : SvmGuest)

def limitingLocks (m : Sem Unit) : Sem Unit := do
  let prog ← detach do
    m
    regs
  let spent ← detach (vmExit (.svm ⟨SvmExit.busLock, some 0#64, some 0#64, none, []⟩))
  let x ← lift (Prog.countLocks spent (g.vmcb.field (8 * busLocks) 16) false prog)
  modifyRegs fun _ => x.1
  setControls (·.splice (8 * busLocks) (Bits.ofNat 16 x.2))

/-- The threshold is in cycles, which are not modelled. It usually has no effect on a count of
zero. -/
def countPause : Sem Unit := do
  let slow ← anyBoolIf (g.vmcb.pauseThreshold != 0)
  let restarts ← showsIf .pauseCountLoose (g.pauses != g.vmcb.pauseCount)
  let left := if slow || restarts then g.vmcb.pauseCount else g.pauses
  let early ← showsIf .pauseCountLoose (left == 1)
  let spared ← showsIf .svmEffectsFree (left == 0 && slow)
  when ((left == 0 && !spared) || early) (exitWith SvmExit.pause none none)
  setGuest { g with pauses := if slow then left else left - 1 }

/-- A scaled value may be ahead by at most the ratio's whole part plus 8. -/
def tsc : Sem (Bits 64 → Bits 64) := do
  let ratio ← tscRatio
  let ahead ← anyUpTo (if ratio == unscaled then 0 else (ratio >>> 32).toNat + 8)
  pure fun tsc => (scaledBy ratio tsc).slice 32 64 + Bits.ofNat 64 ahead + g.vmcb.word tscOffset

/-- Exit in place of a fault of this kind, after `first`. -/
def exitOnFault (like : Exception) (first : Sem Unit) (code : Nat) (m : Sem Unit) : Sem Unit :=
  onFault m fun e => do
    when (e.vector == like.vector) (g.exitAfter first code none)
    raise e

def saveResumeFlag : Sem Unit := whenShown .exitSetsRf persistResumeFlag

def virtualGif (op : SvmOp) (on : Bool) : Sem Unit :=
  if !g.vmcb.flag vGifEnable then op.exec else do
    op.require
    setControls (·.setFlag vGif on)

def virtualMove (op : SvmOp) : Sem Unit := do
  let host := g.vmcb.restore g.host (← cpu) (← regs)
  if !g.vmcb.virtualVmsave then op.exec
  else if g.vmcb.nests && host.in64BitMode then do
    blockFaults op
    op.runAt hostAddress
  else do
    op.checks
    exitWith op.exitCode none none

/-- An IRET that unmasks virtual NMIs usually leaves physical ones blocked, unless it enters
another task or virtual-8086 mode. A fault on the way to another task may find virtual NMIs
unmasked. -/
def execIret (i : Instr) : Sem Unit := do
  let start ← regs
  let unmask := change fun x => { x with vmcb := x.vmcb.setFlag vNmiMask false }
  let toTask := start.systemFlags.nt && !start.efer.lma && !start.in8086Mode
  beforeFault i.dispatch (when (g.vmcb.flag vNmiEnable && toTask) (maybe (persist unmask)))
  when (g.vmcb.flag vNmiEnable) do
    setControls (·.setFlag vNmiMask false)
    let now ← regs
    let enters := i.switchedTask start now || (now.inV86Mode && !start.inV86Mode)
    when start.nmiBlocked do
      let kept ← usually .iretHostNmisFree (g.vmcb.flag vNmiMask && !enters)
      modifyRegs fun r => { r with nmiBlocked := kept }

def virtualTpr : Bool := g.vmcb.flag vIntrMasking || g.vmcb.flag avicEnable

/-- What `i` does in a guest if it is not intercepted. Clearing EFER.SVME is undefined
(APM 2 3.1.7). -/
def exec (i : Instr) : Sem Unit :=
  match i with
  | .privileged (.movToCr .cr8 src) => do
    if g.virtualTpr then checksOf i else i.dispatch
    let v ← gpr src
    if !g.vmcb.flag avicEnable then setControls (·.setVTpr (Bits.zext 4 v)) else do
      storePhysical (g.apic + VirtualApic.tpr) (Bits.zext 8 (v <<< 4))
      g.writeTpr (v.field 0 4)
  | .privileged (.movFromCr dst .cr8) => do
    i.dispatch
    when g.virtualTpr (setGpr dst (Bits.ofNat 64 g.vmcb.vTpr))
  | .system .rdtsc | .system .rdtscp => do withTsc (← g.tsc) i.dispatch
  | .privileged .rdmsr => do withTsc (← g.tsc) (Privileged.rdmsr.runWith g.msrs)
  | .privileged .wrmsr => do
    Privileged.wrmsr.runWith g.msrs
    stuckUnless (← regs).efer.svme
  | .privileged (.invlpgb size) => do
    Privileged.require (.invlpgb size)
    g.exitOnFault (.generalProtection .zero) (pure ()) SvmExit.invlpgbIllegal i.dispatch
  | .far (.bound _ _ _) =>
    let code := SvmExit.exception Exception.boundRange.vector
    g.exitOnFault .boundRange saveResumeFlag code i.dispatch
  | .cache .pause => when (g.vmcb.intercepts SvmExit.pause) g.countPause
  | .port p => if g.vmcb.intercepts SvmExit.ioio then g.execPort p else i.dispatch
  | .far (.int vector) => guestInt (.software .interrupt vector)
  | .far (.iret _) => g.execIret i
  | .svm .stgi => g.virtualGif .stgi true
  | .svm .clgi => g.virtualGif .clgi false
  | .svm (.vmload size) => g.virtualMove (.vmload size)
  | .svm (.vmsave size) => g.virtualMove (.vmsave size)
  | _ => i.dispatch

/-- The instructions that kernels use on an APIC page. Others are not modelled there. -/
def reachesAvic : Instr → Bool
  | .move (.mov _ _) | .move (.movrs _ _ _) | .exchange (.xchg _ _ _) => g.vmcb.xAvic
  | _ => false

def run (i : Instr) : Sem Unit := do
  g.intercept i
  let m := if g.reachesAvic i then g.throughAvic (g.exec i) else g.exec i
  if g.vmcb.intercepts SvmExit.busLock then g.limitingLocks m else m

end SvmGuest

def Virt.onSvmHost (i : Instr) : Sem Unit := do
  match i, (← regs).efer.svme with
  | .privileged .rdmsr, true => Privileged.rdmsr.runWith svmMsrs
  | .privileged .wrmsr, true => Privileged.wrmsr.runWith svmMsrs
  | _, _ => i.dispatch

end X86
