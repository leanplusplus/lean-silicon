-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Intercept
public import X86.Virt.Svm.Insn

/-! The instructions that an SVM host can intercept, each with the faults that come first.
APM 2 15.8 to 15.11. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcb

def Insn.SvmOp.checks (op : SvmOp) : Sem Unit := faultsOf Req.isCheck op.exec

def Insn.SvmOp.exitCode : SvmOp → Nat
  | .vmrun _ => SvmExit.vmrun
  | .vmmcall => SvmExit.vmmcall
  | .vmload _ => SvmExit.vmload
  | .vmsave _ => SvmExit.vmsave
  | .stgi => SvmExit.stgi
  | .clgi => SvmExit.clgi
  | .skinit => SvmExit.skinit

def Req.onlyReads : Req → Bool
  | .translate _ _ | .load _ | .fence _ | .virt (.isRam _) => true
  | q => q.isCheck

namespace SvmGuest
variable (g : SvmGuest)

def exitWith (code : Nat) (info1 info2 : Option (Bits 64)) : Sem Unit := do
  vmExit (.svm ⟨code, info1, info2, some (← regs).rip, []⟩)

/-- `assist` is reported only with decode assists, which a hypervisor may hide in part. -/
def exitAfter (first : Sem Unit) (code : Nat) (assist : Option (Bits 64)) : Sem Unit :=
  when (g.vmcb.intercepts code) do
    first
    let c ← cpu
    let hidden ← anyBoolIf (assist.isSome && c.has .hypervisor && !c.has .decodeAssists)
    exitWith code (if c.has .decodeAssists || hidden then assist else none) none

def exitFirst (code : Nat) : Sem Unit := g.exitAfter (pure ()) code none

def allFaults (i : Instr) : Sem Unit := faultsOf Req.onlyReads i.dispatch

def addressBits (size : Size16Up) (seg : Seg) : Bits 6 :=
  Bits.ofNat 6 (8 * seg.number + size.bytes / 2)

/-- The segment and address size. IN and OUT use neither, but report a size prefix. -/
def portAddressing : PortInstr → Sem (Bits 6)
  | .ins _ size _ => pure (addressBits size .es)
  | .outs _ seg size _ => pure (addressBits size seg)
  | _ => do
    let size ← anyOf .b32 [if (← regs).in64BitMode then .b64 else .b16]
    pure ((← usual ((addressBits size .es).zext 64) everyBit).zext 6)

/-- The task's map of ports may be read before the host's. -/
def execPort (i : PortInstr) : Sem Unit := do
  let u ← portUse i
  let early ← anyBool
  let closed := anyMapBit (g.page iopmBase) u.numbers
  when (← par (when early u.port.authorize) closed).2 do
    when (!early) u.port.authorize
    let how := Bits.ofFlags 4 [(0, u.input), (2, u.string), (3, u.repeated)]
    let low := Bits.zext 16 ((← portAddressing i) ++ Bits.ofNat 3 u.port.bytes ++ how)
    exitWith SvmExit.ioio (some (Bits.zext 64 (u.port.number ++ low))) (some (← regs).rip)
  i.runAfter early

/-- SEV_STATUS is exempt. APM 2 15.34.10. -/
def interceptMsr (write : Nat) : Sem Unit := do
  let index ← readGpr .b32 .rcx
  let exempt := index.toNat == AmdMsr.sevStatus && (← cpu).has .sev
  when (g.vmcb.intercepts SvmExit.msr && !exempt) do
    requireCpl0
    let place := msrPlace [0, 0xC0000000, 0xC0010000] index
    when (place.isNone || (← anyMapBit (g.page msrpmBase) (place.toList.map (2 * · + write))))
      (exitWith SvmExit.msr (some (Bits.ofNat 64 write)) none)

/-- What an exit for MOV CR reports. -/
def moveInfo (operand : Gpr) : Option (Bits 64) :=
  some ((Bits.ofNat 64 operand.number).setBit 63 true)

def interceptCrWrite (cr : ControlReg) (src : Gpr) : Sem Unit := do
  let i := Instr.privileged (.movToCr cr src)
  let first := if cr.number == 4 then allFaults i else checksOf i
  g.exitAfter first (SvmExit.crWrite cr.number) (moveInfo src)
  let changed := (← readNative src) ^^^ (← regs).cr0.toBits
  when (cr.number == 0 && !Bits.subsetOf changed (bitsAt [1, 3]))
    (g.exitAfter first SvmExit.cr0Selective (moveInfo src))

/-- An old name for DR6 or DR7 usually counts under its own number. -/
def interceptDr (i : Privileged) (code : Nat → Nat) (dr : Bits 3) (operand : Gpr) : Sem Unit := do
  let n := if ← showsIf .debugAliasResolved (DebugReg.isAlias dr) then dr + 2#3 else dr
  g.exitAfter (checksOf (.privileged i)) (code n.toNat) (some (Bits.ofNat 64 operand.number))

def requireInvlpgb : Sem Unit := do
  udIf ((← cpu).has .tlbiControl && !g.vmcb.allowsInvlpgb)

/-- No virtual event would end a halt, whatever the interrupt shadow. One that is held back counts
as pending under `heldEventNotIdle`, and may under a clear GIF or a trap that is due. -/
def idle : Sem Bool := do
  let r := { (← regs) with interruptShadow := .none }
  let requests ← if g.vmcb.flag avicEnable then g.apic.vectors VirtualApic.irr else pure 0#256
  let pending := g.requested || g.nmiPending || requests != 0#256
  let counts ← if pending && !acceptsEvents r then anyBool
    else showsIf .heldEventNotIdle pending
  pure (!(counts || g.nmiDue r || g.interruptDue r))

def interceptPrivileged (i : Privileged) : Sem Unit :=
  let simple := fun code => g.exitAfter i.require code none
  let unnamed := fun code => g.exitAfter requireCpl0 code (some 0#64)
  match i with
  | .movFromCr dst cr => g.exitAfter requireCpl0 (SvmExit.crRead cr.number) (moveInfo dst)
  | .movToCr cr src => g.interceptCrWrite cr src
  | .clts => unnamed (SvmExit.crWrite 0)
  | .lmsw _ => Sem.forM unnamed [SvmExit.crWrite 0, SvmExit.cr0Selective]
  | .movFromDr dst dr => g.interceptDr i SvmExit.drRead dr dst
  | .movToDr dr src => g.interceptDr i SvmExit.drWrite dr src
  | .lidt _ _ => simple SvmExit.idtrWrite
  | .lgdt _ _ => simple SvmExit.gdtrWrite
  | .lldt _ => simple SvmExit.ldtrWrite
  | .ltr _ => simple SvmExit.trWrite
  | .invd => simple SvmExit.invd
  | .hlt => do
    simple SvmExit.hlt
    when (g.vmcb.intercepts SvmExit.idleHlt) do when (← g.idle) (simple SvmExit.idleHlt)
  | .invlpg a => do g.exitAfter requireCpl0 SvmExit.invlpg (some (← linearStart a))
  | .invlpga _ => simple SvmExit.invlpga
  | .rdmsr => g.interceptMsr 0
  | .wrmsr => g.interceptMsr 1
  | .wbinvd | .wbnoinvd | .repneWbinvd => simple SvmExit.wbinvd
  | .invlpgb _ => do
    whenShown .interceptOrder do
      g.exitAfter requireCpl0 SvmExit.invlpgb none
      when (← regs).inRealMode (g.exitFirst SvmExit.invlpgbIllegal)
    g.requireInvlpgb
    simple SvmExit.invlpgb
  | .tlbsync => do
    g.requireInvlpgb
    g.exitAfter (checksOf (.privileged i)) SvmExit.tlbsync none
  | .invpcid kind a => when (g.vmcb.intercepts SvmExit.invpcid) do
    i.require
    whenShown .invpcidReportFree do
      exitWith SvmExit.invpcid (some (← anyBits 64)) (some (← anyBits 64))
    exitWith SvmExit.invpcid (some (← linearStart a)) (some (← readNative kind))
  | .wrmsrns | .rdmsrlist | .wrmsrlist | .rdmsrImm _ _ | .wrmsrnsImm _ _ => stuck .system
  | .sysret _ | .sysexit _ | .erets | .eretu | .swapgs | .clac | .stac | .lkgs _ | .hreset =>
    pure ()

/-- The exit usually shows RF clear, as the instruction left it. -/
def saveFlags : Sem Unit := unlessShown .int1ExitKeepsRf do
  let flags := (← regs).systemFlags
  persist fun r => { r with systemFlags := flags }

def interceptSystem (i : SystemInstr) : Sem Unit :=
  match i with
  | .smsw _ => g.exitAfter checkUmip (SvmExit.crRead 0) (some 0#64)
  | .sidt _ _ => g.exitAfter checkUmip SvmExit.idtrRead none
  | .sgdt _ _ => g.exitAfter checkUmip SvmExit.gdtrRead none
  | .sldt _ => g.exitAfter selectorVisible SvmExit.ldtrRead none
  | .str _ => g.exitAfter selectorVisible SvmExit.trRead none
  | .rdtsc => g.exitAfter (checksOf (.system i)) SvmExit.rdtsc none
  | .cpuid => g.exitFirst SvmExit.cpuid
  | .rdtscp => g.exitAfter (checksOf (.system i)) SvmExit.rdtscp none
  | .rdpmc => g.exitAfter (allFaults (.system i)) SvmExit.rdpmc none
  | .rdpru => g.exitAfter (allFaults (.system i)) SvmExit.rdpru none
  | .rsm => g.exitFirst SvmExit.rsm
  | .rdpkru | .wrpkru | .rdpid _ | .random _ _ _ => pure ()
  | .urdmsr _ _ | .uwrmsr _ _ | .ptwrite _ _ => stuck .system

def interceptFar : FarInstr → Sem Unit
  | .int vector => g.exitAfter (pure ()) SvmExit.swint (some (vector.zext 64))
  | .int3 => g.exitFirst (SvmExit.exception VectorOf.breakpoint)
  | .int1 => g.exitAfter saveFlags SvmExit.icebp none
  | .into => do when (← regs).flags.of (g.exitFirst (SvmExit.exception VectorOf.overflow))
  | .iret _ => g.exitFirst SvmExit.iret
  | .jmpFar _ _ | .callFar _ _ | .retFar _ _ | .bound _ _ _ | .syscall | .sysenter => pure ()

def monitorFaults (allowed : Sem Unit) (i : WaitInstr) : Sem Unit := do
  allowed
  gpIf ((← readGpr .b32 .rcx) != 0#32)
  whenShown .interceptOrder (allFaults (.wait i))

/-- Without the feature, an address that the platform reserves may fault first.
APM 3 E.4.9, AMD erratum 1286. -/
def blockFaults (op : SvmOp) : Sem Unit := do
  op.checks
  let names := [SvmExit.vmrun, SvmExit.vmload, SvmExit.vmsave].contains op.exitCode
  mayGpIf (names && !(← cpu).has .vmcbAddressCheck)

/-- MWAIT need not count as armed, since a store may have ended the watch. -/
def interceptMwait (i : WaitInstr) : Sem Unit := do
  let checked := fun code => g.exitAfter (allFaults (.wait i)) code none
  when (!(← regs).monitored.isEmpty) (maybe (checked SvmExit.mwaitArmed))
  when (g.vmcb.intercepts SvmExit.mwaitArmed) (setMonitored [])
  checked SvmExit.mwait

def interceptWait (i : WaitInstr) : Sem Unit :=
  match i with
  | .monitor _ _ => g.exitAfter (monitorFaults requireMonitor i) SvmExit.monitor none
  | .monitorx _ _ => g.exitAfter (monitorFaults (pure ()) i) SvmExit.monitor none
  | .mwait | .mwaitx => g.interceptMwait i
  | .umonitor _ _ _ | .tpause _ | .umwait _ => stuck .system

/-- Exit if the host intercepts the instruction. -/
def intercept : Instr → Sem Unit
  | .privileged i => g.interceptPrivileged i
  | .system i => g.interceptSystem i
  | .far i => g.interceptFar i
  | .wait i => g.interceptWait i
  | .flag (.pushf _) => g.exitFirst SvmExit.pushf
  | .flag (.popf _) => g.exitFirst SvmExit.popf
  | .state .xsetbv => g.exitAfter requireXsave SvmExit.xsetbv none
  | .svm .vmmcall => do
    g.exitFirst SvmExit.vmmcall
    ud
  | .svm op => g.exitAfter (blockFaults op) op.exitCode none
  | .confidential (.snp _) | .confidential (.pvalidate _ _) => pure ()
  | .confidential _ | .move (.enqcmd _ _ _) | .tsx _ | .vmx _ => stuck .system
  | _ => pure ()

end SvmGuest
end X86
