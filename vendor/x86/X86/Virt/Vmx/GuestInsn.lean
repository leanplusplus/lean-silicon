-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.StepTrap
public import X86.Virt.Vmx.GuestOps
public import X86.Virt.Vmx.Refused

/-! Every instruction that a guest runs. Faults for an invalid opcode, for privilege and for the
port map of the task go before most exits. SDM 3C 28.1, 28.3 and 33.3. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs Insn.SystemAccess

def Instr.jumps (i : Instr) : Bool :=
  match i.control with
  | .near _ | .farTransfer | .int | .syscall | .sysenter | .int1 | .uiret | .xbegin => true
  | _ => false

namespace VmxGuest
variable (g : VmxGuest)

/-- MOV DR exits before any fault. -/
def beforePrivilege : Privileged → Sem Unit
  | .movToDr dr src =>
    when (g.vmcs.has .movDrExiting) (exitWith VmxExit.debugReg (.move dr.toNat 0 src))
  | .movFromDr dst dr =>
    when (g.vmcs.has .movDrExiting) (exitWith VmxExit.debugReg (.move dr.toNat 1 dst))
  | .invpcid _ _ => g.needing .enableInvpcid (pure ())
  | .rdmsrlist | .wrmsrlist => g.needing .enableMsrLists (pure ())
  | _ => pure ()

/-- A trap that is due ends the halt, but an exit shows that it began. -/
def haltOwingTraps : Sem Unit := do
  let r ← regs
  if r.trapDue || r.stepsInstructions then halt else unlessTrapped (pure true) halt

def access : Privileged → SystemAccess
  | .movToCr cr src => { direct with writeCr := g.writeCr (.move cr.number 0 src) }
  | .movFromCr dst cr => { direct with readCr := g.readCr (.move cr.number 1 dst) }
  | .lmsw src => { direct with changeCr0 := fun f v => g.changeCr0 (lmswReport v src) f }
  | .clts => { direct with changeCr0 := fun f _ => g.changeCr0 (pure (.value 0x20#64)) f }
  | .rdmsr => { direct with readMsr := g.readOrExit VmxExit.rdmsr .nothing }
  | .wrmsr => { direct with writeMsr := g.writeOrExit VmxExit.wrmsr .nothing }
  | .wrmsrns => { direct with writeMsr := g.writeOrExit VmxExit.wrmsr (.value 1#64) }
  | .rdmsrImm dst n => { direct with readMsr := g.readOrExit VmxExit.rdmsrImm (namedMsr n dst) }
  | .wrmsrnsImm n src =>
    { direct with writeMsr := g.writeOrExit VmxExit.wrmsrnsImm (namedMsr n src) }
  | .rdmsrlist => { direct with readMsr := g.readListed }
  | .wrmsrlist => { direct with writeMsr := g.writeListed }
  | _ => direct

def runPrivileged (i : Privileged) : Sem Unit :=
  let run := i.execWith (g.access i)
  let unlessOn := fun c => g.runUnless run c (pure ())
  match i with
  | .erets | .eretu => g.keepingNmiBlocked run
  | .hlt => g.runUnless haltOwingTraps .hltExiting (pure ()) VmxExit.hlt (pure .nothing)
  | .rdmsrlist => do
    g.requireBitmaps VmxExit.rdmsrlist
    run
  | .wrmsrlist => do
    g.requireBitmaps VmxExit.wrmsrlist
    run
  | .lgdt size a => unlessOn .tableExiting VmxExit.tableRegister (ExitReport.table 2 size a)
  | .lidt size a => unlessOn .tableExiting VmxExit.tableRegister (ExitReport.table 3 size a)
  | .lldt x =>
    unlessOn .tableExiting VmxExit.systemSegment (ExitReport.numbered 2 (ExitReport.operand x))
  | .ltr x =>
    unlessOn .tableExiting VmxExit.systemSegment (ExitReport.numbered 3 (ExitReport.operand x))
  | .invlpg a => unlessOn .invlpgExiting VmxExit.invlpg (ExitReport.page a)
  | .invpcid kind a =>
    unlessOn .invlpgExiting VmxExit.invpcid (ExitReport.second kind (ExitReport.memory a))
  | .invd => exitWith VmxExit.invd .nothing
  | .wbinvd => unlessOn .wbinvdExiting VmxExit.wbinvd (pure .nothing)
  | .wbnoinvd => unlessOn .wbinvdExiting VmxExit.wbinvd (pure (.value 1#64))
  | .repneWbinvd => unlessOn .wbinvdExiting VmxExit.wbinvd do
    return .value (Bits.ofBool 64 (← shows .wbinvdHeedsRepne))
  | .sysret _ | .sysexit _ => do
    run
    g.mayDropNoted
  | .swapgs | .clac | .stac | .movToDr _ _ | .movFromDr _ _ | .lkgs _
  | .invlpga _ | .invlpgb _ | .tlbsync | .hreset | .movToCr _ _ | .movFromCr _ _ | .lmsw _ | .clts
  | .rdmsr | .wrmsr | .wrmsrns | .rdmsrImm _ _ | .wrmsrnsImm _ _ => run

def runSystem (i : SystemInstr) : Sem Unit :=
  let unlessOn := g.runUnless i.run
  let stored := unlessOn .tableExiting
  let counted := fun code =>
    withTsc g.tsc (unlessOn .rdtscExiting requireTsc code (pure .nothing))
  let drawn := fun size dst =>
    pure (ExitReport.nothing.adding
      ((.operandSize, OperandInfo.sizeNumber size) :: OperandInfo.register .reg1 dst))
  match i with
  | .cpuid => exitAfter (checksOf (.system i)) VmxExit.cpuid (pure .nothing)
  | .rdtsc => counted VmxExit.rdtsc
  | .rdtscp => g.needing .enableRdtscp (counted VmxExit.rdtscp)
  | .rdpid _ => g.needing .enableRdtscp i.run
  | .random .rdrand size dst => unlessOn .rdrandExiting (pure ()) VmxExit.rdrand (drawn size dst)
  | .random .rdseed size dst => unlessOn .rdseedExiting (pure ()) VmxExit.rdseed (drawn size dst)
  | .smsw dst => do
    requireSmsw
    dst.write (g.seen .cr0 (← regs).cr0.toBits)
  | .sgdt size a => stored checkUmip VmxExit.tableRegister (ExitReport.table 0 size a)
  | .sidt size a => stored checkUmip VmxExit.tableRegister (ExitReport.table 1 size a)
  | .sldt x =>
    stored selectorVisible VmxExit.systemSegment (ExitReport.numbered 0 (ExitReport.wordDest x))
  | .str x =>
    stored selectorVisible VmxExit.systemSegment (ExitReport.numbered 1 (ExitReport.wordDest x))
  | .rdpmc => unlessOn .rdpmcExiting requirePmc VmxExit.rdpmc (pure .nothing)
  | .urdmsr dst index => g.readUserMsr dst index
  | .uwrmsr index src => g.writeUserMsr index src
  | .rdpkru | .wrpkru | .rdpru | .ptwrite _ _ | .rsm => i.run

def runFar (i : FarInstr) : Sem Unit :=
  match i with
  | .int3 => do
    g.interceptTrap .int3 (pure 0#64)
    g.mayDropNoted
    i.run
  | .int1 => do
    g.recallNoted
    g.interceptTrap .int1 (debugQualification .int1)
    persistGuest { g with breakTrap := false, noted := 0#64 }
    i.run
  | .int vector => do
    readRedirection vector
    g.mayDropNoted
    i.run
  | .into => do
    when (← regs).flags.of do
      g.interceptTrap .into (pure 0#64)
      g.mayDropNoted
    i.run
  | .syscall => g.enterKernel i .syscall
  | .sysenter => g.enterKernel i .sysenter
  | .iret _ => g.keepingNmiBlocked i.run
  | .jmpFar _ _ | .callFar _ _ | .retFar _ _ | .bound _ _ _ => i.run

/-- Most of these exit at any privilege level. -/
def runVmx (op : VmxOp) : Sem Unit :=
  let exit := exitAfter op.requireDefined
  match op with
  | .vmxon a => exit VmxExit.vmxon (ExitReport.memory a)
  | .vmclear a => exit VmxExit.vmclear (ExitReport.memory a)
  | .vmptrld a => exit VmxExit.vmptrld (ExitReport.memory a)
  | .vmptrst a => exit VmxExit.vmptrst (ExitReport.memory a)
  | .vmread size dst field => do
    op.requireDefined
    g.shadowed vmreadBitmap field
      (do exitWith VmxExit.vmread (← ExitReport.second field (ExitReport.operand dst)))
      fun a v => VmxRoot.readField (g.vmFailValid a v) v size dst field
  | .vmwrite size field src => do
    op.requireDefined
    g.shadowed vmwriteBitmap field
      (do exitWith VmxExit.vmwrite (← ExitReport.second field (ExitReport.operand src)))
      fun a v => VmxRoot.writeField (g.vmFailValid a v) (g.setShadowVmcs a) v size field src
  | .invept kind a => exit VmxExit.invept (ExitReport.second kind (ExitReport.memory a))
  | .invvpid kind a => exit VmxExit.invvpid (ExitReport.second kind (ExitReport.memory a))
  | .vmxoff => exit VmxExit.vmxoff (pure .nothing)
  | .vmlaunch => exit VmxExit.vmlaunch (pure .nothing)
  | .vmresume => exit VmxExit.vmresume (pure .nothing)
  | .vmcall => exitWith VmxExit.vmcall .nothing
  | .vmfunc => g.execVmfunc
  | .seamcall => exit VmxExit.seamcall do
    requireCpl0
    pure .nothing
  | .enclv | .seamops | .seamret => ud

def runWait (i : WaitInstr) : Sem Unit :=
  let unlessOn := g.runUnless i.run
  let timed := fun code control => g.needing .enableUserWait (unlessOn .rdtscExiting requireTsc
    code (pure (ExitReport.nothing.adding (OperandInfo.register .reg1 control))))
  match i with
  | .monitor _ _ => unlessOn .monitorExiting requireMonitor VmxExit.monitor (pure .nothing)
  | .mwait => g.runUnless g.execMwait .mwaitExiting requireMonitor VmxExit.mwait armed
  | .umonitor _ _ _ => g.needing .enableUserWait i.run
  | .tpause control => timed VmxExit.tpause control
  | .umwait control => timed VmxExit.umwait control
  | .monitorx _ _ | .mwaitx => i.run

def runConfidential (i : Confidential) : Sem Unit :=
  match i with
  | .keyLocker (.loadiwkey first second) =>
    g.runUnless i.run .loadiwkeyExiting requireLoadiwkey VmxExit.loadiwkey
      (pure (ExitReport.nothing.adding [(.reg1, first.toNat), (.reg2, second.toNat)]))
  | .encls => do
    udIn8086Mode
    udUnlessCpl0
    when (g.vmcs.has .enclsExits) (g.exitIfListed enclsExiting VmxExit.encls)
    i.run
  | .getsec => exitAfter requireSmx VmxExit.getsec (pure .nothing)
  | .pconfig => g.needing .enablePconfig do
    udUnlessCpl0
    g.exitIfListed pconfigExiting VmxExit.pconfig
    i.run
  | .pbndkb => g.needing .enablePbndkb i.run
  | .tdcall => tdcall
  | .enclu | .snp _ | .pvalidate _ _ | .keyLocker _ => i.run

def interceptXsave : StateInstr → Sem Unit
  | .xsave .xsaves _ a => g.supervisorState VmxExit.xsaves a
  | .xrstor .xrstors _ a => g.supervisorState VmxExit.xrstors a
  | .xsetbv => do
    requireXsave
    requireCpl0
    exitWith VmxExit.xsetbv .nothing
  | .ldmxcsr _ | .vldmxcsr _ | .stmxcsr _ | .vstmxcsr _ | .vzeroupper | .vzeroall | .emms
  | .fxsave _ _ | .fxrstor _ _ | .xsave _ _ _ | .xrstor _ _ _ | .xgetbv => pure ()

/-- What `i` does in a guest, apart from the APIC-access page. -/
def altered (i : Instr) : Sem Unit :=
  match i with
  | .privileged k => do
    g.beforePrivilege k
    k.require
    g.runPrivileged k
  | .system s => g.runSystem s
  | .far f => g.runFar f
  | .wait w => g.runWait w
  | .vmx op => g.runVmx op
  | .confidential c => g.runConfidential c
  | .cache .pause => g.pause
  | .port p => do
    g.interceptPort p
    g.oneRound p.run
  | .state s => do
    g.interceptXsave s
    i.dispatch
  | .string s => g.oneRound s.run
  | .uintr (.senduipi index) => do
    udIf (!(← regs).cr4.uintr)
    execSenduipi (if g.vmcs.has .tprShadow then g.notifyVirtually else Upid.notify) (← gpr index)
  | _ => i.dispatch

def dispatch (i : Instr) : Sem Unit :=
  match i with
  | .string _ | .port (.ins _ _ _) | .port (.outs _ _ _ _) => g.altered i
  | .stack (.enter _ _ _) => g.enterThroughApic (g.altered i)
  | .bitOps (.crc32 _ _ _) => g.throughApic .numeric (g.altered i)
  | .move (.enqcmd _ _ _) | .stack _ | .branch _ | .far _ | .port _ | .flag _ | .segment _
  | .cache _ | .system _ | .privileged _ | .wait _ | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _
  | .confidential _ => g.throughApic .other (g.altered i)
  | .move _ | .exchange _ | .arithmetic _ | .shift _ | .bitOps _ =>
    g.throughApic .basic (g.altered i)
  | _ => g.throughApic .numeric (g.altered i)

def run (i : Instr) : Sem Unit := do
  notingReads (g.dispatch i)
  let again := !i.jumps && (← regs).rip == (← startRegs).rip
  whenVmx (·.endTimeout again)

end VmxGuest
end X86
