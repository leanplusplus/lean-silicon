/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.ISA.Memory
public import Arm64.Trusted.ISA.State
public import Arm64.Trusted.ISA.Decode
public import Arm64.Trusted.ISA.Eval

/-!
# ARM64 Small-Step Operational Semantics (`Arm64.Semantics`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: OS-parametric supervisor-call relation (`SvcRel`, `SvcRel.ofFn`,
  `wrapSvcState`, `evalSvcRel`), program configuration (`CpuProgram OsExt VmExt`, defaulting `svc`
  to an architectural trap `.Exception "unhandled SVC"` with zero Linux syscall imports),
  instruction fetch and decode from executable memory (`CpuProgram.fetchMem`), single-step
  transition relation (`Step`), and multi-step closures (`Steps`, `StepsUntil`, `StepReaches`).
  Linux-specialized `Program` and `Program.linux` live in `Arm64/Trusted/Linux/` and
  `Arm64/Trusted/Syscalls.lean`.

Instructions are fetched directly from executable memory (`CpuProgram.fetchMem`) at a 4-byte
aligned `pc`. Because executable memory is never writable (`canWrite` requires `¬x`) and
`wrapSvcState` preserves frozen bytes (`Perm.frozen`), executable code stays immutable across
execution.
-/

@[expose] public section

namespace Arm64

/-- Supervisor-call (`SVC #0`) transition relation over architectural + OS state. -/
abbrev SvcRel (OsExt VmExt : Type) :=
  CpuState OsExt VmExt → CpuState OsExt VmExt → Prop

/-- Lift a deterministic supervisor-call handler function to a relational `SvcRel`. -/
def SvcRel.ofFn {OsExt VmExt : Type}
    (f : CpuState OsExt VmExt → CpuState OsExt VmExt) : SvcRel OsExt VmExt :=
  fun s s' => s' = f s

/-- Wrap a raw supervisor-call post-state `sRaw` to preserve frozen memory (`Perm.frozen`) and
    `tpidrEl0`, matching architectural user-space supervisor-call invariants. -/
def wrapSvcState {OsExt VmExt : Type}
    (s sRaw : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { sRaw with
    mem := ⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩
    tpidrEl0 := s.tpidrEl0 }

/-- Relational supervisor-call application: `s` transitions under `svc` to a raw post-state `sRaw`,
    wrapped to preserve frozen memory (`Perm.frozen`), `tpidrEl0`, and `sve.vlLen`, while
    nondeterministically havocing `Z[VL-1:128]` (`sve.zHigh`), `P0..P15` (`sve.pregs`), and
    `FFR` (`sve.ffr`) per the Linux AArch64 SVE syscall ABI (`Documentation/arch/arm64/sve.rst`,
    "System call behaviour", preserving `V0..V31` in `vregs` and the active vector length
    `sve.vlLen`). -/
def evalSvcRel {OsExt VmExt : Type}
    (svc : SvcRel OsExt VmExt)
    (s s' : CpuState OsExt VmExt) : Prop :=
  ∃ sRaw sve', svc s sRaw ∧ sve'.vlLen = s.sve.vlLen ∧
    s' = { wrapSvcState s sRaw with sve := sve' }

/-- AArch64 program configuration parameterized by OS state extension `OsExt` and per-byte VM
    metadata `VmExt`. Instructions are fetched directly from executable memory (`fetchMem`), and
    `SVC #0` transitions relationally via `svc` (defaulting to an architectural trap
    `SvcRel.ofFn (fun s => s.setStatus (.Exception "unhandled SVC"))`). -/
structure CpuProgram (OsExt : Type := Unit) (VmExt : Type := Unit) where
  svc : SvcRel OsExt VmExt :=
    SvcRel.ofFn (fun s => s.setStatus (.Exception "unhandled SVC"))

namespace CpuProgram

/-- The default `CpuProgram` traps on every `SVC #0`. -/
instance {OsExt VmExt : Type} : Inhabited (CpuProgram OsExt VmExt) := ⟨{}⟩

/-- Construct a `CpuProgram` configured with supervisor-call relation `svc`. -/
def ofSvc {OsExt VmExt : Type}
    (svc : SvcRel OsExt VmExt) : CpuProgram OsExt VmExt :=
  { svc := svc }

/-- Fetch and decode the instruction at `pc` from memory `m`: the 32-bit little-endian word at
    `pc`, which must be 4-byte aligned and executable (`Mem.canExec`); otherwise `none`
    (the real machine faults). -/
def fetchMem {OsExt VmExt : Type} (_prog : CpuProgram OsExt VmExt) (m : Mem VmExt) (pc : BitVec 64) :
    Option Instr :=
  if pc.toNat % 4 ≠ 0 then none
  else if !m.canExec pc 4 then none
  else decode (m.read32 pc)

end CpuProgram

/-- Trusted small-step operational semantics relation `Step prog s s'`.
    Non-`SVC #0` instructions execute deterministically via `exec`, `SVC #0` transitions
    relationally via `exec_svc` (`evalSvcRel prog.svc`), and unmapped/undecodable fetches halt via
    `halt_unmapped`. -/
inductive Step {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  /-- Execute one non-`SVC #0` instruction, fetched from memory and decoded, deterministically
      when `s.status = .Running`. -/
  | exec {s : CpuState OsExt VmExt} {inst : Instr}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.pc = some inst)
      (h_not_svc : inst ≠ .system false 0#16) :
      Step prog s (execInstPure inst s)
  /-- Execute one supervisor call `SVC #0`, fetched from memory and decoded, relationally via
      `evalSvcRel prog.svc` when `s.status = .Running`. -/
  | exec_svc {s s' : CpuState OsExt VmExt}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.pc = some (.system false 0#16))
      (h_svc : evalSvcRel prog.svc s s') :
      Step prog s s'
  /-- Halt when no valid instruction can be fetched at `s.pc` (unmapped, not executable,
      misaligned, or not decodable). -/
  | halt_unmapped {s : CpuState OsExt VmExt}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.pc = none) :
      Step prog s { s with status := .Halted }

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  | refl (s : CpuState OsExt VmExt) : Steps prog s s
  | step {s1 s2 s3 : CpuState OsExt VmExt} (h1 : Step prog s1 s2) (h2 : Steps prog s2 s3) :
      Steps prog s1 s3

/-- Reflexive-transitive execution of `prog` that stops as soon as `stop s` holds:
    no intermediate state prior to the final state satisfies `stop`. -/
inductive StepsUntil {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt)
    (stop : CpuState OsExt VmExt → Prop) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  | refl (s : CpuState OsExt VmExt) : StepsUntil prog stop s s
  | step {s1 s2 s3 : CpuState OsExt VmExt}
      (h_cont : ¬ stop s1)
      (h_step : Step prog s1 s2)
      (h_rest : StepsUntil prog stop s2 s3) :
      StepsUntil prog stop s1 s3

/-- Inductive demonic reachability (`AF done` with step-totality along every branch): from `s`,
    either `done s` holds immediately, or `s.status = .Running`, at least one `Step prog s s'`
    transition exists, and every successor `s'` satisfies `StepReaches prog done s'`.
    Unlike existential `∃ sf, Steps prog s sf ∧ done sf` or CTL `EF done ∧ AG safe`, this rules
    out both crashing branches and diverging branches under non-deterministic `Step`. -/
inductive StepReaches {OsExt VmExt : Type} [VmMeta VmExt] (prog : CpuProgram OsExt VmExt)
    (done : CpuState OsExt VmExt → Prop) :
    CpuState OsExt VmExt → Prop where
  | here {s : CpuState OsExt VmExt} (hdone : done s) :
      StepReaches prog done s
  | step {s : CpuState OsExt VmExt}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → StepReaches prog done s') :
      StepReaches prog done s

end Arm64
