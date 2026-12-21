/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.SveEvalMem
public import Arm64.Trusted.ISA.SveEvalArith
public import Arm64.Trusted.ISA.SveEvalFp

/-!
# ARMv9 SVE / SVE2 Top-Level Instruction Evaluator (`Arm64.Trusted.ISA.SveEval`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Dispatches `Arm64.execSveInst` across `Arm64.Sve.execMemOrCtrl?`
  (Groups A–B: VL, predicate/FFR control, and memory), `Arm64.Sve.execArith?` (Groups C–E: SVE &
  SVE2 integer ALU, bitwise, shifts, compares, moves, permutes, reductions, widening/narrowing/DSP),
  and `Arm64.Sve.execFp?` (Group F: SVE floating-point).
-/

@[expose] public section

namespace Arm64

/-- Execute one decoded ARMv9 SVE/SVE2 instruction (`SveInstr`) over architectural `CpuState`. -/
def execSveInst {OsExt VmExt : Type} [VmMeta VmExt] (op : SveInstr)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  match Sve.execMemOrCtrl? op s with
  | some s' => s'
  | none =>
    match Sve.execArith? op s with
    | some s' => s'
    | none =>
      match Sve.execFp? op s with
      | some s' => s'
      | none => s.setStatus (.Exception "unimplemented SVE instruction")

end Arm64
