/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Machine Execution Status (`AsmCore.ExecStatus`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `Init`-only definitions,
  0 theorems).
- **Purpose & Key Exports**: ISA-agnostic machine execution status (`ExecStatus`).
-/

@[expose] public section

namespace AsmCore

/-- Execution status of the machine state. -/
inductive ExecStatus where
  | Running
  | Halted
  | Exited (code : BitVec 64)
  /-- Fatal signal termination (for example delivering `SIGABRT = 6` to the calling thread). -/
  | Signaled (sig : BitVec 7)
  /-- A panic entry point was reached (with `panic = abort`, never returns). -/
  | Panicked
  /-- A virtual-memory or physical-memory exhaustion condition occurred. -/
  | OutOfMemory
  | Exception (msg : String)
  deriving DecidableEq, Repr, Inhabited, BEq

end AsmCore
