/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Align

/-!
# Trusted Pure Page and Alignment Definitions (`Arm64.Trusted.Pure.Align`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems). Safe for import by untrusted `Proofs/Pure/` modules (`D10.A`).
- **Purpose & Key Exports**: Re-exports 4 KiB page constants and alignment operations from
  `AsmCore.Pure.Align` (`Obj.pageSize`, `Obj.pageOf`, `Obj.lo12Of`, `Process.pageAlignDown`,
  `Process.pageAlignUp`, `Process.alignUp16`) under `Arm64.Obj` and `Arm64.Process`.
-/

@[expose] public section

namespace Arm64.Obj
export AsmCore.Obj (pageSize pageOf lo12Of)
end Arm64.Obj

namespace Arm64.Process
export AsmCore.Process (pageAlignDown pageAlignUp alignUp16)
end Arm64.Process
