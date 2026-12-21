/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Ascii

/-!
# Trusted Pure ASCII Decimal Formatting and Parsing (`Arm64.Trusted.Pure.Ascii`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems). Safe for import by untrusted `Proofs/Pure/` modules (`D10.A`).
- **Purpose & Key Exports**: Re-exports computable base-10 ASCII byte formatting and parsing
  functions from `AsmCore.Pure.Ascii` under `Arm64`.
-/

@[expose] public section

namespace Arm64
export AsmCore (
  natToDigits10Aux natToDigits10 formatDecimalNat formatDecimalInt
  parseDecimalNat parseDecimalUInt parseDecimalU64 parseDecimalU32
  parseDecimalInt parseDecimalSInt parseDecimalI64
)
end Arm64
