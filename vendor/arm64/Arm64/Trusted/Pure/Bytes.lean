/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes

/-!
# Trusted Pure Byte-Encoding and Lookup Definitions (`Arm64.Trusted.Pure.Bytes`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems). Safe for import by untrusted `Proofs/Pure/` modules (`D10.A`).
- **Purpose & Key Exports**: Re-exports little-endian byte/word conversions and lookup helpers from
  `AsmCore.Pure.Bytes` under `Arm64`, `Arm64.Obj`, and `Arm64.Process`.
-/

@[expose] public section

namespace Arm64
export AsmCore (
  leBytes16 leBytes32 leBytes64 leBytes128
  word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
end Arm64

namespace Arm64.Obj
export AsmCore.Obj (
  bytesLE wordOfBytesLE bytesOfWordLE
  lookup lookupUnique bytesAt
)
end Arm64.Obj

namespace Arm64.Process
export AsmCore.Process (
  bytesOfString listGetByte listReadU16LE listReadU32LE listReadU64LE
)
end Arm64.Process
