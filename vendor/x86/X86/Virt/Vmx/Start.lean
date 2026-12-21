-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.VmxSupport

/-! What an Intel host holds when a run starts in VMX root operation. SDM 3C 27.1 and 27.11. -/

@[expose] public section
namespace X86

/-- The lease, with all its bytes seen as `memory` holds them. -/
def Lease.seeing (x : Lease) (memory : Contents) : Lease :=
  { x with seen := (List.range' x.start x.size).map fun a => (a, memory.get a) }

/-- The leases of VMXON and VMPTRLD, on regions of `size` bytes. -/
def VmxRoot.leases (x : VmxRoot) (size : Nat) : List Lease :=
  ⟨x.region, 4, false, []⟩ :: ⟨x.region + 4, size - 4, true, []⟩ ::
    x.active.flatMap fun v => [⟨v.1 + 3, 1, false, []⟩, ⟨v.1 + 8, size - 8, true, []⟩]

/-- A processor that is in root operation when the run starts, with no record of earlier exits. -/
def Virt.ofRoot (x : VmxRoot) (c : CpuModel) (memory : Contents) : Virt :=
  { Virt.initial with
    mode := .vmxRoot { x with left := [] }
    leases := (x.leases c.vmx.regionBytes).map (·.seeing memory) }

end X86
