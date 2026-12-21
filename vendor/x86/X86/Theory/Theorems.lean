-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Model
public import X86.Machine.Fair
public import X86.Exec.Interp
public import X86.Encode.Portable
public import X86.Theory.EqUpToRest
public import X86.Theory.Runs
public import X86.Theory.Tso

/-! The top-level statements. Those about an `isa` hold for every one, so for `x86`, and for every
configuration, valid or not. Each is proved in `Proofs`, under its name with a lower-case first
letter. -/

@[expose] public section
namespace X86.Theorems

/-! ## Memory -/

/-- The reference follows a run on any bytes that no `implicit` update or page walk writes, once
loads answered `early`, stores and fences are moved up as `Label.passes` allows. Reading ahead is
`unused` at the start. -/
def RunsAreEx86 : Prop :=
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (s t : X86Machine n) (ls : List (Label n))
    (shared : PAddr → Bool), (∀ i, (s.processors.get i).readAhead.all (·.unused shared)) →
    (machine isa cfg).Steps s ls t →
    (ls.filterMap Label.access).all (·.2.foreign.outside shared) →
    ∃ ks, Reordered Label.passes ls ks ∧
      Ex86Follows cfg.profile shared s.mem t.mem (ks.filterMap Label.dataAccess)

/-- The reference follows the memory system on any bytes that no `implicit` update or page walk
writes. The memory system can do whatever the reference does; both vendors allow the two choices. -/
def MemoryIsEx86 : Prop :=
  ∀ (π : Type) [DecidableEq π] (p : Profile) (m : Memory π) (h : List (Agent π × MemEvent)),
    (∀ (u : Memory π) (shared : PAddr → Bool), (x86Memory p).Trace m h u →
      h.all (·.2.foreign.outside shared) → Ex86Follows p shared m u h) ∧
    ∀ (s t : Ex86 π), p.allows .partialForwarding → p.allows .nonTemporalStoresReorder →
      m.Mirrors s → (ex86Memory p).Trace s h t → ∃ u, (x86Memory p).Trace m h u ∧ u.Mirrors t

/-- On plain and locked accesses to whole cells, the reference allows just what the machine of
Sewell et al. does. -/
def Ex86IsTso : Prop :=
  ∀ (π : Type) [DecidableEq π] (p : Profile) (cells : Cells)
    (accesses : Agent π → List (CellAccess cells)) (initial : Contents) (final : Nat → Nat),
    cells.disjoint →
    ((∃ h last, (ex86Memory p).Trace (.idle initial) h (.idle last) ∧
      cells.values last = final ∧ Performs h accesses) ↔
      TsoAllows (cells.values initial) final accesses)

/-! ## The machine -/

/-- A larger profile only adds steps. -/
def ProfileMonotone : Prop :=
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (q : Profile), cfg.profile.Le q →
    (machine isa cfg).Le (machine isa { cfg with profile := q })

/-- With `closed` devices, where the machine within `small` is never stuck, it can follow any run of
the machine within a larger set: the same steps through states equal up to unfinished instructions,
and fairly if that run is fair. -/
def SubsetMonotone : Prop :=
  ∀ (n : Nat) (small large : InstrSet) (cfg : Config n) (interrupts : ApicMessage → Bool)
    (r : ((x86Within large cfg).closed interrupts).Run),
    (∀ regs bytes i, small regs bytes i → large regs bytes i) →
    ((x86Within small cfg).closed interrupts).Defined (r.state 0) →
    ∃ q : ((x86Within small cfg).closed interrupts).Run, q.state 0 = r.state 0 ∧
      q.label = r.label ∧ (∀ t, (q.state t).EqUpToRest (r.state t)) ∧
      (Fair r.state r.label → Fair q.state q.label)

/-- The interpreter takes exactly the steps of the machine. -/
def InterpreterExact : Prop :=
  ∀ (n : Nat) (isa : Isa) (cfg : Config n) (s t : X86Machine n) (l : Label n),
    machine isa cfg s l t ↔ ∃ a, Interp.next isa cfg s a = some (l, t)

/-! ## Encoding -/

/-- Decoding undoes encoding. -/
def EncodeDecodes : Prop :=
  ∀ (d : Decode.Dialect) (i : Instr) (bytes : List Byte),
    encode d i = some bytes → decodeBytes d bytes = some i

/-- Every listed encoding decodes to the instruction. A caller that needs a certain length picks
one from the list. -/
def EncodingsDecode : Prop :=
  ∀ (d : Decode.Dialect) (i : Instr) (bytes : List Byte),
    bytes ∈ encodings d i → decodeBytes d bytes = some i

/-- Encoding fails only if no bytes decode to the instruction. -/
def EncodeComplete : Prop :=
  ∀ (d : Decode.Dialect) (i : Instr), i.Encodable d → ∃ bytes, encode d i = some bytes

/-- The bytes that portable encoding picks decode to the instruction in every dialect that extends
the base. -/
def EncodePortablyDecodes : Prop :=
  ∀ (base d : Decode.Dialect) (i : Instr) (bytes : List Byte),
    d.Extends base → encodePortably base i = some bytes → decodeBytes d bytes = some i

/-- Portable bytes decode to the instruction on either vendor and with more features. -/
def PortableEncodingsDecode : Prop :=
  ∀ (base d : Decode.Dialect) (i : Instr) (bytes : List Byte),
    d.Extends base → bytes ∈ portableEncodings base i → decodeBytes d bytes = some i

/-- Portable encoding fails only if some extension of the base has no bytes for the instruction. -/
def EncodePortablyComplete : Prop :=
  ∀ (base : Decode.Dialect) (i : Instr), (∀ d : Decode.Dialect, d.Extends base → i.Encodable d) →
    ∃ bytes, bytes ∈ portableEncodings base i ∧ encodePortably base i = some bytes

end X86.Theorems
