-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Machine

/-! How a processor carries out a broadcast invalidation, and what it waits for. -/

@[expose] public section
namespace X86
variable {n : Nat} {Mem : Type}

/-- The target of `x` drops its early reads and the translations that `x` names, only stale ones if
`x` has expired. `rest` is still pending. -/
def Machine.shootdown (s : Machine n Mem) (x : PendingShootdown n)
    (rest : List (PendingShootdown n)) : Machine n Mem :=
  let c := s.processors.get x.target
  let mmu :=
    if x.expired then c.mmu.sweep c.regs.paging x.request
    else c.mmu.change c.regs.paging (.flush x.request)
  { s with
    processors := s.processors.set x.target { c with mmu := mmu, readAhead := none }
    platform.shootdowns := rest }

/-- The translations of `x` expire at its target, and the rest of `x` stays pending. -/
def Machine.splitShootdown (s : Machine n Mem) (x : PendingShootdown n)
    (rest : List (PendingShootdown n)) : Machine n Mem :=
  let c := s.processors.get x.target
  { s with
    processors := s.processors.set x.target { c with mmu := c.mmu.expire c.regs.paging x.request }
    platform.shootdowns := { x with expired := true } :: rest }

/-- The processor runs in another context than `x` names, and has nothing left to drop. -/
def Processor.bystander (c : Processor) (x : PendingShootdown n) : Bool :=
  (x.request.pcid.any (· != c.regs.paging.pcid) || !x.request.asids.has c.regs.paging.asid)
    && (if x.expired then c.mmu.stale else c.mmu).spared c.regs.paging x.request

/-- The choice that lets `f` skip a bystander. -/
def Processor.skippedUnder (c : Processor) (f : TlbFlush) : Choice :=
  if f.asids.has c.regs.paging.asid && !c.regs.paging.inGuest then .invlpgbSkipsBystander
  else .invlpgbSkipsOtherAsid

variable (cfg : Config n) (M : MemorySystem (Fin n) Mem)

/-- A shootdown has waited long enough for the stores of processor `i`. -/
inductive Machine.ShootdownOrdered (s : Machine n Mem) (x : PendingShootdown n) (i : Fin n) : Prop
  /-- Memory could serve a drain. The state after it is not kept. -/
  | drained {m : Mem} (served : M s.mem (.processor i, some (.fence .drain)) m) :
      ShootdownOrdered s x i
  | skipped (allowed : cfg.profile.allows (x.passing i)) : ShootdownOrdered s x i

/-- What a shootdown does to the code that processor `i` fetched early. -/
inductive Machine.ShootdownPrefetch (m : Mem) (i : Fin n) : Mem → Prop
  | dropped {t : Mem} (served : M m (.processor i, some (.fence .discardPrefetch)) t) :
      ShootdownPrefetch m i t
  | kept (allowed : cfg.profile.allows .invlpgbKeepsCode) : ShootdownPrefetch m i m

end X86
