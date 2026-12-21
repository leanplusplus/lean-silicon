/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanSilicon.LowIR.AST

namespace LeanSilicon.LowIR

structure CheckError where
  func : String
  msg : String
  deriving Repr, BEq, Inhabited

instance : ToString CheckError where
  toString e := s!"[{e.func}] {e.msg}"

/-- Check structural well-formedness, block-arg arity, stack slot indices, and DOIT/CT
    restrictions for `fn.secret = true` functions. -/
def checkFunc (fn : Func) : Array CheckError := Id.run do
  let mut errs : Array CheckError := #[]
  let err (m : String) : CheckError := { func := fn.name, msg := m }
  if fn.blocks.isEmpty then
    return #[err "function has no basic blocks"]
  if fn.blocks[0]!.id != 0 then
    errs := errs.push (err s!"entry block must have id 0, got {fn.blocks[0]!.id}")
  if !fn.blocks[0]!.params.isEmpty then
    errs := errs.push (err "entry block must have empty block params (use fn.params)")
  -- Map block id -> expected param count
  let mut blockArity : Array (BlockId × Nat) := #[]
  for b in fn.blocks do
    if blockArity.any (·.1 == b.id) then
      errs := errs.push (err s!"duplicate block id {b.id}")
    blockArity := blockArity.push (b.id, b.params.size)
  let lookupArity (bid : BlockId) : Option Nat :=
    (blockArity.find? (·.1 == bid)).map (·.2)
  -- Collect all defined VRegs across fn (entry params + block params + instr defs)
  let mut allDefs : Array VReg := fn.params
  for b in fn.blocks do
    for p in b.params do
      allDefs := allDefs.push p
    for ins in b.instrs do
      if let some d := ins.defReg? then
        allDefs := allDefs.push d
  let isDefined (v : VReg) : Bool := allDefs.contains v
  for b in fn.blocks do
    for ins in b.instrs do
      for u in ins.useRegs do
        if !isDefined u then
          errs := errs.push (err s!"block {b.id}: use of undefined vreg v{u}")
      match ins with
      | .stackAddr _ slot =>
        if slot >= fn.stackSlots.size then
          errs := errs.push (err s!"block {b.id}: invalid stack slot {slot}")
      | .bin _ op _ _ =>
        if fn.secret && !op.isDoit then
          errs := errs.push (err s!"block {b.id}: non-DOIT op {repr op} forbidden in @[secret] function")
      | .un _ op _ =>
        if fn.secret && !op.isDoit then
          errs := errs.push (err s!"block {b.id}: non-DOIT unary op {repr op} forbidden in @[secret] function")
      | .fconst .. =>
        if fn.secret then
          errs := errs.push (err s!"block {b.id}: floating-point constant forbidden in @[secret] function")
      | .hwTimer .. | .hwWfi | .hwWfe | .hwSev | .armSysRegRead .. | .armSysRegWrite .. | .x86HasRdrand .. | .x86RdrandTry .. =>
        if fn.secret then
          errs := errs.push (err s!"block {b.id}: hardware timer/sysreg/wfi/rdrand op forbidden in @[secret] function")
      | .call _ _ _ _ _ => pure ()
      | .callIndirect _ _ _ _ _ => pure ()
      | _ => pure ()
    for u in b.term.useRegs do
      if !isDefined u then
        errs := errs.push (err s!"block {b.id} terminator: use of undefined vreg v{u}")
    match b.term with
    | .ret _ => pure ()
    | .jmp t args =>
      match lookupArity t with
      | none => errs := errs.push (err s!"block {b.id}: jmp to unknown block {t}")
      | some n =>
        if args.size != n then
          errs := errs.push (err s!"block {b.id}: jmp to block {t} passes {args.size} args, expected {n}")
    | .br _ tb ta fb fa publicCond =>
      if fn.secret && !publicCond then
        errs := errs.push (err s!"block {b.id}: non-public conditional branch forbidden in @[secret] function")
      match lookupArity tb with
      | none => errs := errs.push (err s!"block {b.id}: br true target {tb} does not exist")
      | some n =>
        if ta.size != n then
          errs := errs.push (err s!"block {b.id}: br true target {tb} expects {n} args, got {ta.size}")
      match lookupArity fb with
      | none => errs := errs.push (err s!"block {b.id}: br false target {fb} does not exist")
      | some n =>
        if fa.size != n then
          errs := errs.push (err s!"block {b.id}: br false target {fb} expects {n} args, got {fa.size}")
  return errs

def checkModule (m : Module) : Array CheckError :=
  m.funcs.foldl (fun acc f => acc ++ checkFunc f) #[]

end LeanSilicon.LowIR
