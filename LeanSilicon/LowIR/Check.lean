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
  let mut maxV : Nat := 0
  for p in fn.params do
    maxV := max maxV p
  for b in fn.blocks do
    for p in b.params do
      allDefs := allDefs.push p
      maxV := max maxV p
    for ins in b.instrs do
      if let some d := ins.defReg? then
        allDefs := allDefs.push d
        maxV := max maxV d
      for u in ins.useRegs do
        maxV := max maxV u
    for u in b.term.useRegs do
      maxV := max maxV u
  let isDefined (v : VReg) : Bool := allDefs.contains v
  -- Conservative intra-procedural taint tracking for secret stack-slot contents and secret params.
  -- `@pub` parameters are excluded by the frontend; inter-procedural callee secrecy is checked
  -- by `checkModuleWithCallees`.
  let mut secretSlotAddr : Array Bool := Array.replicate (maxV + 1) false
  let mut secretTaint : Array Bool := Array.replicate (maxV + 1) false
  if fn.secret then
    for sp in fn.secretParams do
      if sp < secretTaint.size then
        secretTaint := secretTaint.set! sp true
    for spp in fn.secretPtrParams do
      if spp < secretSlotAddr.size then
        secretSlotAddr := secretSlotAddr.set! spp true
    let isSecretSlot (slot : Nat) : Bool :=
      match fn.stackSlots[slot]? with
      | some s => s.secret
      | none => false
    let mut maxBid : Nat := 0
    for b in fn.blocks do maxBid := max maxBid b.id
    let mut blockParams : Array (Array VReg) := Array.replicate (maxBid + 1) #[]
    for b in fn.blocks do blockParams := blockParams.set! b.id b.params
    for b in fn.blocks do
      for ins in b.instrs do
        match ins with
        | .stackAddr d slot =>
          if isSecretSlot slot then
            secretSlotAddr := secretSlotAddr.set! d true
        | _ => pure ()
    let mut changed := true
    for _ in [0 : fn.blocks.size + 4] do
      if !changed then break
      changed := false
      for b in fn.blocks do
        for ins in b.instrs do
          match ins with
          | .copy d s =>
            if secretSlotAddr.getD s false && !secretSlotAddr.getD d false then
              secretSlotAddr := secretSlotAddr.set! d true; changed := true
            if secretTaint.getD s false && !secretTaint.getD d false then
              secretTaint := secretTaint.set! d true; changed := true
          | .ctBarrier d s | .un d _ s =>
            if secretTaint.getD s false && !secretTaint.getD d false then
              secretTaint := secretTaint.set! d true; changed := true
          | .bin d op l r =>
            if (op == .add || op == .sub) &&
               (secretSlotAddr.getD l false || secretSlotAddr.getD r false) &&
               !secretSlotAddr.getD d false then
              secretSlotAddr := secretSlotAddr.set! d true; changed := true
            if (secretTaint.getD l false || secretTaint.getD r false) &&
               !secretTaint.getD d false then
              secretTaint := secretTaint.set! d true; changed := true
          | .select d c t f =>
            if (secretTaint.getD c false || secretTaint.getD t false || secretTaint.getD f false) &&
               !secretTaint.getD d false then
              secretTaint := secretTaint.set! d true; changed := true
          | .load d _ a _ =>
            if secretSlotAddr.getD a false && !secretTaint.getD d false then
              secretTaint := secretTaint.set! d true; changed := true
          | _ => pure ()
        let propEdge (bid : BlockId) (args : Array VReg) (tArr aArr : Array Bool) :
            Array Bool × Array Bool × Bool := Id.run do
          let ps := blockParams.getD bid #[]
          let mut t := tArr
          let mut a := aArr
          let mut ch := false
          for i in [0 : min ps.size args.size] do
            let p := ps[i]!
            let x := args[i]!
            if t.getD x false && !t.getD p false then
              t := t.set! p true; ch := true
            if a.getD x false && !a.getD p false then
              a := a.set! p true; ch := true
          return (t, a, ch)
        match b.term with
        | .jmp tgt args =>
          let (t, a, ch) := propEdge tgt args secretTaint secretSlotAddr
          secretTaint := t; secretSlotAddr := a; if ch then changed := true
        | .br _ tb ta fb fa _ =>
          let (t1, a1, c1) := propEdge tb ta secretTaint secretSlotAddr
          let (t2, a2, c2) := propEdge fb fa t1 a1
          secretTaint := t2; secretSlotAddr := a2; if c1 || c2 then changed := true
        | .ret _ => pure ()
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
      | .volatileLoad .. | .volatileStore .. | .atomicSub32 .. | .atomicFetchAdd32 .. | .atomicXchg32 .. =>
        if fn.secret then
          errs := errs.push (err s!"block {b.id}: volatile/atomic op forbidden in @[secret] function")
      | .load _ _ addr _ =>
        if fn.secret && secretTaint.getD addr false then
          errs := errs.push (err s!"block {b.id}: secret-tainted load address v{addr} forbidden in @[secret] function")
      | .store _ addr _ _ =>
        if fn.secret && secretTaint.getD addr false then
          errs := errs.push (err s!"block {b.id}: secret-tainted store address v{addr} forbidden in @[secret] function")
      | .call _ _ _ _ _ => pure ()
      | .callIndirect _ _ _ _ _ =>
        if fn.secret then
          errs := errs.push (err s!"block {b.id}: indirect call forbidden in @[secret] function")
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
    | .br cond tb ta fb fa publicCond =>
      if fn.secret && !publicCond then
        errs := errs.push (err s!"block {b.id}: non-public conditional branch forbidden in @[secret] function")
      if fn.secret && secretTaint.getD cond false then
        errs := errs.push (err s!"block {b.id}: branch on secret-tainted condition v{cond} forbidden in @[secret] function")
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

/-- Stricter module check verifying that direct calls inside `fn.secret = true` functions
    only target other `secret = true` functions in `m`, imported `@[secret]` callees recorded
    in `m.importedSecretCallees`, or symbols explicitly listed in `allowedCalls`. -/
def checkModuleWithCallees (m : Module) (allowedCalls : Array String := #[]) : Array CheckError := Id.run do
  let mut errs := checkModule m
  let secretSyms : Array String := m.funcs.filter (·.secret) |>.map (·.symbol)
  for f in m.funcs do
    if f.secret then
      for b in f.blocks do
        for ins in b.instrs do
          if let .call _ sym _ _ _ := ins then
            if !secretSyms.contains sym && !m.importedSecretCallees.contains sym && !allowedCalls.contains sym then
              errs := errs.push {
                func := f.name
                msg := s!"block {b.id}: call to non-secret/unannotated symbol '{sym}' forbidden in @[secret] function"
              }
  return errs

end LeanSilicon.LowIR
