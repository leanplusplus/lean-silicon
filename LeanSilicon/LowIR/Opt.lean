/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import LeanSilicon.LowIR.AST

/-!
  Target-independent O1–O2 optimization pipeline on `LowIR.Func`:
  1. Constant folding & algebraic identities (`+0`, `*1`, `*2^k -> shl`, `xor x x -> 0`, constant `br -> jmp`)
  2. Copy propagation (never propagates through `ctBarrier`)
  3. Local per-block CSE / value numbering for pure instructions (never crosses stores/calls for loads)
  4. Dead pure-instruction elimination (never deletes `call`, `store`, `memZero`, `atomicSub32`, `trap`, `ctBarrier`)
  5. Unreachable block pruning & trivial empty-jump block threading

  Strictly skips `fn.secret = true` functions to preserve canonical DOIT lowering and mechanized
  instruction-level proofs (`CtEq4Proof`, `Arm64CtEq4Proof`) and `lean-bincheck --strict` invariants.
-/

namespace LeanSilicon.LowIR.Opt

open LeanSilicon.LowIR

private def isPowerOfTwoU64 (v : UInt64) : Option UInt64 :=
  if v != 0 && (v &&& (v - 1)) == 0 then
    Id.run do
      let mut x := v
      let mut s : UInt64 := 0
      while x > 1 do
        x := x >>> 1
        s := s + 1
      return some s
  else none

private def evalConstBin? (op : BinOp) (l r : UInt64) : Option UInt64 :=
  match op with
  | .add  => some (l + r)
  | .sub  => some (l - r)
  | .mul  => some (l * r)
  | .udiv => if r == 0 then none else some (l / r)
  | .urem => if r == 0 then none else some (l % r)
  | .shl  => some (l <<< (r &&& 63))
  | .lshr => some (l >>> (r &&& 63))
  | .and  => some (l &&& r)
  | .or   => some (l ||| r)
  | .xor  => some (l ^^^ r)
  | .eq   => some (if l == r then 1 else 0)
  | .ne   => some (if l != r then 1 else 0)
  | .ult  => some (if l < r then 1 else 0)
  | .ule  => some (if l <= r then 1 else 0)
  | .ugt  => some (if l > r then 1 else 0)
  | .uge  => some (if l >= r then 1 else 0)
  | .slt  => some (if l.toInt64 < r.toInt64 then 1 else 0)
  | .sle  => some (if l.toInt64 <= r.toInt64 then 1 else 0)
  | .sgt  => some (if l.toInt64 > r.toInt64 then 1 else 0)
  | .sge  => some (if l.toInt64 >= r.toInt64 then 1 else 0)
  | _     => none

private def evalConstUn? (op : UnOp) (v : UInt64) : Option UInt64 :=
  match op with
  | .not       => some (~~~v)
  | .neg       => some (0 - v)
  | .zext .w8  | .trunc .w8  => some (v &&& 0xFF)
  | .zext .w16 | .trunc .w16 => some (v &&& 0xFFFF)
  | .zext .w32 | .trunc .w32 => some (v &&& 0xFFFFFFFF)
  | .zext .w64 | .trunc .w64 => some v
  | .sext .w8  => some (let b := v &&& 0xFF; if (b &&& 0x80) != 0 then b ||| 0xFFFFFFFFFFFFFF00 else b)
  | .sext .w16 => some (let b := v &&& 0xFFFF; if (b &&& 0x8000) != 0 then b ||| 0xFFFFFFFFFFFF0000 else b)
  | .sext .w32 => some (let b := v &&& 0xFFFFFFFF; if (b &&& 0x80000000) != 0 then b ||| 0xFFFFFFFF00000000 else b)
  | .sext .w64 => some v
  | .bswap16   =>
    let b0 := (v &&& 0xFF) <<< 8
    let b1 := (v >>> 8) &&& 0xFF
    some (b0 ||| b1)
  | .bswap32   =>
    let b0 := (v &&& 0xFF) <<< 24
    let b1 := ((v >>> 8) &&& 0xFF) <<< 16
    let b2 := ((v >>> 16) &&& 0xFF) <<< 8
    let b3 := (v >>> 24) &&& 0xFF
    some (b0 ||| b1 ||| b2 ||| b3)
  | .bswap64   =>
    Id.run do
      let mut r : UInt64 := 0
      for i in [0 : 8] do
        let b := (v >>> UInt64.ofNat (i * 8)) &&& 0xFF
        r := r ||| (b <<< UInt64.ofNat ((7 - i) * 8))
      return some r
  | _          => none

private def isPureRemovable : Instr → Bool
  | .const .. | .fconst .. | .copy .. | .bin .. | .un .. | .select ..
  | .stackAddr .. | .globalAddr .. | .strAddr .. => true
  | _ => false

/-- Check whether `fn` is strictly SSA (each VReg defined at most once across params, block params,
    and instructions). Copy-prop and constant-prop are unconditionally sound under SSA. -/
private def isSSA (fn : Func) : Bool := Id.run do
  let mut maxV : Nat := 0
  for p in fn.params do maxV := max maxV p
  for b in fn.blocks do
    for bp in b.params do maxV := max maxV bp
    for ins in b.instrs do
      if let some d := ins.defReg? then maxV := max maxV d
  let mut seen : Array Bool := Array.replicate (maxV + 1) false
  for p in fn.params do
    if seen[p]! then return false
    seen := seen.set! p true
  for b in fn.blocks do
    for bp in b.params do
      if seen[bp]! then return false
      seen := seen.set! bp true
    for ins in b.instrs do
      if let some d := ins.defReg? then
        if seen[d]! then return false
        seen := seen.set! d true
  return true

/-- Rewrite operand VRegs in an instruction using `subst`. -/
private def substInstrUses (subst : VReg → VReg) (ins : Instr) : Instr :=
  match ins with
  | .const .. | .fconst .. | .stackAddr .. | .globalAddr .. | .strAddr ..
  | .memBarrier .. | .hwPause | .hwWfi | .hwWfe | .hwSev | .hwTimer .. | .armSysRegRead .. | .x86HasRdrand .. | .trap .. => ins
  | .armSysRegWrite sr s => .armSysRegWrite sr (subst s)
  | .x86RdrandTry d a => .x86RdrandTry d (subst a)
  | .copy d s => .copy d (subst s)
  | .bin d op l r => .bin d op (subst l) (subst r)
  | .un d op s => .un d op (subst s)
  | .select d c t f => .select d (subst c) (subst t) (subst f)
  | .load d w a off => .load d w (subst a) off
  | .store w a off v => .store w (subst a) off (subst v)
  | .volatileLoad d w a off => .volatileLoad d w (subst a) off
  | .volatileStore w a off v => .volatileStore w (subst a) off (subst v)
  | .call d sym args argTys retTy => .call d sym (args.map subst) argTys retTy
  | .callIndirect d fp args argTys retTy => .callIndirect d (subst fp) (args.map subst) argTys retTy
  | .ctBarrier d s => .ctBarrier d (subst s)
  | .memZero a n off => .memZero (subst a) n off
  | .atomicSub32 a v => .atomicSub32 (subst a) (subst v)
  | .atomicFetchAdd32 d a v => .atomicFetchAdd32 d (subst a) (subst v)
  | .atomicXchg32 d a v => .atomicXchg32 d (subst a) (subst v)

private def substTermUses (subst : VReg → VReg) (t : Term) : Term :=
  match t with
  | .ret none => .ret none
  | .ret (some v) => .ret (some (subst v))
  | .jmp tgt args => .jmp tgt (args.map subst)
  | .br c tb ta fb fa pub => .br (subst c) tb (ta.map subst) fb (fa.map subst) pub

/-- Pass 1: Global SSA copy propagation + constant folding + algebraic identities + local CSE. -/
private def simplifyAndCSE (fn : Func) : Func := Id.run do
  -- Collect global SSA copy aliases and integer constants
  let mut aliasMap : Std.HashMap VReg VReg := {}
  let mut constMap : Std.HashMap VReg UInt64 := {}
  for b in fn.blocks do
    for ins in b.instrs do
      match ins with
      | .copy d s => aliasMap := aliasMap.insert d s
      | .const d v => constMap := constMap.insert d v
      | _ => pure ()

  let resolve (v : VReg) : VReg := Id.run do
    let mut cur := v
    for _ in [0 : 16] do
      match aliasMap[cur]? with
      | some nxt =>
        if nxt == cur then break
        cur := nxt
      | none => break
    return cur

  let constOf (v : VReg) : Option UInt64 :=
    constMap[resolve v]?

  -- Local per-block CSE key (for pure instructions only)
  let cseKeyOf (ins : Instr) : Option String :=
    match ins with
    | .const _ v => some s!"C:{v}"
    | .fconst _ bits isF32 => some s!"F:{isF32}:{bits}"
    | .bin _ op l r =>
      -- Canonicalize commutative ops for higher hit rate
      let comm := match op with | .add | .mul | .and | .or | .xor | .eq | .ne => true | _ => false
      let (a, b) := if comm && l > r then (r, l) else (l, r)
      some s!"B:{reprStr op}:{a}:{b}"
    | .un _ op s => some s!"U:{reprStr op}:{s}"
    | .stackAddr _ slot => some s!"S:{slot}"
    | .globalAddr _ sym => some s!"G:{sym}"
    | .strAddr _ txt => some s!"T:{txt}"
    | _ => none

  let mut newBlocks : Array Block := Array.mkEmpty fn.blocks.size
  for b in fn.blocks do
    let mut localCse : Std.HashMap String VReg := {}
    let mut localAlias : Std.HashMap VReg VReg := {}
    let mut localConst : Std.HashMap VReg UInt64 := {}
    let resV (v : VReg) : VReg := Id.run do
      let mut cur := resolve v
      for _ in [0 : 8] do
        match localAlias[cur]? with
        | some nxt =>
          if nxt == cur then break
          cur := nxt
        | none => break
      return cur
    let getC (v : VReg) : Option UInt64 :=
      let r := resV v
      localConst[r]? <|> constOf r

    let mut outIns : Array Instr := Array.mkEmpty b.instrs.size
    for ins0 in b.instrs do
      let ins1 := substInstrUses resV ins0
      -- Algebraic simplification & constant folding
      let ins2 : Instr :=
        match ins1 with
        | .bin d op l r =>
          match getC l, getC r with
          | some cl, some cr =>
            match evalConstBin? op cl cr with
            | some cv => .const d cv
            | none => ins1
          | none, some cr =>
            match op with
            | .add | .sub | .or | .xor | .shl | .lshr | .ashr =>
              if cr == 0 then .copy d l else ins1
            | .mul =>
              if cr == 0 then .const d 0
              else if cr == 1 then .copy d l
              else ins1
            | .and =>
              if cr == 0 then .const d 0
              else if cr == 0xFFFFFFFFFFFFFFFF then .copy d l
              else ins1
            | _ => ins1
          | some cl, none =>
            match op with
            | .add | .or | .xor =>
              if cl == 0 then .copy d r else ins1
            | .mul =>
              if cl == 0 then .const d 0
              else if cl == 1 then .copy d r
              else ins1
            | .and =>
              if cl == 0 then .const d 0
              else if cl == 0xFFFFFFFFFFFFFFFF then .copy d r
              else ins1
            | _ => ins1
          | none, none =>
            if l == r then
              match op with
              | .xor | .sub => .const d 0
              | .and | .or => .copy d l
              | .eq | .ule | .uge | .sle | .sge => .const d 1
              | .ne | .ult | .ugt | .slt | .sgt => .const d 0
              | _ => ins1
            else ins1
        | .un d op s =>
          match getC s with
          | some cv =>
            match evalConstUn? op cv with
            | some rv => .const d rv
            | none => ins1
          | none => ins1
        | .select d c t f =>
          match getC c with
          | some cv => .copy d (if cv != 0 then t else f)
          | none => if t == f then .copy d t else ins1
        | _ => ins1

      -- Note: keep `.copy` results recorded in localAlias for immediate propagation inside block
      match ins2 with
      | .copy d s =>
        if d != s then
          localAlias := localAlias.insert d s
          outIns := outIns.push ins2
      | .const d v =>
        localConst := localConst.insert d v
        if let some key := cseKeyOf ins2 then
          match localCse[key]? with
          | some prev =>
            localAlias := localAlias.insert d prev
            outIns := outIns.push (.copy d prev)
          | none =>
            localCse := localCse.insert key d
            outIns := outIns.push ins2
        else
          outIns := outIns.push ins2
      | _ =>
        match ins2.defReg?, cseKeyOf ins2 with
        | some d, some key =>
          match localCse[key]? with
          | some prev =>
            localAlias := localAlias.insert d prev
            outIns := outIns.push (.copy d prev)
          | none =>
            localCse := localCse.insert key d
            outIns := outIns.push ins2
        | _, _ =>
          outIns := outIns.push ins2

    let term1 := substTermUses resV b.term
    let term2 : Term :=
      match term1 with
      | .br c tb ta fb fa _ =>
        match getC c with
        | some cv => if cv != 0 then .jmp tb ta else .jmp fb fa
        | none =>
          if tb == fb && ta == fa then .jmp tb ta else term1
      | _ => term1
    newBlocks := newBlocks.push { b with instrs := outIns, term := term2 }
  return { fn with blocks := newBlocks }

/-- Pass 2: Prune blocks unreachable from entry block `0`. -/
private def pruneUnreachable (fn : Func) : Func := Id.run do
  if fn.blocks.size <= 1 then return fn
  let mut maxBid : Nat := 0
  for b in fn.blocks do maxBid := max maxBid b.id
  let mut bidToIdx : Array (Option Nat) := Array.replicate (maxBid + 1) none
  for i in [0 : fn.blocks.size] do
    bidToIdx := bidToIdx.set! fn.blocks[i]!.id (some i)
  let mut visited : Array Bool := Array.replicate fn.blocks.size false
  let mut work : Array Nat := #[0]
  visited := visited.set! 0 true
  while !work.isEmpty do
    let bi := work.back!
    work := work.pop
    for sid in fn.blocks[bi]!.term.succs do
      if let some si := bidToIdx.getD sid none then
        if !visited[si]! then
          visited := visited.set! si true
          work := work.push si
  let mut kept : Array Block := #[]
  for i in [0 : fn.blocks.size] do
    if visited[i]! then kept := kept.push fn.blocks[i]!
  return { fn with blocks := kept }

/-- Pass 3: Dead pure-instruction elimination (iterated until fixed point, bounded). -/
private def eliminateDeadInstrs (fn : Func) : Func := Id.run do
  let mut cur := fn
  for _ in [0 : 8] do
    let mut maxV : Nat := 0
    for p in cur.params do maxV := max maxV p
    for b in cur.blocks do
      for bp in b.params do maxV := max maxV bp
      for ins in b.instrs do
        if let some d := ins.defReg? then maxV := max maxV d
        for u in ins.useRegs do maxV := max maxV u
      for u in b.term.useRegs do maxV := max maxV u
    let mut used : Array Bool := Array.replicate (maxV + 1) false
    for b in cur.blocks do
      for u in b.term.useRegs do
        if u < used.size then used := used.set! u true
      for ins in b.instrs do
        for u in ins.useRegs do
          if u < used.size then used := used.set! u true
    let mut removed := false
    let mut newBlocks : Array Block := Array.mkEmpty cur.blocks.size
    for b in cur.blocks do
      let mut kept : Array Instr := Array.mkEmpty b.instrs.size
      for ins in b.instrs do
        if isPureRemovable ins then
          match ins.defReg? with
          | some d =>
            if used.getD d false then kept := kept.push ins
            else removed := true
          | none => kept := kept.push ins
        else
          kept := kept.push ins
      newBlocks := newBlocks.push { b with instrs := kept }
    cur := { cur with blocks := newBlocks }
    if !removed then break
  return cur

/-- Pass 4: Thread trivial empty jump blocks (`B: () -> jmp T args` where `B != 0` and `B != T`). -/
private def threadTrivialJumps (fn : Func) : Func := Id.run do
  if fn.blocks.size <= 2 then return fn
  let mut redir : Std.HashMap BlockId (BlockId × Array VReg) := {}
  for b in fn.blocks do
    if b.id != 0 && b.params.isEmpty && b.instrs.isEmpty then
      if let .jmp tgt args := b.term then
        if tgt != b.id then
          redir := redir.insert b.id (tgt, args)
  if redir.isEmpty then return fn
  let resolveTarget (bid : BlockId) (args : Array VReg) : BlockId × Array VReg := Id.run do
    if !args.isEmpty then return (bid, args)
    let mut curBid := bid
    let mut curArgs := args
    for _ in [0 : 8] do
      if !curArgs.isEmpty then break
      match redir[curBid]? with
      | some (nb, na) => curBid := nb; curArgs := na
      | none => break
    return (curBid, curArgs)
  let newBlocks := fn.blocks.map fun b =>
    let newTerm :=
      match b.term with
      | .ret v => .ret v
      | .jmp tgt args =>
        let (t', a') := resolveTarget tgt args
        .jmp t' a'
      | .br c tb ta fb fa pub =>
        let (tb', ta') := resolveTarget tb ta
        let (fb', fa') := resolveTarget fb fa
        .br c tb' ta' fb' fa' pub
    { b with term := newTerm }
  return { fn with blocks := newBlocks }

/-- Pass 5: Strength-reduce constant power-of-two multiplies `x * (2^k)` into `x << k`
    (only after copy-prop/const-fold so constants are visible). -/
private def strengthReducePow2Mul (fn : Func) : Func := Id.run do
  let mut maxV : Nat := 0
  for p in fn.params do maxV := max maxV p
  for b in fn.blocks do
    for bp in b.params do maxV := max maxV bp
    for ins in b.instrs do
      if let some d := ins.defReg? then maxV := max maxV d
      for u in ins.useRegs do maxV := max maxV u
  let mut nextV := maxV + 1
  let mut constMap : Std.HashMap VReg UInt64 := {}
  for b in fn.blocks do
    for ins in b.instrs do
      if let .const d v := ins then constMap := constMap.insert d v
  let mut newBlocks : Array Block := Array.mkEmpty fn.blocks.size
  for b in fn.blocks do
    let mut outIns : Array Instr := Array.mkEmpty b.instrs.size
    for ins in b.instrs do
      match ins with
      | .bin d .mul l r =>
        match constMap[r]? >>= isPowerOfTwoU64 with
        | some sh =>
          if sh > 0 then
            let shV := nextV; nextV := nextV + 1
            outIns := outIns.push (.const shV sh)
            outIns := outIns.push (.bin d .shl l shV)
          else
            outIns := outIns.push (.copy d l)
        | none =>
          match constMap[l]? >>= isPowerOfTwoU64 with
          | some sh =>
            if sh > 0 then
              let shV := nextV; nextV := nextV + 1
              outIns := outIns.push (.const shV sh)
              outIns := outIns.push (.bin d .shl r shV)
            else
              outIns := outIns.push (.copy d r)
          | none => outIns := outIns.push ins
      | _ => outIns := outIns.push ins
    newBlocks := newBlocks.push { b with instrs := outIns }
  return { fn with blocks := newBlocks }

/-- Run the O1–O2 `LowIR` optimization pipeline on `fn`.
    No-op on `fn.secret = true` functions (preserves canonical DOIT lowering & proof locks)
    and safely skips SSA-dependent passes if a hand-written IR violates SSA. -/
def optFunc (fn : Func) : Func :=
  if fn.secret then fn
  else if !isSSA fn then fn
  else
    let f1 := simplifyAndCSE fn
    let f2 := pruneUnreachable (threadTrivialJumps f1)
    let f3 := strengthReducePow2Mul f2
    let f4 := simplifyAndCSE f3
    let f5 := pruneUnreachable (threadTrivialJumps f4)
    eliminateDeadInstrs f5

def optModule (m : Module) : Module :=
  { m with funcs := m.funcs.map optFunc }

end LeanSilicon.LowIR.Opt
