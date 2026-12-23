/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanSilicon.LowIR.AST

namespace LeanSilicon.RegAlloc

open LeanSilicon.LowIR

/-- Physical location assigned to a virtual register: either a target register index
    (into `0 .. numCallerSaved + numCalleeSaved - 1`) or a spill slot index (`0 .. numSpills - 1`). -/
inductive Loc where
  | reg (idx : Nat)
  | spill (slot : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

structure LiveInterval where
  vreg : VReg
  startPos : Nat
  endPos : Nat
  crossesCall : Bool
  prefReg : Option Nat := none
  deriving Repr, Inhabited, BEq

structure AllocResult where
  /-- Assignment list `(vreg, loc)`. -/
  assign : Array (VReg × Loc)
  /-- Dense O(1) lookup table indexed by `vreg`. -/
  locTable : Array Loc := #[]
  usedCalleeRegs : Array Nat
  numSpills : Nat
  deriving Repr, Inhabited

def AllocResult.locOf (res : AllocResult) (v : VReg) : Loc :=
  if h : v < res.locTable.size then
    res.locTable[v]
  else
    match res.assign.find? (·.1 == v) with
    | some (_, l) => l
    | none => .spill 0

/-- Target register pool descriptor for architecture-independent linear-scan allocation. -/
structure PoolConfig where
  /-- Indices `0 .. numCaller - 1` are caller-saved; `numCaller .. numCaller + numCallee - 1` are callee-saved. -/
  numCaller : Nat
  numCallee : Nat
  /-- Preferred register index for incoming parameter `i`, if it is in the allocatable pool. -/
  paramPref : Nat → Option Nat
  deriving Inhabited

/-! ### Compact 64-bit word bitsets for O(V/64) liveness dataflow -/

private abbrev BitSet := Array UInt64

private def bsEmpty (nWords : Nat) : BitSet :=
  Array.replicate nWords 0

private def bsSet (s : BitSet) (v : Nat) : BitSet :=
  let w := v >>> 6
  if h : w < s.size then
    let mask : UInt64 := 1 <<< UInt64.ofNat (v &&& 63)
    s.set w (s[w] ||| mask)
  else s

private def bsClear (s : BitSet) (v : Nat) : BitSet :=
  let w := v >>> 6
  if h : w < s.size then
    let mask : UInt64 := 1 <<< UInt64.ofNat (v &&& 63)
    s.set w (s[w] &&& (~~~mask))
  else s

private def bsUnion (a b : BitSet) : BitSet := Id.run do
  let n := min a.size b.size
  let mut out := a
  for i in [0 : n] do
    let v := out[i]! ||| b[i]!
    if v != out[i]! then
      out := out.set! i v
  return out

private def bsUnionDiff (dst src minus : BitSet) : BitSet := Id.run do
  let n := min dst.size (min src.size minus.size)
  let mut out := dst
  for i in [0 : n] do
    let v := out[i]! ||| (src[i]! &&& (~~~minus[i]!))
    if v != out[i]! then
      out := out.set! i v
  return out

private def bsEq (a b : BitSet) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0 : a.size] do
    if a[i]! != b[i]! then return false
  return true

private def bsForEach (s : BitSet) (f : σ → Nat → σ) (init : σ) : σ := Id.run do
  let mut acc := init
  for wi in [0 : s.size] do
    let mut word := s[wi]!
    if word != 0 then
      let base := wi <<< 6
      for bit in [0 : 64] do
        if word == 0 then break
        if (word &&& 1) != 0 then
          acc := f acc (base + bit)
        word := word >>> 1
  return acc

private def maxVRegInFunc (fn : Func) : Nat := Id.run do
  let mut m : Nat := 0
  for p in fn.params do m := max m p
  for b in fn.blocks do
    for bp in b.params do m := max m bp
    for ins in b.instrs do
      if let some d := ins.defReg? then m := max m d
      for u in ins.useRegs do m := max m u
    for u in b.term.useRegs do m := max m u
  return m

private def ivLe (a b : Nat × LiveInterval) : Bool :=
  if a.2.startPos != b.2.startPos then a.2.startPos < b.2.startPos
  else if a.2.endPos != b.2.endPos then a.2.endPos < b.2.endPos
  else a.1 ≤ b.1

private def mergeListFuel : Nat → List (Nat × LiveInterval) → List (Nat × LiveInterval) → List (Nat × LiveInterval)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if ivLe x y then x :: mergeListFuel fuel xs (y :: ys)
    else y :: mergeListFuel fuel (x :: xs) ys

private def mergePairs : List (List (Nat × LiveInterval)) → List (List (Nat × LiveInterval))
  | a :: b :: rest => mergeListFuel (a.length + b.length) a b :: mergePairs rest
  | xs => xs

private def mergeRuns : Nat → List (List (Nat × LiveInterval)) → List (Nat × LiveInterval)
  | 0, x :: _ => x
  | 0, [] => []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, runs => mergeRuns fuel (mergePairs runs)

private def sortKeyedIntervals (arr : Array (Nat × LiveInterval)) : Array LiveInterval :=
  if arr.size <= 1 then arr.map (·.2)
  else
    let runs := arr.toList.map fun x => [x]
    -- 24 rounds handles up to 2^24 = 16M intervals in O(N log N) and reduces structurally in the kernel
    (mergeRuns 24 runs).toArray.map (·.2)

/-- Compute sound live intervals for all VRegs in `fn` via exact backward CFG dataflow liveness
    (`liveIn`/`liveOut` fixed point). Uses dense 64-bit word bitsets for O(V/64) per-block
    dataflow and dense arrays for O(1) range updates while preserving exact tie-breaking order. -/
def computeIntervals (cfg : PoolConfig) (fn : Func) : Array LiveInterval := Id.run do
  let nBlocks := fn.blocks.size
  let numVRegs := maxVRegInFunc fn + 1
  let nWords := (numVRegs + 63) / 64

  -- Dense `blockId -> blockIdx` lookup table
  let mut maxBid : Nat := 0
  for b in fn.blocks do maxBid := max maxBid b.id
  let mut bidToIdx : Array (Option Nat) := Array.replicate (maxBid + 1) none
  for bi in [0 : nBlocks] do
    bidToIdx := bidToIdx.set! fn.blocks[bi]!.id (some bi)

  -- Assign linear instruction positions: position 0 is function entry (`fn.params`).
  let mut blockStart : Array Nat := Array.replicate nBlocks 0
  let mut blockEnd : Array Nat := Array.replicate nBlocks 0
  let mut pos : Nat := 1
  for bi in [0 : nBlocks] do
    blockStart := blockStart.set! bi pos
    pos := pos + 1 -- block params live at block entry
    pos := pos + fn.blocks[bi]!.instrs.size
    blockEnd := blockEnd.set! bi pos -- terminator position
    pos := pos + 1

  -- Precompute block param masks and per-block `use`/`def` transfer sets so each dataflow
  -- iteration is O(nBlocks * nWords) instead of walking every instruction repeatedly!
  let mut blockParamMask : Array BitSet := Array.replicate nBlocks (bsEmpty nWords)
  let mut blockGen : Array BitSet := Array.replicate nBlocks (bsEmpty nWords)
  let mut blockKill : Array BitSet := Array.replicate nBlocks (bsEmpty nWords)
  for bi in [0 : nBlocks] do
    let b := fn.blocks[bi]!
    let mut pm := bsEmpty nWords
    for bp in b.params do pm := bsSet pm bp
    blockParamMask := blockParamMask.set! bi pm

    let mut gen := bsEmpty nWords
    let mut kill := bsEmpty nWords
    for u in b.term.useRegs do gen := bsSet gen u
    for revIi in [0 : b.instrs.size] do
      let ins := b.instrs[b.instrs.size - 1 - revIi]!
      if let some d := ins.defReg? then
        gen := bsClear gen d
        kill := bsSet kill d
      for u in ins.useRegs do
        gen := bsSet gen u
    for bp in b.params do
      gen := bsSet gen bp
    blockGen := blockGen.set! bi gen
    blockKill := blockKill.set! bi kill

  -- Backward dataflow liveness fixed point over `fn.blocks` (total bounded loop for kernel reduction;
  -- `nBlocks + 2` guarantees full convergence even on >64-block CFGs while staying tiny on small proofs)
  let mut liveIn : Array BitSet := Array.replicate nBlocks (bsEmpty nWords)
  let mut liveOut : Array BitSet := Array.replicate nBlocks (bsEmpty nWords)
  let mut changed := true
  let maxIters := nBlocks + 2
  for _ in [0 : maxIters] do
    if changed then
      changed := false
      for revBi in [0 : nBlocks] do
        let bi := nBlocks - 1 - revBi
        let b := fn.blocks[bi]!
        let mut outSet := bsEmpty nWords
        for succId in b.term.succs do
          if let some si := bidToIdx.getD succId none then
            outSet := bsUnionDiff outSet liveIn[si]! blockParamMask[si]!
        let inSet := bsUnionDiff blockGen[bi]! outSet blockKill[bi]!
        if !bsEq outSet liveOut[bi]! || !bsEq inSet liveIn[bi]! then
          liveOut := liveOut.set! bi outSet
          liveIn := liveIn.set! bi inSet
          changed := true

  -- Build `[minPos, maxPos]` ranges and exact `crossesCall` set from converged liveness
  let infPos := pos + 1
  let mut minPos : Array Nat := Array.replicate numVRegs infPos
  let mut maxPos : Array Nat := Array.replicate numVRegs 0
  let mut seen : Array Bool := Array.replicate numVRegs false
  let mut seenOrder : Array VReg := #[]
  let mut crossesCall : Array Bool := Array.replicate numVRegs false

  let record (st : Array Nat × Array Nat × Array Bool × Array VReg) (v : VReg) (p : Nat) :
      Array Nat × Array Nat × Array Bool × Array VReg :=
    let (mn, mx, sn, ord) := st
    if v < numVRegs then
      if sn[v]! then
        (mn.set! v (min mn[v]! p), mx.set! v (max mx[v]! p), sn, ord)
      else
        (mn.set! v p, mx.set! v p, sn.set! v true, ord.push v)
    else st

  let mut rng := (minPos, maxPos, seen, seenOrder)
  for p in fn.params do
    rng := record rng p 0

  for bi in [0 : nBlocks] do
    let b := fn.blocks[bi]!
    let bStart := blockStart[bi]!
    let bTermPos := blockEnd[bi]!
    let mut cur := liveOut[bi]!
    for u in b.term.useRegs do cur := bsSet cur u
    rng := bsForEach cur (fun st v => record st v bTermPos) rng
    for revIi in [0 : b.instrs.size] do
      let ii := b.instrs.size - 1 - revIi
      let insPos := bStart + 1 + ii
      let ins := b.instrs[ii]!
      if let some d := ins.defReg? then
        rng := record rng d insPos
        cur := bsClear cur d
      if ins.isCall then
        crossesCall := bsForEach cur (fun cc v => if v < cc.size then cc.set! v true else cc) crossesCall
      for u in ins.useRegs do
        cur := bsSet cur u
      rng := bsForEach cur (fun st v => record st v insPos) rng
    for bp in b.params do
      rng := record rng bp bStart
    rng := bsForEach liveIn[bi]! (fun st v => record st v bStart) rng

  let (minPos', maxPos', _, seenOrder') := rng

  -- Precompute parameter index lookup for `prefReg`, plus call-arg & return hints for non-secret funcs
  let mut paramIdxOf : Array (Option Nat) := Array.replicate numVRegs none
  for pi in [0 : fn.params.size] do
    let pv := fn.params[pi]!
    if pv < numVRegs && paramIdxOf[pv]!.isNone then
      paramIdxOf := paramIdxOf.set! pv (some pi)
  let mut extraHint : Array (Option Nat) := Array.replicate numVRegs none
  if !fn.secret then
    for b in fn.blocks do
      for ins in b.instrs do
        match ins with
        | .call _ _ args _ _ =>
          for ai in [0 : args.size] do
            let av := args[ai]!
            if av < numVRegs && extraHint[av]!.isNone then
              extraHint := extraHint.set! av (cfg.paramPref ai)
        | _ => pure ()
      if let .ret (some rv) := b.term then
        if rv < numVRegs && extraHint[rv]!.isNone then
          extraHint := extraHint.set! rv (cfg.paramPref 0)

  -- Build `(orderIdx, LiveInterval)` array and sort stably by `(startPos, endPos, orderIdx)`
  let mut keyed : Array (Nat × LiveInterval) := #[]
  for oi in [0 : seenOrder'.size] do
    let v := seenOrder'[oi]!
    let s := minPos'[v]!
    let e := maxPos'[v]!
    let crosses := crossesCall[v]!
    let pref :=
      if crosses then none
      else
        match paramIdxOf[v]! with
        | some idx => cfg.paramPref idx
        | none => extraHint[v]!
    keyed := keyed.push (oi, { vreg := v, startPos := s, endPos := e, crossesCall := crosses, prefReg := pref })

  return sortKeyedIntervals keyed

/-- Allocate a pre-sorted list of `LiveInterval`s onto the register pool `cfg`. -/
def allocateIntervals (cfg : PoolConfig) (numVRegs : Nat) (intervals : Array LiveInterval) : AllocResult := Id.run do
  let totalRegs := cfg.numCaller + cfg.numCallee
  -- Active intervals currently holding physical registers: (endPos, vreg, regIdx)
  let mut active : Array (Nat × VReg × Nat) := #[]
  -- Active spill slots: (endPos, slotIdx) + pool of expired spill slots ready for reuse
  let mut activeSpills : Array (Nat × Nat) := #[]
  let mut freeSpills : Array Nat := #[]
  let mut assign : Array (VReg × Loc) := #[]
  let mut locTable : Array Loc := Array.replicate numVRegs (.spill 0)
  let mut usedCallee : Array Nat := #[]
  let mut nextSpill : Nat := 0

  let callers := Array.range cfg.numCaller
  let callees := (Array.range cfg.numCallee).map (· + cfg.numCaller)
  let allRegs := callers ++ callees

  for iv in intervals do
    -- Expire intervals whose endPos < iv.startPos (both registers and spill slots)
    active := active.filter fun (endP, _, _) => endP >= iv.startPos
    let mut keptSpills : Array (Nat × Nat) := #[]
    for (endP, sl) in activeSpills do
      if endP >= iv.startPos then
        keptSpills := keptSpills.push (endP, sl)
      else
        freeSpills := freeSpills.push sl
    activeSpills := keptSpills
    let busy (r : Nat) : Bool := active.any fun (_, _, ar) => ar == r

    -- Candidate registers: call-crossing intervals may ONLY use callee-saved regs;
    -- non-crossing intervals prefer caller-saved first, then callee-saved.
    let chosen? : Option Nat :=
      if iv.crossesCall then
        callees.find? (!busy ·)
      else
        match iv.prefReg with
        | some pr =>
          if pr < totalRegs && !busy pr then some pr
          else allRegs.find? (!busy ·)
        | none => allRegs.find? (!busy ·)

    match chosen? with
    | some r =>
      let loc := Loc.reg r
      assign := assign.push (iv.vreg, loc)
      if iv.vreg < locTable.size then locTable := locTable.set! iv.vreg loc
      active := active.push (iv.endPos, iv.vreg, r)
      if r >= cfg.numCaller && !usedCallee.contains r then
        usedCallee := usedCallee.push r
    | none =>
      let sl ←
        if h : freeSpills.size > 0 then
          let recycled := freeSpills[freeSpills.size - 1]
          freeSpills := freeSpills.pop
          pure recycled
        else
          let fresh := nextSpill
          nextSpill := nextSpill + 1
          pure fresh
      activeSpills := activeSpills.push (iv.endPos, sl)
      let loc := Loc.spill sl
      assign := assign.push (iv.vreg, loc)
      if iv.vreg < locTable.size then locTable := locTable.set! iv.vreg loc

  return { assign, locTable, usedCalleeRegs := usedCallee, numSpills := nextSpill }

/-- Run linear-scan register allocation on `fn` with target pool `cfg`. -/
def linearScan (cfg : PoolConfig) (fn : Func) : AllocResult :=
  allocateIntervals cfg (maxVRegInFunc fn + 1) (computeIntervals cfg fn)

/-- Run split GPR + FP linear-scan allocation in one liveness pass. When `fpVRegs` has no
    `true` entries, returns `(linearScan gprCfg fn, emptyAlloc)` bit-identically. -/
def linearScanSplit (gprCfg fpCfg : PoolConfig) (fn : Func) (fpVRegs : Array Bool) :
    AllocResult × AllocResult := Id.run do
  if !fpVRegs.any id then
    return (linearScan gprCfg fn, { assign := #[], locTable := #[], usedCalleeRegs := #[], numSpills := 0 })
  let numVRegs := maxVRegInFunc fn + 1
  -- Map each parameter vreg to its per-class ABI argument ordinal (int args & FP args count separately)
  let mut gprOrd : Array (Option Nat) := Array.replicate numVRegs none
  let mut fpOrd : Array (Option Nat) := Array.replicate numVRegs none
  let mut nextInt : Nat := 0
  let mut nextFp : Nat := 0
  for pi in [0 : fn.params.size] do
    let pv := fn.params[pi]!
    if (fn.paramTy pi).isFloat then
      if pv < numVRegs && fpOrd[pv]!.isNone then
        fpOrd := fpOrd.set! pv (some nextFp)
      nextFp := nextFp + 1
    else
      if pv < numVRegs && gprOrd[pv]!.isNone then
        gprOrd := gprOrd.set! pv (some nextInt)
      nextInt := nextInt + 1
  let allIvs := computeIntervals gprCfg fn
  let mut gprIvs : Array LiveInterval := #[]
  let mut fpIvs : Array LiveInterval := #[]
  for iv in allIvs do
    if fpVRegs.getD iv.vreg false then
      let pref :=
        match fpOrd.getD iv.vreg none with
        | some idx => if iv.crossesCall then none else fpCfg.paramPref idx
        | none => none
      fpIvs := fpIvs.push { iv with prefReg := pref }
    else
      let pref :=
        match gprOrd.getD iv.vreg none with
        | some idx => if iv.crossesCall then none else gprCfg.paramPref idx
        | none => none
      gprIvs := gprIvs.push { iv with prefReg := pref }
  return (allocateIntervals gprCfg numVRegs gprIvs, allocateIntervals fpCfg numVRegs fpIvs)

end LeanSilicon.RegAlloc
