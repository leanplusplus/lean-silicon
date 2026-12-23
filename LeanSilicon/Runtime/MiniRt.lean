/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanSilicon.LowIR.AST

/-!
  Target-independent native `LowIR.Module` Lean runtime core (`apply` + `object`):
  - Closure application (`lean_apply_n`, `lean_apply_m`, `lean_apply_1`..`lean_apply_16`,
    16-way `callIndirect` + arbitrary arity `>16` array-call support)
  - Core Lean object primitives (`lean_mark_persistent`, all 8 `lean_*_once_cold` variants
    including FP `float`/`float32`, `lean_st_mk_ref`, `lean_float{32,}_of_bits`,
    `lean_thunk_get_core`, `lean_name_eq`, `lean_inc_ref_huge_n`, `lean_alloc_small_object_core`,
    `lean_alloc_object`, `lean_free_object`, `mi_free`, `lean_scrub_stack`, and Lean 4.38+
    string/bytearray comparisons)

  100% target-independent `LowIR` emitting cleanly on BOTH x86-64 ELF64 and ARM64 ELF64 / Mach-O64.
-/

namespace LeanSilicon.Runtime.MiniRt

set_option linter.constructorNameAsVariable false

open LeanSilicon.LowIR

/-! ## Compact SSA Builder -/

private structure BuildState where
  nextReg : VReg := 0
  nextBid : BlockId := 0
  curBid : BlockId := 0
  curParams : Array VReg := #[]
  curInstrs : Array Instr := #[]
  blocks : Array Block := #[]
  stackSlots : Array StackSlot := #[]
  terminated : Bool := false

private abbrev BuildM := StateM BuildState

private def freshReg : BuildM VReg := do
  let s ← get; set { s with nextReg := s.nextReg + 1 }; return s.nextReg

private def freshBid : BuildM BlockId := do
  let s ← get; set { s with nextBid := s.nextBid + 1 }; return s.nextBid

private def allocSlot (sizeBytes : Nat) (align : Nat := 8) (secret : Bool := false) : BuildM Nat := do
  let s ← get
  let id := s.stackSlots.size
  set { s with stackSlots := s.stackSlots.push { id, sizeBytes, align, secret } }
  return id

private def push (ins : Instr) : BuildM Unit := do
  let s ← get
  if !s.terminated then set { s with curInstrs := s.curInstrs.push ins }

private def term (t : Term) : BuildM Unit := do
  let s ← get
  if !s.terminated then
    let blk : Block := { id := s.curBid, params := s.curParams, instrs := s.curInstrs, term := t }
    set { s with blocks := s.blocks.push blk, curInstrs := #[], curParams := #[], terminated := true }

private def startBlock (bid : BlockId) (params : Array VReg := #[]) : BuildM Unit := do
  let s ← get
  set { s with curBid := bid, curParams := params, curInstrs := #[], terminated := false }

private def k (v : UInt64) : BuildM VReg := do
  let r ← freshReg; push (.const r v); return r

private def bin (op : BinOp) (l r : VReg) : BuildM VReg := do
  let d ← freshReg; push (.bin d op l r); return d

private def un (op : UnOp) (x : VReg) : BuildM VReg := do
  let d ← freshReg; push (.un d op x); return d

private def sel (c t f : VReg) : BuildM VReg := do
  let d ← freshReg; push (.select d c t f); return d

private def ld (w : Width) (addr : VReg) (off : Int32 := 0) : BuildM VReg := do
  let d ← freshReg; push (.load d w addr off); return d

private def st (w : Width) (addr : VReg) (off : Int32) (val : VReg) : BuildM Unit :=
  push (.store w addr off val)

private def vst (w : Width) (addr : VReg) (off : Int32) (val : VReg) : BuildM Unit :=
  push (.volatileStore w addr off val)

private def slotAddr (slot : Nat) : BuildM VReg := do
  let d ← freshReg; push (.stackAddr d slot); return d

private def symAddr (sym : String) : BuildM VReg := do
  let d ← freshReg; push (.globalAddr d sym); return d

private def cstr (text : String) : BuildM VReg := do
  let d ← freshReg; push (.strAddr d text); return d

private def callR (sym : String) (args : Array VReg) : BuildM VReg := do
  let d ← freshReg; push (.call (some d) sym args); return d

private def callV (sym : String) (args : Array VReg) : BuildM Unit :=
  push (.call none sym args)

private def callIndR (fnPtr : VReg) (args : Array VReg) (retTy : ValTy := .int) : BuildM VReg := do
  let d ← freshReg; push (.callIndirect (some d) fnPtr args #[] retTy); return d

private def retV (v : VReg) : BuildM Unit := term (.ret (some v))
private def retNone : BuildM Unit := term (.ret none)

private def mkFunc (name : String) (nParams : Nat) (exported : Bool := true)
    (body : Array VReg → BuildM Unit) : Func :=
  let initSt : BuildState := { nextReg := nParams, nextBid := 1, curBid := 0 }
  let params := Array.range nParams
  let (_, st) := (body params).run initSt
  { name, symbol := name, exported, params, stackSlots := st.stackSlots, blocks := st.blocks }

private def mkFuncTyped (name : String) (paramTys : Array ValTy) (retTy : ValTy)
    (exported : Bool := true) (body : Array VReg → BuildM Unit) : Func :=
  let nParams := paramTys.size
  let initSt : BuildState := { nextReg := nParams, nextBid := 1, curBid := 0 }
  let params := Array.range nParams
  let (_, st) := (body params).run initSt
  { name, symbol := name, exported, params, paramTys, retTy, stackSlots := st.stackSlots, blocks := st.blocks }

private def ifDo (cond : VReg) (thenBody : BuildM Unit) : BuildM Unit := do
  let bThen ← freshBid; let bDone ← freshBid
  term (.br cond bThen #[] bDone #[] true)
  startBlock bThen
  thenBody
  if !(← get).terminated then term (.jmp bDone #[])
  startBlock bDone

private def ifElse (cond : VReg) (thenBody : BuildM VReg) (elseBody : BuildM VReg) : BuildM VReg := do
  let bThen ← freshBid; let bElse ← freshBid; let bDone ← freshBid
  let res ← freshReg
  term (.br cond bThen #[] bElse #[] true)
  startBlock bThen
  let tv ← thenBody
  if !(← get).terminated then term (.jmp bDone #[tv])
  startBlock bElse
  let ev ← elseBody
  if !(← get).terminated then term (.jmp bDone #[ev])
  startBlock bDone #[res]
  return res

private def ifElseVoid (cond : VReg) (thenBody : BuildM Unit) (elseBody : BuildM Unit) : BuildM Unit := do
  let bThen ← freshBid; let bElse ← freshBid; let bDone ← freshBid
  term (.br cond bThen #[] bElse #[] true)
  startBlock bThen
  thenBody
  if !(← get).terminated then term (.jmp bDone #[])
  startBlock bElse
  elseBody
  if !(← get).terminated then term (.jmp bDone #[])
  startBlock bDone

private def loop1 (initVal : VReg) (condFn : VReg → BuildM VReg) (stepFn : VReg → BuildM VReg) : BuildM VReg := do
  let bHead ← freshBid; let bBody ← freshBid; let bDone ← freshBid
  let cur ← freshReg
  term (.jmp bHead #[initVal])
  startBlock bHead #[cur]
  let c ← condFn cur
  term (.br c bBody #[] bDone #[] true)
  startBlock bBody
  let nxt ← stepFn cur
  if !(← get).terminated then term (.jmp bHead #[nxt])
  startBlock bDone
  return cur

private def loop2 (i0 i1 : VReg) (condFn : VReg → VReg → BuildM VReg)
    (stepFn : VReg → VReg → BuildM (VReg × VReg)) : BuildM (VReg × VReg) := do
  let bHead ← freshBid; let bBody ← freshBid; let bDone ← freshBid
  let c0 ← freshReg; let c1 ← freshReg
  term (.jmp bHead #[i0, i1])
  startBlock bHead #[c0, c1]
  let c ← condFn c0 c1
  term (.br c bBody #[] bDone #[] true)
  startBlock bBody
  let (n0, n1) ← stepFn c0 c1
  if !(← get).terminated then term (.jmp bHead #[n0, n1])
  startBlock bDone
  return (c0, c1)

private def loop3 (i0 i1 i2 : VReg) (condFn : VReg → VReg → VReg → BuildM VReg)
    (stepFn : VReg → VReg → VReg → BuildM (VReg × VReg × VReg)) : BuildM (VReg × VReg × VReg) := do
  let bHead ← freshBid; let bBody ← freshBid; let bDone ← freshBid
  let c0 ← freshReg; let c1 ← freshReg; let c2 ← freshReg
  term (.jmp bHead #[i0, i1, i2])
  startBlock bHead #[c0, c1, c2]
  let c ← condFn c0 c1 c2
  term (.br c bBody #[] bDone #[] true)
  startBlock bBody
  let (n0, n1, n2) ← stepFn c0 c1 c2
  if !(← get).terminated then term (.jmp bHead #[n0, n1, n2])
  startBlock bDone
  return (c0, c1, c2)

/-! ## Shared Runtime Object Primitives -/

private def emitIsPtr (o : VReg) : BuildM VReg := do
  let bit ← bin .and o (← k 1)
  bin .eq bit (← k 0)

private def emitBox (n : VReg) : BuildM VReg := do
  let one ← k 1
  bin .or (← bin .shl n one) one

private def emitUnbox (o : VReg) : BuildM VReg := do
  bin .lshr o (← k 1)

private def mkBigNatBinFn (name : String) (op : BinOp) : Func :=
  mkFunc name 2 true fun p => do
    let x ← emitUnbox p[0]!
    let y ← emitUnbox p[1]!
    retV (← emitBox (← bin op x y))

private def mkBigNatCmpFn (name : String) (op : BinOp) : Func :=
  mkFunc name 2 true fun p => do
    let x ← emitUnbox p[0]!
    let y ← emitUnbox p[1]!
    retV (← bin op x y)

private def emitIsExclusive (o : VReg) : BuildM VReg := do
  let rc ← ld .w32 o 0
  bin .eq rc (← k 1)

private def emitInc (o : VReg) : BuildM Unit := do
  let isPtr ← emitIsPtr o
  ifDo isPtr do
    let rcRaw ← ld .w32 o 0
    let rc ← un (.sext .w32) rcRaw
    let isSt ← bin .sgt rc (← k 0)
    ifElseVoid isSt
      (do
        let rc1 ← bin .add rcRaw (← k 1)
        st .w32 o 0 rc1)
      (do
        let isMt ← bin .ugt rcRaw (← k 0x90000000) -- LEAN_RC_STICKY
        ifDo isMt do push (.atomicSub32 o (← k 1)))

private def emitDecRef (o : VReg) (checkScalar : Bool := true) : BuildM Unit := do
  let body : BuildM Unit := do
    let rcRaw ← ld .w32 o 0
    let rc ← un (.sext .w32) rcRaw
    let gt1 ← bin .sgt rc (← k 1)
    ifElseVoid gt1
      (do
        let rc1 ← bin .sub rc (← k 1)
        st .w32 o 0 rc1)
      (do
        let nz ← bin .ne rc (← k 0)
        ifDo nz do callV "lean_dec_ref_cold" #[o])
  if checkScalar then
    let isPtr ← emitIsPtr o
    ifDo isPtr body
  else
    body

private def emitCheckedAdd (a b : VReg) : BuildM VReg := do
  let r ← bin .add a b
  let wrap ← bin .ult r a
  ifDo wrap do
    callV "lean_internal_panic_overflow" #[]
    push (.trap "add_overflow")
  return r

private def emitCheckedMul (a b : VReg) : BuildM VReg := do
  let r ← bin .mul a b
  let aNz ← bin .ne a (← k 0)
  ifDo aNz do
    let q ← bin .udiv r a
    let bad ← bin .ne q b
    ifDo bad do
      callV "lean_internal_panic_overflow" #[]
      push (.trap "mul_overflow")
  return r

/-- Allocate a `lean_ctor_object` with 1 object field (`m_cs_sz = 16`, `m_rc = 1`, `m_other = 1`, `m_tag = tag`). -/
private def emitAllocCtor1 (tag : UInt64) (field0 : VReg) : BuildM VReg := do
  let o ← callR "lean_alloc_small_object_core" #[← k 16]
  st .w32 o 0 (← k 1)
  st .w8 o 6 (← k 1)
  st .w8 o 7 (← k tag)
  st .w64 o 8 field0
  return o

/-- Allocate a `ByteArray` (`lean_sarray_object`, `elem_size = 1`, `m_size = n`, `m_capacity = n`). -/
private def emitAllocByteArray (n : VReg) : BuildM VReg := do
  let total ← emitCheckedAdd (← k 24) n
  let o ← callR "lean_alloc_object" #[total]
  st .w32 o 0 (← k 1)
  st .w8 o 6 (← k 1)
  st .w8 o 7 (← k 248) -- LeanScalarArray
  st .w64 o 8 n
  st .w64 o 16 n
  return o

/-! ## 1. Native `rt/apply.c` Replacement (134 LOC -> 0 C) -/

private def emitCallN (fn a : VReg) (n : Nat) : BuildM Unit := do
  let mut loaded : Array VReg := Array.mkEmpty n
  for i in [0 : n] do
    let v ← ld .w64 a (Int32.ofInt (Int.ofNat (i * 8)))
    loaded := loaded.push v
  retV (← callIndR fn loaded)

private def miniApplyFuncs : Array Func := Id.run do
  let callHelper := mkFunc "__mini_rt_apply_call" 3 false fun p => do
    let fn := p[0]!; let arity := p[1]!; let a := p[2]!
    for n in [1 : 17] do
      let hit ← bin .eq arity (← k (UInt64.ofNat n))
      ifDo hit do emitCallN fn a n
    -- Default (`arity > 16`): `((obj * (*)(obj **))fn)(a)`
    retV (← callIndR fn #[a])

  let fixMoreHelper := mkFunc "__mini_rt_fix_more" 3 false fun p => do
    let f := p[0]!; let n := p[1]!; let asPtr := p[2]!
    let arity ← ld .w16 f 16
    let fixed ← ld .w16 f 18
    let newFixed ← bin .add fixed n
    let argBytes ← emitCheckedMul (← k 8) newFixed
    let total ← emitCheckedAdd (← k 24) argBytes
    let r ← callR "lean_alloc_object" #[total]
    st .w32 r 0 (← k 1)
    st .w8 r 6 (← k 0)
    st .w8 r 7 (← k 245) -- LeanClosure
    let fnPtr ← ld .w64 f 8
    st .w64 r 8 fnPtr
    st .w16 r 16 arity
    st .w16 r 18 newFixed
    let fromPtr ← bin .add f (← k 24)
    let toPtr ← bin .add r (← k 24)
    let excl ← emitIsExclusive f
    ifElseVoid excl
      (do
        let _ ← loop1 (← k 0) (fun i => bin .ult i fixed) fun i => do
          let off ← bin .shl i (← k 3)
          let elem ← ld .w64 (← bin .add fromPtr off) 0
          st .w64 (← bin .add toPtr off) 0 elem
          bin .add i (← k 1)
        callV "lean_free_object" #[f])
      (do
        let _ ← loop1 (← k 0) (fun i => bin .ult i fixed) fun i => do
          let off ← bin .shl i (← k 3)
          let elem ← ld .w64 (← bin .add fromPtr off) 0
          st .w64 (← bin .add toPtr off) 0 elem
          emitInc elem
          bin .add i (← k 1)
        emitDecRef f false)
    let toNew ← bin .add toPtr (← bin .shl fixed (← k 3))
    let _ ← loop1 (← k 0) (fun i => bin .ult i n) fun i => do
      let off ← bin .shl i (← k 3)
      let elem ← ld .w64 (← bin .add asPtr off) 0
      st .w64 (← bin .add toNew off) 0 elem
      bin .add i (← k 1)
    retV r

  let applyNFn := mkFunc "lean_apply_n" 3 true fun p => do
    let f0 := p[0]!
    let n0 ← un (.zext .w32) p[1]!
    let as0 := p[2]!
    -- 64-word (512-byte) stack buffer covers all closures with arity <= 64 with zero heap allocs;
    -- arities > 64 fall back to `rt_malloc`/`rt_free`.
    let fastSlot ← allocSlot 512 8
    let _ ← loop3 f0 n0 as0 (fun _ _ _ => k 1) fun f n asPtr => do
      let isScalar ← bin .ne (← bin .and f (← k 1)) (← k 0)
      ifDo isScalar do
        let _ ← loop1 (← k 0) (fun i => bin .ult i n) fun i => do
          let off ← bin .shl i (← k 3)
          let elem ← ld .w64 (← bin .add asPtr off) 0
          emitDecRef elem true
          bin .add i (← k 1)
        retV f
      let arity ← ld .w16 f 16
      let fixed ← ld .w16 f 18
      let totalArgs ← bin .add fixed n
      let short ← bin .ult totalArgs arity
      ifDo short do
        retV (← callR "__mini_rt_fix_more" #[f, n, asPtr])
      let taken ← bin .sub arity fixed
      let fnPtr ← ld .w64 f 8
      let useHeap ← bin .ugt arity (← k 64)
      let argsBuf ← ifElse useHeap
        (do
          let bytes ← emitCheckedMul arity (← k 8)
          callR "rt_malloc" #[bytes])
        (slotAddr fastSlot)
      let heldPtr ← bin .add f (← k 24)
      let excl ← emitIsExclusive f
      ifElseVoid excl
        (do
          let _ ← loop1 (← k 0) (fun i => bin .ult i fixed) fun i => do
            let off ← bin .shl i (← k 3)
            let elem ← ld .w64 (← bin .add heldPtr off) 0
            st .w64 (← bin .add argsBuf off) 0 elem
            bin .add i (← k 1)
          callV "lean_free_object" #[f])
        (do
          let _ ← loop1 (← k 0) (fun i => bin .ult i fixed) fun i => do
            let off ← bin .shl i (← k 3)
            let elem ← ld .w64 (← bin .add heldPtr off) 0
            st .w64 (← bin .add argsBuf off) 0 elem
            emitInc elem
            bin .add i (← k 1)
          emitDecRef f false)
      let argsTail ← bin .add argsBuf (← bin .shl fixed (← k 3))
      let _ ← loop1 (← k 0) (fun i => bin .ult i taken) fun i => do
        let off ← bin .shl i (← k 3)
        let elem ← ld .w64 (← bin .add asPtr off) 0
        st .w64 (← bin .add argsTail off) 0 elem
        bin .add i (← k 1)
      let r ← callR "__mini_rt_apply_call" #[fnPtr, arity, argsBuf]
      ifDo useHeap do callV "rt_free" #[argsBuf]
      let exact ← bin .eq taken n
      ifDo exact do retV r
      let nextAs ← bin .add asPtr (← bin .shl taken (← k 3))
      let nextN ← bin .sub n taken
      pure (r, nextN, nextAs)
    retV (← k 0)

  let applyMFn := mkFunc "lean_apply_m" 3 true fun p => do
    retV (← callR "lean_apply_n" #[p[0]!, p[1]!, p[2]!])

  let mut out : Array Func := #[callHelper, fixMoreHelper, applyNFn, applyMFn]
  for n in [1 : 17] do
    let fn := mkFunc s!"lean_apply_{n}" (n + 1) true fun p => do
      let slot ← allocSlot (n * 8) 8
      let buf ← slotAddr slot
      for i in [0 : n] do
        st .w64 buf (Int32.ofInt (Int.ofNat (i * 8))) p[i + 1]!
      retV (← callR "lean_apply_n" #[p[0]!, ← k (UInt64.ofNat n), buf])
    out := out.push fn
  return out

/-! ## 2. Native `rt/object.c` Replacement (247 LOC -> 0 C) -/

private def emitOnceLock (tok : VReg) : BuildM Unit := do
  let lockAddr ← bin .add tok (← k 4)
  let _ ← loop1 (← k 1) (fun prev => do bin .ne prev (← k 0)) fun _ => do
    let prev ← freshReg
    push (.atomicXchg32 prev lockAddr (← k 1))
    ifDo (← bin .ne prev (← k 0)) do push .hwPause
    pure prev

private def emitOnceUnlock (tok : VReg) : BuildM Unit := do
  push (.memBarrier .full)
  st .w32 tok 4 (← k 0)

private def mkIntOnceCold (name : String) (w : Width) : Func :=
  mkFunc name 3 true fun p => do
    let loc := p[0]!; let tok := p[1]!; let initFn := p[2]!
    emitOnceLock tok
    let st32 ← ld .w32 tok 0
    let need ← bin .ne st32 (← k 1)
    ifDo need do
      let v ← callIndR initFn #[]
      st w loc 0 v
      push (.memBarrier .full)
      st .w32 tok 0 (← k 1)
    let res ← ld w loc 0
    emitOnceUnlock tok
    retV res

private def mkFpOnceCold (name : String) (w : Width) (retTy : ValTy) : Func :=
  mkFuncTyped name #[.int, .int, .int] retTy true fun p => do
    let loc := p[0]!; let tok := p[1]!; let initFn := p[2]!
    emitOnceLock tok
    let st32 ← ld .w32 tok 0
    let need ← bin .ne st32 (← k 1)
    ifDo need do
      let v ← callIndR initFn #[] retTy
      st w loc 0 v
      push (.memBarrier .full)
      st .w32 tok 0 (← k 1)
    let res ← ld w loc 0
    emitOnceUnlock tok
    retV res

private def emitCmpResult3 (r : VReg) : BuildM VReg := do
  let lt0 ← bin .slt r (← k 0)
  let gt0 ← bin .sgt r (← k 0)
  let nonNeg ← sel gt0 (← k 2) (← k 1)
  sel lt0 (← k 0) nonNeg

private def miniObjectFuncs : Array Func := #[
  -- Growable object stack helpers for `lean_mark_persistent`
  -- Layout of `object_stack`: [0] items (u64), [8] count (u64), [16] capacity (u64)
  mkFunc "__mini_rt_stack_push" 2 false fun p => do
    let sp := p[0]!; let obj := p[1]!
    let cnt ← ld .w64 sp 8
    let cap ← ld .w64 sp 16
    let full ← bin .eq cnt cap
    ifDo full do
      let capIsZ ← bin .eq cap (← k 0)
      let cap2 ← bin .mul cap (← k 2)
      let newCap ← sel capIsZ (← k 64) cap2
      let bytes ← emitCheckedMul newCap (← k 8)
      let newItems ← callR "rt_malloc" #[bytes]
      let oldItems ← ld .w64 sp 0
      let hasOld ← bin .ne oldItems (← k 0)
      ifDo hasOld do
        let oldBytes ← bin .shl cnt (← k 3)
        callV "memcpy" #[newItems, oldItems, oldBytes]
        callV "rt_free" #[oldItems]
      st .w64 sp 0 newItems
      st .w64 sp 16 newCap
    let items ← ld .w64 sp 0
    let off ← bin .shl cnt (← k 3)
    st .w64 (← bin .add items off) 0 obj
    st .w64 sp 8 (← bin .add cnt (← k 1))
    retNone,

  mkFunc "__mini_rt_stack_push_all" 3 false fun p => do
    let sp := p[0]!; let atPtr := p[1]!; let count := p[2]!
    let _ ← loop1 (← k 0) (fun i => bin .ult i count) fun i => do
      let off ← bin .shl i (← k 3)
      let elem ← ld .w64 (← bin .add atPtr off) 0
      callV "__mini_rt_stack_push" #[sp, elem]
      bin .add i (← k 1)
    retNone,

  mkFunc "lean_mark_persistent" 1 true fun p => do
    let todoSlot ← allocSlot 24 8
    let todo ← slotAddr todoSlot
    let zero ← k 0
    st .w64 todo 0 zero
    st .w64 todo 8 zero
    st .w64 todo 16 zero
    callV "__mini_rt_stack_push" #[todo, p[0]!]
    let _ ← loop1 zero (fun _ => do let c ← ld .w64 todo 8; bin .ugt c zero) fun _ => do
      let c1 ← bin .sub (← ld .w64 todo 8) (← k 1)
      st .w64 todo 8 c1
      let items ← ld .w64 todo 0
      let o ← ld .w64 (← bin .add items (← bin .shl c1 (← k 3))) 0
      let isPtr ← emitIsPtr o
      ifDo isPtr do
        let rc ← ld .w32 o 0
        let hasRc ← bin .ne rc zero
        ifDo hasRc do
          st .w32 o 0 zero
          let tag ← ld .w8 o 7
          let isCtor ← bin .ule tag (← k 243) -- LeanMaxCtorTag
          ifElseVoid isCtor
            (do
              let nobjs ← ld .w8 o 6
              callV "__mini_rt_stack_push_all" #[todo, ← bin .add o (← k 8), nobjs])
            (do
              let isSarr ← bin .eq tag (← k 248)
              let isStr ← bin .eq tag (← k 249)
              let isMpz ← bin .eq tag (← k 250)
              let isLeaf ← bin .or (← bin .or isSarr isStr) isMpz
              ifElseVoid isLeaf (pure ()) do
                let isClos ← bin .eq tag (← k 245) -- LeanClosure
                ifElseVoid isClos
                  (do
                    let nfixed ← ld .w16 o 18
                    callV "__mini_rt_stack_push_all" #[todo, ← bin .add o (← k 24), nfixed])
                  (do
                    let isArr ← bin .eq tag (← k 246) -- LeanArray
                    ifElseVoid isArr
                      (do
                        let sz ← ld .w64 o 8
                        callV "__mini_rt_stack_push_all" #[todo, ← bin .add o (← k 24), sz])
                      (do
                        let isThunk ← bin .eq tag (← k 251) -- LeanThunk
                        ifElseVoid isThunk
                          (do
                            let val ← ld .w64 o 8
                            let clos ← ld .w64 o 16
                            ifDo (← bin .ne clos zero) do callV "__mini_rt_stack_push" #[todo, clos]
                            ifDo (← bin .ne val zero) do callV "__mini_rt_stack_push" #[todo, val])
                          (do
                            let isRef ← bin .eq tag (← k 253) -- LeanRef
                            ifElseVoid isRef
                              (do
                                let val ← ld .w64 o 8
                                ifDo (← bin .ne val zero) do callV "__mini_rt_stack_push" #[todo, val])
                              (do
                                callV "rt_stop" #[← cstr "an object of a kind this runtime does not have was made permanent"]
                                push (.trap "mark_persistent"))))))
      pure zero
    let itemsFin ← ld .w64 todo 0
    ifDo (← bin .ne itemsFin zero) do callV "rt_free" #[itemsFin]
    retNone,

  -- Once-cell cold initializers (all 8 variants, MT-safe via per-cell `tok->lock`)
  mkFunc "lean_obj_once_cold" 3 true fun p => do
    let loc := p[0]!; let tok := p[1]!; let initFn := p[2]!
    emitOnceLock tok
    let st32 ← ld .w32 tok 0
    let need ← bin .ne st32 (← k 1)
    ifDo need do
      let v ← callIndR initFn #[]
      st .w64 loc 0 v
      callV "lean_mark_persistent" #[v]
      push (.memBarrier .full)
      st .w32 tok 0 (← k 1)
    let res ← ld .w64 loc 0
    emitOnceUnlock tok
    retV res,

  mkIntOnceCold "lean_uint8_once_cold" .w8,
  mkIntOnceCold "lean_uint16_once_cold" .w16,
  mkIntOnceCold "lean_uint32_once_cold" .w32,
  mkIntOnceCold "lean_uint64_once_cold" .w64,
  mkIntOnceCold "lean_usize_once_cold" .w64,
  mkFpOnceCold "lean_float32_once_cold" .f32 .f32,
  mkFpOnceCold "lean_float_once_cold" .f64 .f64,

  -- Mutable cell (`LeanRef = 253`) + standard `ST.Ref` accessors
  mkFunc "lean_st_mk_ref" 1 true fun p => do
    let o ← callR "lean_alloc_small_object_core" #[← k 16]
    st .w32 o 0 (← k 1)
    st .w8 o 6 (← k 0)
    st .w8 o 7 (← k 253) -- LeanRef
    st .w64 o 8 p[0]!
    retV o,

  mkFunc "lean_st_ref_get" 1 true fun p => do
    let val ← ld .w64 p[0]! 8
    emitInc val
    retV val,

  mkFunc "lean_st_ref_take" 1 true fun p => do
    let val ← ld .w64 p[0]! 8
    st .w64 p[0]! 8 (← k 1)
    retV val,

  mkFunc "lean_st_ref_put" 2 true fun p => do
    let old ← ld .w64 p[0]! 8
    emitDecRef old true
    st .w64 p[0]! 8 p[1]!
    retV (← k 1),

  mkFunc "lean_st_ref_swap" 2 true fun p => do
    let old ← ld .w64 p[0]! 8
    st .w64 p[0]! 8 p[1]!
    retV old,

  mkFunc "lean_del_object" 1 true fun p => do
    let o := p[0]!
    ifDo (← bin .ne o (← k 0)) do
      ifDo (← emitIsPtr o) do callV "rt_free" #[o]
    retNone,

  mkFunc "lean_obj_tag_nat" 1 true fun p => do
    let o := p[0]!
    let tag ← ifElse (← emitIsPtr o) (ld .w8 o 7) (emitUnbox o)
    retV (← emitBox tag),

  -- Standard scalar-array / array / string C-runtime primitives
  mkFunc "lean_alloc_sarray" 3 true fun p => do
    let esz ← un (.zext .w32) p[0]!
    let sz := p[1]!; let cap0 := p[2]!
    let cap ← sel (← bin .ult cap0 sz) sz cap0
    let total ← emitCheckedAdd (← k 24) (← emitCheckedMul esz cap)
    let o ← callR "lean_alloc_object" #[total]
    st .w32 o 0 (← k 1)
    st .w8 o 6 esz
    st .w8 o 7 (← k 248) -- LeanScalarArray
    st .w64 o 8 sz
    st .w64 o 16 cap
    retV o,

  mkFunc "lean_copy_sarray" 2 true fun p => do
    let a := p[0]!; let cap0 := p[1]!
    let sz ← ld .w64 a 8
    let esz ← bin .and (← ld .w8 a 6) (← k 0x7F)
    let cap ← sel (← bin .ult cap0 sz) sz cap0
    let r ← callR "lean_alloc_sarray" #[esz, sz, cap]
    ifDo (← bin .ugt sz (← k 0)) do
      callV "memcpy" #[← bin .add r (← k 24), ← bin .add a (← k 24), ← bin .mul sz esz]
    emitDecRef a true
    retV r,

  mkFunc "lean_copy_sarray_nonlinear" 2 true fun p => do
    retV (← callR "lean_copy_sarray" #[p[0]!, p[1]!]),

  mkFunc "lean_byte_array_copy" 1 true fun p => do
    let a := p[0]!
    retV (← callR "lean_copy_sarray" #[a, ← ld .w64 a 8]),

  mkFunc "lean_mk_empty_array_with_capacity" 1 true fun p => do
    let cap ← emitUnbox p[0]!
    let total ← emitCheckedAdd (← k 24) (← emitCheckedMul cap (← k 8))
    let o ← callR "lean_alloc_object" #[total]
    st .w32 o 0 (← k 1)
    st .w8 o 6 (← k 0)
    st .w8 o 7 (← k 246) -- LeanArray
    st .w64 o 8 (← k 0)
    st .w64 o 16 cap
    retV o,

  mkFunc "lean_mk_string_from_bytes" 2 true fun p => do
    let ptr := p[0]!; let sz := p[1]!
    let (_, ulen) ← loop2 (← k 0) (← k 0)
      (fun i _ => bin .ult i sz)
      (fun i n => do
        let b ← ld .w8 (← bin .add ptr i) 0
        let isCont ← bin .eq (← bin .and b (← k 0xC0)) (← k 0x80)
        let inc ← sel isCont (← k 0) (← k 1)
        pure (← bin .add i (← k 1), ← bin .add n inc))
    retV (← callR "lean_mk_string_unchecked" #[ptr, sz, ulen]),

  mkFunc "lean_string_dec_eq" 2 true fun p => do
    let s1 := p[0]!; let s2 := p[1]!
    ifDo (← bin .eq s1 s2) do retV (← k 1)
    ifDo (← bin .ne (← ld .w64 s1 8) (← ld .w64 s2 8)) do retV (← k 0)
    retV (← callR "lean_string_eq_cold" #[s1, s2]),

  mkFunc "lean_string_validate_utf8" 1 true fun p => do
    let a := p[0]!
    let sz ← ld .w64 a 8
    let base ← bin .add a (← k 24)
    let zero ← k 0
    let _ ← loop1 zero (fun i => bin .ult i sz) fun i => do
      let rem ← bin .sub sz i
      let b0 ← ld .w8 (← bin .add base i) 0
      let b1 ← ifElse (← bin .ugt rem (← k 1)) (ld .w8 (← bin .add base (← bin .add i (← k 1))) 0) (pure zero)
      let b2 ← ifElse (← bin .ugt rem (← k 2)) (ld .w8 (← bin .add base (← bin .add i (← k 2))) 0) (pure zero)
      let b3 ← ifElse (← bin .ugt rem (← k 3)) (ld .w8 (← bin .add base (← bin .add i (← k 3))) 0) (pure zero)
      let taken ← bin .and (← callR "rt_utf8_strict" #[b0, b1, b2, b3, rem]) (← k 0xFF)
      ifDo (← bin .eq taken zero) do retV zero
      bin .add i taken
    retV (← k 1),

  mkFunc "lean_string_from_utf8_unchecked" 1 true fun p => do
    let a := p[0]!
    let sz ← ld .w64 a 8
    let r ← callR "lean_mk_string_from_bytes" #[← bin .add a (← k 24), sz]
    emitDecRef a true
    retV r,

  -- Floating-point bitcasts
  mkFuncTyped "lean_float_of_bits" #[.int] .f64 true fun p => do
    retV (← un .bitsToF64 p[0]!),
  mkFuncTyped "lean_float32_of_bits" #[.int] .f32 true fun p => do
    retV (← un .bitsToF32 p[0]!),

  -- Lazy thunk evaluation
  mkFunc "lean_thunk_get_core" 1 true fun p => do
    let t := p[0]!
    let clos ← ld .w64 t 16
    let isNull ← bin .eq clos (← k 0)
    ifDo isNull do
      callV "rt_stop" #[← cstr "a lazy value was asked for while it was being computed"]
      push (.trap "thunk_cycle")
    st .w64 t 16 (← k 0)
    let val ← callR "lean_apply_1" #[clos, ← k 1] -- lean_box(0) = 1
    st .w64 t 8 val
    retV val,

  -- Structural `Lean.Name` equality
  mkFunc "lean_name_eq" 2 true fun p => do
    let n1 := p[0]!; let n2 := p[1]!
    ifDo (← bin .eq n1 n2) do retV (← k 1)
    let s1 ← bin .and n1 (← k 1)
    let s2 ← bin .and n2 (← k 1)
    ifDo (← bin .ne s1 s2) do retV (← k 0)
    -- `lean_name_hash_ptr(n) = lean_ctor_get_uint64(n, 2 * sizeof(void*))` = offset `8 + 16 = 24`
    let h1 ← ld .w64 n1 24
    let h2 ← ld .w64 n2 24
    ifDo (← bin .ne h1 h2) do retV (← k 0)
    let _ ← loop2 n1 n2 (fun _ _ => k 1) fun a1 a2 => do
      let t1 ← ld .w8 a1 7
      let t2 ← ld .w8 a2 7
      ifDo (← bin .ne t1 t2) do retV (← k 0)
      let f1 ← ld .w64 a1 16
      let f2 ← ld .w64 a2 16
      let isStr ← bin .eq t1 (← k 1)
      ifElseVoid isStr
        (do
          -- Inline `lean_string_eq(f1, f2)`
          ifDo (← bin .ne f1 f2) do
            let sz1 ← ld .w64 f1 8
            let sz2 ← ld .w64 f2 8
            ifDo (← bin .ne sz1 sz2) do retV (← k 0)
            let eqS ← bin .and (← callR "lean_string_eq_cold" #[f1, f2]) (← k 0xFF)
            ifDo (← bin .eq eqS (← k 0)) do retV (← k 0))
        (do
          -- Inline `lean_nat_eq(f1, f2)`
          let bothScalar ← bin .and (← bin .and f1 f2) (← k 1)
          ifElseVoid bothScalar
            (do ifDo (← bin .ne f1 f2) do retV (← k 0))
            (do
              let eqN ← bin .and (← callR "lean_nat_big_eq" #[f1, f2]) (← k 0xFF)
              ifDo (← bin .eq eqN (← k 0)) do retV (← k 0)))
      let p1 ← ld .w64 a1 8
      let p2 ← ld .w64 a2 8
      ifDo (← bin .eq p1 p2) do retV (← k 1)
      let ps1 ← bin .and p1 (← k 1)
      let ps2 ← bin .and p2 (← k 1)
      ifDo (← bin .ne ps1 ps2) do retV (← k 0)
      pure (p1, p2)
    retV (← k 0),

  -- Huge RC increment (ST saturates to `LEAN_RC_STUCK_ST`; MT atomic subtract when unstuck)
  mkFunc "lean_inc_ref_huge_n" 2 true fun p => do
    let o := p[0]!; let n := p[1]!
    let rcRaw ← ld .w32 o 0
    let rc ← un (.sext .w32) rcRaw
    let isSt ← bin .sgt rc (← k 0)
    ifElseVoid isSt
      (do
        let avail ← bin .sub (← k 0x7FFFFFFF) rc
        let ovf ← bin .ugt n avail
        ifElseVoid ovf
          (st .w32 o 0 (← k 0x80010000)) -- LEAN_RC_STUCK_ST
          (st .w32 o 0 (← bin .add rc n)))
      (do
        let isMt ← bin .ugt rcRaw (← k 0x90000000) -- LEAN_RC_STICKY
        ifDo isMt do push (.atomicSub32 o n))
    retNone,

  -- Allocator object wrappers
  mkFunc "lean_alloc_small_object_core" 1 true fun p => do
    let sz ← un (.zext .w32) p[0]!
    let o ← callR "rt_malloc" #[sz]
    st .w16 o 4 sz
    retV o,

  mkFunc "lean_alloc_object" 1 true fun p => do
    let o ← callR "rt_malloc" #[p[0]!]
    st .w16 o 4 (← k 0)
    retV o,

  mkFunc "lean_free_object" 1 true fun p => do
    callV "rt_free" #[p[0]!]
    retNone,

  -- `LEAN_MIMALLOC` compatibility (`lean_wipe_free_ctor` calls `mi_free`)
  mkFunc "mi_free" 1 true fun p => do
    callV "rt_free" #[p[0]!]
    retNone,

  -- Stack scrubbing & Layer-3 `@[secret]` SecretBuf (tag 248 = leaf; `Mini/Alloc.rt_free` zeroes with `.keep`)
  mkFunc "lean_scrub_stack" 1 true fun p => do
    let bytes := p[0]!
    let slot ← allocSlot 1024 8
    let base ← slotAddr slot
    -- Clamp BEFORE adding 7 so `bytes > UInt64.max - 7` never wraps to 0 words.
    let tooMany ← bin .ugt bytes (← k 1024)
    let clamped ← sel tooMany (← k 1024) bytes
    let nw ← bin .lshr (← bin .add clamped (← k 7)) (← k 3)
    let start ← bin .sub (← k 128) nw
    let zero ← k 0
    let _ ← loop1 start (fun i => do bin .ult i (← k 128)) fun i => do
      let addr ← bin .add base (← bin .shl i (← k 3))
      vst .w64 addr 0 zero
      bin .add i (← k 1)
    push (.memBarrier .full)
    retNone,

  mkFunc "lean_secret_buf_alloc" 1 true fun p => do
    let cap := p[0]!
    let o ← callR "lean_alloc_object" #[← emitCheckedAdd (← k 16) cap]
    st .w32 o 0 (← k 1)
    st .w8 o 6 (← k 0)
    st .w8 o 7 (← k 248) -- LeanScalarArray leaf (0 child ptrs; `Mini/Alloc.rt_free` zeroes on drop)
    st .w64 o 8 cap
    let data ← bin .add o (← k 16)
    let zero ← k 0
    let _ ← loop1 zero (fun i => bin .ult i cap) fun i => do
      vst .w8 (← bin .add data i) 0 zero
      bin .add i (← k 1)
    retV o,

  mkFunc "lean_secret_buf_size" 1 true fun p => do retV (← ld .w64 p[0]! 8),

  mkFunc "lean_secret_buf_uget" 2 true fun p => do
    let b := p[0]!; let idx := p[1]!
    let ok ← bin .ult idx (← ld .w64 b 8)
    retV (← ifElse ok (ld .w8 (← bin .add (← bin .add b (← k 16)) idx) 0) (k 0)),

  mkFunc "lean_secret_buf_uset" 3 true fun p => do
    let b := p[0]!; let idx := p[1]!; let val := p[2]!
    ifDo (← bin .ult idx (← ld .w64 b 8)) do
      st .w8 (← bin .add (← bin .add b (← k 16)) idx) 0 val
    retV b,

  mkFunc "lean_secret_buf_wipe" 1 true fun p => do
    let b := p[0]!
    let cap ← ld .w64 b 8
    let data ← bin .add b (← k 16)
    let zero ← k 0
    let _ ← loop1 zero (fun i => bin .ult i cap) fun i => do
      vst .w8 (← bin .add data i) 0 zero
      bin .add i (← k 1)
    push (.memBarrier .full)
    retV b,

  mkFunc "lean_secret_buf_ct_eq" 2 true fun p => do
    let a := p[0]!; let b := p[1]!
    let capA ← ld .w64 a 8
    ifDo (← bin .ne capA (← ld .w64 b 8)) do retV (← k 0)
    let dataA ← bin .add a (← k 16)
    let dataB ← bin .add b (← k 16)
    let (_, diff) ← loop2 (← k 0) (← k 0)
      (fun i _ => bin .ult i capA)
      (fun i acc => do
        let x ← bin .xor (← ld .w8 (← bin .add dataA i) 0) (← ld .w8 (← bin .add dataB i) 0)
        pure (← bin .add i (← k 1), ← bin .or acc x))
    let d ← freshReg
    push (.ctBarrier d diff)
    let sign ← bin .lshr (← bin .or d (← bin .sub (← k 0) d)) (← k 63)
    retV (← bin .xor sign (← k 1)),

  -- Lean 4.38+ string & ByteArray comparison helpers
  mkFunc "lean_string_memcmp_lt" 5 true fun p => do
    let lb ← bin .add (← bin .add p[0]! (← k 32)) (← bin .lshr p[2]! (← k 1))
    let rb ← bin .add (← bin .add p[1]! (← k 32)) (← bin .lshr p[3]! (← k 1))
    let len ← bin .lshr p[4]! (← k 1)
    let r ← un (.sext .w32) (← callR "memcmp" #[lb, rb, len])
    retV (← bin .slt r (← k 0)),

  mkFunc "lean_string_memcmp_compare" 5 true fun p => do
    let lb ← bin .add (← bin .add p[0]! (← k 32)) (← bin .lshr p[2]! (← k 1))
    let rb ← bin .add (← bin .add p[1]! (← k 32)) (← bin .lshr p[3]! (← k 1))
    let len ← bin .lshr p[4]! (← k 1)
    let r ← un (.sext .w32) (← callR "memcmp" #[lb, rb, len])
    retV (← emitCmpResult3 r),

  mkFunc "lean_string_compare" 2 true fun p => do
    let s1 := p[0]!; let s2 := p[1]!
    let sz1 ← bin .sub (← ld .w64 s1 8) (← k 1)
    let sz2 ← bin .sub (← ld .w64 s2 8) (← k 1)
    let minSz ← sel (← bin .ult sz1 sz2) sz1 sz2
    let r ← un (.sext .w32) (← callR "memcmp" #[← bin .add s1 (← k 32), ← bin .add s2 (← k 32), minSz])
    ifDo (← bin .slt r (← k 0)) do retV (← k 0)
    ifDo (← bin .sgt r (← k 0)) do retV (← k 2)
    let ltSz ← bin .ult sz1 sz2
    let gtSz ← bin .ugt sz1 sz2
    let nonLt ← sel gtSz (← k 2) (← k 1)
    retV (← sel ltSz (← k 0) nonLt),

  mkFunc "lean_byte_array_lt" 2 true fun p => do
    let a1 := p[0]!; let a2 := p[1]!
    let sz1 ← ld .w64 a1 8
    let sz2 ← ld .w64 a2 8
    let minSz ← sel (← bin .ult sz1 sz2) sz1 sz2
    let r ← un (.sext .w32) (← callR "memcmp" #[← bin .add a1 (← k 24), ← bin .add a2 (← k 24), minSz])
    let lt0 ← bin .slt r (← k 0)
    let eq0 ← bin .eq r (← k 0)
    let ltSz ← bin .ult sz1 sz2
    retV (← bin .or lt0 (← bin .and eq0 ltSz)),

  mkFunc "lean_byte_array_compare" 2 true fun p => do
    let a1 := p[0]!; let a2 := p[1]!
    let sz1 ← ld .w64 a1 8
    let sz2 ← ld .w64 a2 8
    let minSz ← sel (← bin .ult sz1 sz2) sz1 sz2
    let r ← un (.sext .w32) (← callR "memcmp" #[← bin .add a1 (← k 24), ← bin .add a2 (← k 24), minSz])
    ifDo (← bin .slt r (← k 0)) do retV (← k 0)
    ifDo (← bin .sgt r (← k 0)) do retV (← k 2)
    let ltSz ← bin .ult sz1 sz2
    let gtSz ← bin .ugt sz1 sz2
    let nonLt ← sel gtSz (← k 2) (← k 1)
    retV (← sel ltSz (← k 0) nonLt),

  -- Panic & runtime module initialization hooks (delegate to platform `rt_stop`)
  mkFunc "lean_internal_panic_overflow" 0 true fun _ => do
    callV "rt_stop" #[← cstr "overflow"]
    push (.trap "overflow")
    retNone,

  mkFunc "lean_internal_panic_out_of_memory" 0 true fun _ => do
    callV "rt_stop" #[← cstr "out of memory"]
    push (.trap "oom")
    retNone,

  mkFunc "lean_internal_panic_unreachable" 0 true fun _ => do
    callV "rt_stop" #[← cstr "unreachable"]
    push (.trap "unreachable")
    retNone,

  mkFunc "lean_initialize_runtime_module" 0 true fun _ => do
    retNone,

  -- Iterative zero-allocation object drop (`lean_dec_ref_cold`):
  -- Pending objects with rc == 1 are linked through the low 48 bits of their header (`m_rc` + `m_cs_sz`),
  -- preserving `m_other` (byte 6) and `m_tag` (byte 7) and sign-extending bit 47 on pop for canonical pointers.
  mkFunc "__mini_rt_dec_child" 2 false fun p => do
    let y := p[0]!; let todoAddr := p[1]!
    ifDo (← bin .eq y (← k 0)) do retNone
    ifDo (← bin .ne (← bin .and y (← k 1)) (← k 0)) do retNone
    let rcRaw ← ld .w32 y 0
    let rc ← un (.sext .w32) rcRaw
    ifDo (← bin .sle rc (← k 0)) do retNone
    ifDo (← bin .sgt rc (← k 1)) do
      st .w32 y 0 (← bin .sub rcRaw (← k 1))
      retNone
    let curTodo ← ld .w64 todoAddr 0
    let hdr ← ld .w64 y 0
    let hi ← bin .and hdr (← k 0xFFFF000000000000)
    let lo ← bin .and curTodo (← k 0x0000FFFFFFFFFFFF)
    st .w64 y 0 (← bin .or hi lo)
    st .w64 todoAddr 0 y
    retNone,

  mkFunc "lean_dec_ref_cold" 1 true fun p => do
    let o0 := p[0]!
    ifDo (← bin .eq o0 (← k 0)) do retNone
    ifDo (← bin .ne (← bin .and o0 (← k 1)) (← k 0)) do retNone
    let rcRaw ← ld .w32 o0 0
    let rc ← un (.sext .w32) rcRaw
    ifDo (← bin .sle rc (← k 0)) do retNone
    ifDo (← bin .sgt rc (← k 1)) do
      st .w32 o0 0 (← bin .sub rcRaw (← k 1))
      retNone
    let todoSlot ← allocSlot 8 8
    let todoAddr ← slotAddr todoSlot
    st .w64 todoAddr 0 (← k 0)
    let _ ← loop1 o0 (fun cur => do bin .ne cur (← k 0)) fun cur => do
      let tag ← ld .w8 cur 7
      ifElseVoid (← bin .ule tag (← k 243))
        (do
          let n ← ld .w8 cur 6
          let base ← bin .add cur (← k 8)
          let _ ← loop1 (← k 0) (fun i => bin .ult i n) fun i => do
            let child ← ld .w64 (← bin .add base (← bin .shl i (← k 3))) 0
            callV "__mini_rt_dec_child" #[child, todoAddr]
            bin .add i (← k 1)
          pure ())
        (do
          ifElseVoid (← bin .eq tag (← k 245))
            (do
              let n ← ld .w16 cur 18
              let base ← bin .add cur (← k 24)
              let _ ← loop1 (← k 0) (fun i => bin .ult i n) fun i => do
                let child ← ld .w64 (← bin .add base (← bin .shl i (← k 3))) 0
                callV "__mini_rt_dec_child" #[child, todoAddr]
                bin .add i (← k 1)
              pure ())
            (do
              ifElseVoid (← bin .eq tag (← k 246))
                (do
                  let n ← ld .w64 cur 8
                  let base ← bin .add cur (← k 24)
                  let _ ← loop1 (← k 0) (fun i => bin .ult i n) fun i => do
                    let child ← ld .w64 (← bin .add base (← bin .shl i (← k 3))) 0
                    callV "__mini_rt_dec_child" #[child, todoAddr]
                    bin .add i (← k 1)
                  pure ())
                (do
                  ifElseVoid (← bin .eq tag (← k 251))
                    (do
                      let val ← ld .w64 cur 8
                      let clos ← ld .w64 cur 16
                      callV "__mini_rt_dec_child" #[val, todoAddr]
                      callV "__mini_rt_dec_child" #[clos, todoAddr])
                    (do
                      ifDo (← bin .eq tag (← k 253)) do
                        let val ← ld .w64 cur 8
                        callV "__mini_rt_dec_child" #[val, todoAddr]))))
      callV "lean_free_object" #[cur]
      let next ← ld .w64 todoAddr 0
      ifDo (← bin .ne next (← k 0)) do
        let nhdr ← ld .w64 next 0
        let shifted ← bin .shl nhdr (← k 16)
        let nextTodo ← bin .ashr shifted (← k 16)
        st .w64 todoAddr 0 nextTodo
      pure next
    retNone,

  -- ByteArray COW growth & mutation helpers
  mkFunc "__mini_rt_alloc_grown_sarr" 3 false fun p => do
    let a := p[0]!; let need := p[1]!; let exact := p[2]!
    let rc ← ld .w32 a 0
    let cap ← ld .w64 a 16
    let canReuse ← bin .and (← bin .eq rc (← k 1)) (← bin .uge cap need)
    ifDo canReuse do retV a
    let exactByte ← bin .and exact (← k 0xFF)
    let newCap ← ifElse (← bin .ne exactByte (← k 0)) (pure need) do
      let needPlus8 ← emitCheckedAdd need (← k 8)
      let halfMax ← k 0x7FFFFFFFFFFFFFFF
      let doubled ← ifElse (← bin .ule cap halfMax) (bin .shl cap (← k 1)) (k 0xFFFFFFFFFFFFFFFF)
      sel (← bin .ugt doubled need) doubled needPlus8
    let sz ← ld .w64 a 8
    let r ← callR "lean_alloc_sarray" #[← k 1, sz, newCap]
    ifDo (← bin .ugt sz (← k 0)) do
      callV "memcpy" #[← bin .add r (← k 24), ← bin .add a (← k 24), sz]
    retV r,

  mkFunc "lean_byte_array_push" 2 true fun p => do
    let a := p[0]!; let b := p[1]!
    let sz ← ld .w64 a 8
    let need ← emitCheckedAdd sz (← k 1)
    let r ← callR "__mini_rt_alloc_grown_sarr" #[a, need, ← k 0]
    st .w8 (← bin .add (← bin .add r (← k 24)) sz) 0 b
    st .w64 r 8 need
    ifDo (← bin .ne r a) do callV "lean_dec_ref_cold" #[a]
    retV r,

  -- `src` is borrowed, `dst` is owned (matches `lean.h`).
  mkFunc "lean_byte_array_copy_slice" 6 true fun p => do
    let src := p[0]!; let oso := p[1]!; let dst := p[2]!
    let odo := p[3]!; let olen := p[4]!; let exact := p[5]!
    let maxSat ← k 0x7FFFFFFFFFFFFFFF
    let unboxSat (o : VReg) : BuildM VReg := do
      let isSc ← bin .ne (← bin .and o (← k 1)) (← k 0)
      sel isSc (← bin .lshr o (← k 1)) maxSat
    let so ← unboxSat oso
    let dn0 ← unboxSat odo
    let len0 ← unboxSat olen
    let sSize ← ld .w64 src 8
    let dSize ← ld .w64 dst 8
    let oob ← bin .or (← bin .uge so sSize) (← bin .eq len0 (← k 0))
    ifDo oob do retV dst
    let avail ← bin .sub sSize so
    let len ← sel (← bin .ugt len0 avail) avail len0
    let dn ← sel (← bin .ugt dn0 dSize) dSize dn0
    let dnEnd ← emitCheckedAdd dn len
    let endSz ← sel (← bin .ugt dnEnd dSize) dnEnd dSize
    let r ← callR "__mini_rt_alloc_grown_sarr" #[dst, endSz, ← bin .and exact (← k 0xFF)]
    let sData ← bin .add (← bin .add src (← k 24)) so
    let rData ← bin .add (← bin .add r (← k 24)) dn
    let isBack ← bin .and (← bin .eq r src) (← bin .ugt dn so)
    ifElseVoid isBack
      (do
        let _ ← loop1 len (fun i => do bin .ugt i (← k 0)) fun i => do
          let i1 ← bin .sub i (← k 1)
          let byte ← ld .w8 (← bin .add sData i1) 0
          st .w8 (← bin .add rData i1) 0 byte
          pure i1
        pure ())
      (do
        let _ ← loop1 (← k 0) (fun i => bin .ult i len) fun i => do
          let byte ← ld .w8 (← bin .add sData i) 0
          st .w8 (← bin .add rData i) 0 byte
          bin .add i (← k 1)
        pure ())
    st .w64 r 8 endSz
    ifDo (← bin .ne r dst) do callV "lean_dec_ref_cold" #[dst]
    retV r,

  -- String allocation, equality, UTF-8 conversion, append, and List Char construction
  mkFunc "__mini_rt_alloc_str" 2 false fun p => do
    let bytes := p[0]!; let cap := p[1]!
    let total ← emitCheckedAdd (← k 32) cap
    let s ← callR "lean_alloc_object" #[total]
    st .w32 s 0 (← k 1)
    st .w8 s 6 (← k 0)
    st .w8 s 7 (← k 249) -- LeanString
    st .w64 s 8 bytes
    st .w64 s 16 cap
    st .w64 s 24 (← k 0)
    retV s,

  mkFunc "lean_mk_string_unchecked" 3 true fun p => do
    let src := p[0]!; let sz := p[1]!; let len := p[2]!
    let sz1 ← emitCheckedAdd sz (← k 1)
    let s ← callR "__mini_rt_alloc_str" #[sz1, sz1]
    st .w64 s 24 len
    ifDo (← bin .ugt sz (← k 0)) do
      callV "memcpy" #[← bin .add s (← k 32), src, sz]
    st .w8 (← bin .add (← bin .add s (← k 32)) sz) 0 (← k 0)
    retV s,

  mkFunc "lean_string_eq_cold" 2 true fun p => do
    let a := p[0]!; let b := p[1]!
    let szA ← ld .w64 a 8
    let szB ← ld .w64 b 8
    ifDo (← bin .ne szA szB) do retV (← k 0)
    let r ← un (.sext .w32) (← callR "memcmp" #[← bin .add a (← k 32), ← bin .add b (← k 32), szA])
    retV (← bin .eq r (← k 0)),

  mkFunc "lean_sarray_eq_cold" 2 true fun p => do
    let a := p[0]!; let b := p[1]!
    let szA ← ld .w64 a 8
    let szB ← ld .w64 b 8
    ifDo (← bin .ne szA szB) do retV (← k 0)
    let r ← un (.sext .w32) (← callR "memcmp" #[← bin .add a (← k 24), ← bin .add b (← k 24), szA])
    retV (← bin .eq r (← k 0)),

  mkFunc "lean_string_to_utf8" 1 true fun p => do
    let o := p[0]!
    let sz ← ld .w64 o 8
    let n ← ifElse (← bin .ugt sz (← k 0)) (bin .sub sz (← k 1)) (k 0)
    let r ← callR "lean_alloc_sarray" #[← k 1, n, n]
    ifDo (← bin .ugt n (← k 0)) do
      callV "memcpy" #[← bin .add r (← k 24), ← bin .add o (← k 32), n]
    callV "lean_dec_ref_cold" #[o]
    retV r,

  -- `o` is owned, `p` is borrowed (matches `lean.h`); safe for in-place and reallocating self-append.
  mkFunc "lean_string_append" 2 true fun p => do
    let o := p[0]!; let rhs := p[1]!
    let szB ← ld .w64 rhs 8
    ifDo (← bin .ule szB (← k 1)) do retV o
    let szA ← ld .w64 o 8
    let saBytes ← ifElse (← bin .ugt szA (← k 0)) (bin .sub szA (← k 1)) (k 0)
    let sbBytes ← bin .sub szB (← k 1)
    let sum ← emitCheckedAdd saBytes sbBytes
    let n ← emitCheckedAdd sum (← k 1)
    let la ← ld .w64 o 24
    let lb ← ld .w64 rhs 24
    let rcA ← ld .w32 o 0
    let capA ← ld .w64 o 16
    let canReuse ← bin .and (← bin .eq rcA (← k 1)) (← bin .uge capA n)
    let r ← ifElse canReuse (pure o) do
      let halfMax ← k 0x7FFFFFFFFFFFFFFF
      let newCap ← ifElse (← bin .ule n halfMax) (bin .shl n (← k 1)) (pure n)
      let nr ← callR "__mini_rt_alloc_str" #[n, newCap]
      ifDo (← bin .ugt saBytes (← k 0)) do
        callV "memcpy" #[← bin .add nr (← k 32), ← bin .add o (← k 32), saBytes]
      pure nr
    let dstP ← bin .add (← bin .add r (← k 32)) saBytes
    let srcP ← bin .add rhs (← k 32)
    let _ ← loop1 (← k 0) (fun i => bin .ult i sbBytes) fun i => do
      let byte ← ld .w8 (← bin .add srcP i) 0
      st .w8 (← bin .add dstP i) 0 byte
      bin .add i (← k 1)
    st .w8 (← bin .add (← bin .add r (← k 32)) sum) 0 (← k 0)
    st .w64 r 8 n
    st .w64 r 24 (← bin .add la lb)
    ifDo (← bin .ne r o) do callV "lean_dec_ref_cold" #[o]
    retV r,

  -- `cs` (`List Char`) is consumed (matches `lean.h`).
  mkFunc "lean_string_mk" 1 true fun p => do
    let cs := p[0]!
    let (_, nBytes, kChars) ← loop3 cs (← k 0) (← k 0)
      (fun c _ _ => emitIsPtr c)
      fun c n kLen => do
        let x ← bin .lshr (← ld .w64 c 8) (← k 1)
        let w1 ← sel (← bin .ult x (← k 0x10000)) (← k 3) (← k 4)
        let w2 ← sel (← bin .ult x (← k 0x800)) (← k 2) w1
        let w ← sel (← bin .ult x (← k 0x80)) (← k 1) w2
        let n' ← emitCheckedAdd n w
        let k' ← bin .add kLen (← k 1)
        let nxt ← ld .w64 c 16
        pure (nxt, n', k')
    let n1 ← emitCheckedAdd nBytes (← k 1)
    let s ← callR "__mini_rt_alloc_str" #[n1, n1]
    st .w64 s 24 kChars
    let (_, dEnd) ← loop2 cs (← bin .add s (← k 32))
      (fun c _ => emitIsPtr c)
      fun c d => do
        let x ← bin .lshr (← ld .w64 c 8) (← k 1)
        let nxt ← ld .w64 c 16
        let d' ← ifElse (← bin .ult x (← k 0x80))
          (do
            st .w8 d 0 x
            bin .add d (← k 1))
          (ifElse (← bin .ult x (← k 0x800))
            (do
              st .w8 d 0 (← bin .or (← k 0xC0) (← bin .lshr x (← k 6)))
              st .w8 d 1 (← bin .or (← k 0x80) (← bin .and x (← k 63)))
              bin .add d (← k 2))
            (ifElse (← bin .ult x (← k 0x10000))
              (do
                st .w8 d 0 (← bin .or (← k 0xE0) (← bin .lshr x (← k 12)))
                st .w8 d 1 (← bin .or (← k 0x80) (← bin .and (← bin .lshr x (← k 6)) (← k 63)))
                st .w8 d 2 (← bin .or (← k 0x80) (← bin .and x (← k 63)))
                bin .add d (← k 3))
              (do
                st .w8 d 0 (← bin .or (← k 0xF0) (← bin .lshr x (← k 18)))
                st .w8 d 1 (← bin .or (← k 0x80) (← bin .and (← bin .lshr x (← k 12)) (← k 63)))
                st .w8 d 2 (← bin .or (← k 0x80) (← bin .and (← bin .lshr x (← k 6)) (← k 63)))
                st .w8 d 3 (← bin .or (← k 0x80) (← bin .and x (← k 63)))
                bin .add d (← k 4))))
        pure (nxt, d')
    st .w8 dEnd 0 (← k 0)
    callV "lean_dec_ref_cold" #[cs]
    retV s
]

/-- Optional 63-bit tagged small-Nat fallbacks + `rt_nat_to_size` for freestanding targets
    that do not link GMP or `Mini/Number`. -/
private def smallNatFallbackFuncs : Array Func := #[
  mkFunc "rt_nat_to_size" 1 true fun p => do retV (← emitUnbox p[0]!),
  mkFunc "lean_big_usize_to_nat" 1 true fun p => do
    retV (← emitBox (← bin .and p[0]! (← k 0x7FFFFFFFFFFFFFFF))),
  mkFunc "lean_big_uint64_to_nat" 1 true fun p => do
    retV (← emitBox (← bin .and p[0]! (← k 0x7FFFFFFFFFFFFFFF))),
  mkFunc "lean_big_size_t_to_int" 1 true fun p => do retV (← emitBox p[0]!),
  mkFunc "lean_uint8_of_big_nat"  1 true fun p => do retV (← un (.trunc .w8)  (← emitUnbox p[0]!)),
  mkFunc "lean_uint16_of_big_nat" 1 true fun p => do retV (← un (.trunc .w16) (← emitUnbox p[0]!)),
  mkFunc "lean_uint32_of_big_nat" 1 true fun p => do retV (← un (.trunc .w32) (← emitUnbox p[0]!)),
  mkFunc "lean_uint64_of_big_nat" 1 true fun p => do retV (← emitUnbox p[0]!),
  mkFunc "lean_usize_of_big_nat"  1 true fun p => do retV (← emitUnbox p[0]!),
  mkFunc "lean_nat_big_succ" 1 true fun p => do
    retV (← emitBox (← bin .add (← emitUnbox p[0]!) (← k 1))),
  mkBigNatBinFn "lean_nat_big_add" .add,
  mkFunc "lean_nat_big_sub" 2 true fun p => do
    let x ← emitUnbox p[0]!; let y ← emitUnbox p[1]!
    retV (← emitBox (← sel (← bin .ugt x y) (← bin .sub x y) (← k 0))),
  mkBigNatBinFn "lean_nat_big_mul" .mul,
  mkFunc "lean_nat_overflow_mul" 2 true fun p => do
    let prod ← bin .mul p[0]! p[1]!
    retV (← emitBox (← bin .and prod (← k 0x7FFFFFFFFFFFFFFF))),
  mkFunc "lean_nat_big_div" 2 true fun p => do
    let x ← emitUnbox p[0]!; let y ← emitUnbox p[1]!
    retV (← emitBox (← ifElse (← bin .eq y (← k 0)) (k 0) (bin .udiv x y))),
  mkFunc "lean_nat_big_mod" 2 true fun p => do
    let x ← emitUnbox p[0]!; let y ← emitUnbox p[1]!
    retV (← emitBox (← ifElse (← bin .eq y (← k 0)) (pure x) (bin .urem x y))),
  mkBigNatBinFn "lean_nat_big_land" .and,
  mkBigNatBinFn "lean_nat_big_lor"  .or,
  mkBigNatBinFn "lean_nat_big_xor"  .xor,
  mkFunc "lean_nat_big_shiftl" 2 true fun p => do
    let x ← emitUnbox p[0]!; let s ← emitUnbox p[1]!
    let r ← ifElse (← bin .uge s (← k 63)) (k 0) do
      bin .and (← bin .shl x s) (← k 0x7FFFFFFFFFFFFFFF)
    retV (← emitBox r),
  mkFunc "lean_nat_big_shiftr" 2 true fun p => do
    let x ← emitUnbox p[0]!; let s ← emitUnbox p[1]!
    retV (← emitBox (← ifElse (← bin .uge s (← k 63)) (k 0) (bin .lshr x s))),
  mkBigNatCmpFn "lean_nat_big_eq" .eq,
  mkBigNatCmpFn "lean_nat_big_lt" .ult,
  mkBigNatCmpFn "lean_nat_big_le" .ule
]

/-- Optional standard ISO-C `malloc`/`free` allocator backing `rt_malloc`/`rt_free`
    for hosted environments (`--allocator libc`). -/
private def libcAllocFuncs : Array Func := #[
  mkFunc "rt_malloc" 1 true fun p => do
    let sz0 := p[0]!
    let sz ← sel (← bin .eq sz0 (← k 0)) (← k 8) sz0
    let ptr ← callR "malloc" #[sz]
    ifDo (← bin .eq ptr (← k 0)) do
      callV "lean_internal_panic_out_of_memory" #[]
      push (.trap "oom")
    retV ptr,

  mkFunc "rt_free" 1 true fun p => do
    let o := p[0]!
    ifDo (← bin .ne o (← k 0)) do
      ifDo (← emitIsPtr o) do callV "free" #[o]
    retNone
]

/-- Build the target-independent native `MiniRt` `LowIR.Module` (`apply` + `object`, plus
    optional 63-bit tagged small-Nat fallbacks when `smallNat := true`, standard libc
    `rt_malloc`/`rt_free` when `libcAlloc := true`, and optional symbol exclusions when
    a hosted runtime overrides specific functions such as MT `ST.Ref` / `Thunk` / `mark_persistent`). -/
def miniRtModule (smallNat : Bool := false) (libcAlloc : Bool := false)
    (exclude : Array String := #[]) : LowIR.Module :=
  let base :=
    miniApplyFuncs ++ miniObjectFuncs ++
    (if smallNat then smallNatFallbackFuncs else #[]) ++
    (if libcAlloc then libcAllocFuncs else #[])
  let funcs := if exclude.isEmpty then base else base.filter fun f => !exclude.contains f.symbol
  { name := "LeanSilicon.MiniRt", globals := #[], funcs }

/-- Emit generic `__wrap_<name>(builtin) { return runtime_<name>(builtin); }` thunks natively
    for linker `--wrap=<name>` runtime initialization forwarding. -/
def wrapThunksModule (names : List String) : LowIR.Module :=
  let funcs := names.toArray.map fun nm =>
    mkFunc ("__wrap_" ++ nm) 1 true fun p => do
      retV (← callR ("runtime_" ++ nm) #[p[0]!])
  { name := "LeanSilicon.WrapThunks", globals := #[], funcs }

end LeanSilicon.Runtime.MiniRt
