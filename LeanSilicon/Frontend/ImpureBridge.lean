/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import LeanSilicon.LowIR.AST
import LeanSilicon.Frontend.LeanCompat
import LeanSilicon.ObjC.Metadata

/-!
  AGPL-3.0-or-later direct lowering from Lean 4's `LCNF.Decl .impure` (both unboxed scalar /
  `@[secret]` kernels and general boxed Lean code: heap/stack ctors, closures, RC, FBIP
  `reset`/`reuse`, `Nat`, `String`, `Array`, `ByteArray`, `IO`, `SimpleGroundExpr`, closed
  terms, and module initializers) into `LeanSilicon.LowIR`. Requires zero patches to `lean4`.
-/

namespace LeanSilicon.Frontend.ImpureBridge

open Lean
open Lean.Compiler
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open LeanSilicon.LowIR

private structure LowerState where
  env : Environment
  selfName : Name
  selfLoopBlock? : Option BlockId := none
  fnSecret : Bool
  wipeHook? : Option String := none
  nextVReg : VReg := 0
  nextBlock : BlockId := 1
  nextSlot : Nat := 0
  /-- Current active basic block being built. -/
  curBlock : BlockId := 0
  curParams : Array VReg := #[]
  curInstrs : Array Instr := #[]
  /-- Map Lean `FVarId` -> `LowIR.VReg`. -/
  fvarMap : Array (FVarId × VReg) := #[]
  /-- Map Lean `FVarId` -> `ImpureType` `Expr`. -/
  fvarTypeMap : Array (FVarId × Expr) := #[]
  /-- Map `FVarId` -> compile-time string literal (for `__ls_cstr` / `__ls_sym_addr`). -/
  constStrMap : Array (FVarId × String) := #[]
  /-- Map `FVarId` -> compile-time `UInt64` literal (for `__ls_alloca` / `__ls_mem_zero` / offsets). -/
  constU64Map : Array (FVarId × UInt64) := #[]
  /-- Lazy `SimpleGroundExpr.string` bindings: materialized at use site only if consumed outside `__ls_cstr`/`__ls_sym_addr`. -/
  lazyGroundStrMap : Array (FVarId × Name) := #[]
  /-- Lazy `.lit (.str s)` bindings: materialized at use site only if consumed outside `__ls_cstr`/`__ls_sym_addr`. -/
  lazyLitStrMap : Array (FVarId × String) := #[]
  /-- Map `FVarId` of stack-allocated constructors -> `(slotId, info, totalBytes, isSecret)`. -/
  stackCtorMap : Array (FVarId × Nat × CtorInfo × Nat × Bool) := #[]
  /-- Stack-allocated secret constructors already explicitly wiped via `.dec`/`.del`. -/
  wipedStackFVars : Array FVarId := #[]
  /-- Heap `@[secret]` constructor wipe metadata (`LeanCompat.collectSecretWipeMapCompat`). -/
  secretWipeMap : Std.HashMap FVarId LeanCompat.SecretWipeInfoCompat := {}
  /-- `FVarId`s proven public in a `@[secret]` function (seeded from `@pub` params & constants). -/
  pubFVars : Array FVarId := #[]
  /-- Whether static `@*` uniqueness fast paths are enabled for this declaration. -/
  trackUnique : Bool := false
  /-- `FVarId`s that appear in `.inc` or aliasing/sharing operations and must NOT use unique fast paths. -/
  nonUniqueFVars : FVarIdSet := {}
  /-- `FVarId`s statically proven unique (`@*`) and never `inc`'d/shared in this function. -/
  uniqueFVars : Array FVarId := #[]
  /-- Map join point `FVarId` -> `(blockId, declParams, paramVRegs)`. -/
  jpMap : Array (FVarId × BlockId × Array (Param .impure) × Array VReg) := #[]
  /-- Active callee unboxed-return lowering plan when emitting `<sym>___unbox`. -/
  unboxCalleePlan? : Option LeanCompat.CalleeUnboxPlanCompat := none
  /-- Caller call sites lowered directly to `<callee>___unbox`. -/
  unboxByCallId : Std.HashMap FVarId LeanCompat.CallerUnboxCallCompat := {}
  /-- Virtual `FVarId`s (`callLetId` and intermediate `oproj`s) whose defs & RC ops are elided. -/
  unboxVirtVars : FVarIdSet := {}
  /-- Leaf-reading `LetDecl.fvarId`s (`unbox`, `sproj`, `uproj`) mapped to `(callLetId, leafIdx)`. -/
  unboxLeafReads : Std.HashMap FVarId (FVarId × Nat) := {}
  /-- `isShared` let vars and `jp` params statically folded to `Bool.true` (`1`, never reuse). -/
  unboxKnownShared : FVarIdSet := {}
  /-- Dead `resetjp` token params receiving `.erased` on all reachable paths (elide `del`). -/
  unboxKnownErased : FVarIdSet := {}
  /-- Virtual `.optionShape` vars mapped to `(callLetId, tagLeafIdx)` for `cases` tag inspection. -/
  unboxOptionTags : Std.HashMap FVarId (FVarId × Nat) := {}
  stackSlots : Array StackSlot := #[]
  blocks : Array Block := #[]

private abbrev LowerM := ExceptT String (StateT LowerState CoreM)

private local instance (priority := high) : MonadExcept String LowerM where
  throw e := throwThe String e
  tryCatch x h := tryCatchThe String x h

private def freshVReg : LowerM VReg := do
  let st ← get
  set { st with nextVReg := st.nextVReg + 1 }
  return st.nextVReg

private def freshBlockId : LowerM BlockId := do
  let st ← get
  set { st with nextBlock := st.nextBlock + 1 }
  return st.nextBlock

private def allocStackSlot (sizeBytes : Nat) (align : Nat := 8) (secret : Bool := false) : LowerM Nat := do
  let st ← get
  let id := st.nextSlot
  set { st with
    nextSlot := id + 1
    stackSlots := st.stackSlots.push { id, sizeBytes, align, secret }
  }
  return id

private def pushInstr (i : Instr) : LowerM Unit :=
  modify fun st => { st with curInstrs := st.curInstrs.push i }

private def emitConst (val : UInt64) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.const v val)
  return v

private def emitBin (op : BinOp) (l r : VReg) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.bin v op l r)
  return v

private def emitUn (op : UnOp) (s : VReg) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.un v op s)
  return v

private def emitLoad (w : Width) (addr : VReg) (off : Int32 := 0) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.load v w addr off)
  return v

private def emitFConst (bits : UInt64) (isF32 : Bool := false) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.fconst v bits isF32)
  return v

private def emitCallTyped (sym : String) (args : Array VReg)
    (argTys : Array ValTy) (retTy : ValTy) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.call (some v) sym args argTys retTy)
  return v

private def emitCall (sym : String) (args : Array VReg) : LowerM VReg := do
  let v ← freshVReg
  pushInstr (.call (some v) sym args)
  return v

/-- Emit a call whose ABI return type is narrower than 64 bits (`bool`/`uint8_t`/`uint16_t`/`uint32_t`),
    explicitly zero-extending from `w` because SysV AMD64 and AAPCS64 leave upper bits undefined. -/
private def emitCallNarrow (sym : String) (args : Array VReg) (w : Width) : LowerM VReg := do
  if w.isFloat then
    emitCallTyped sym args #[] (if w == .f32 then .f32 else .f64)
  else
    let raw ← emitCall sym args
    if w == .w64 then pure raw else emitUn (.zext w) raw

private def finishBlock (term : LowIR.Term) : LowerM Unit :=
  modify fun st => {
    st with
    blocks := st.blocks.push { id := st.curBlock, params := st.curParams, instrs := st.curInstrs, term }
    curInstrs := #[]
    curParams := #[]
  }

private def startBlock (id : BlockId) (params : Array VReg := #[]) : LowerM Unit :=
  modify fun st => { st with curBlock := id, curParams := params, curInstrs := #[] }

/-- Emit an inline `if cond != 0 then bodyM` CFG diamond, continuing in the merge block. -/
private def emitIfDo (cond : VReg) (publicCond : Bool) (bodyM : LowerM Unit) : LowerM Unit := do
  let thenBid ← freshBlockId
  let doneBid ← freshBlockId
  finishBlock (.br cond thenBid #[] doneBid #[] publicCond)
  startBlock thenBid
  bodyM
  finishBlock (.jmp doneBid #[])
  startBlock doneBid

/-- Emit an inline `if cond != 0 then thenM else elseM` expression producing a block-arg `VReg`. -/
private def emitIfThenElse (cond : VReg) (publicCond : Bool)
    (thenM : LowerM VReg) (elseM : LowerM VReg) : LowerM VReg := do
  let thenBid ← freshBlockId
  let elseBid ← freshBlockId
  let joinBid ← freshBlockId
  let resReg ← freshVReg
  finishBlock (.br cond thenBid #[] elseBid #[] publicCond)
  startBlock thenBid
  let tv ← thenM
  finishBlock (.jmp joinBid #[tv])
  startBlock elseBid
  let ev ← elseM
  finishBlock (.jmp joinBid #[ev])
  startBlock joinBid #[resReg]
  return resReg

private def bindFVar (fv : FVarId) (v : VReg) (ty : Expr) : LowerM Unit :=
  modify fun st => {
    st with
    fvarMap := st.fvarMap.push (fv, v)
    fvarTypeMap := st.fvarTypeMap.push (fv, ty)
  }

private def lookupFVar (fv : FVarId) : LowerM VReg := do
  let st ← get
  match st.fvarMap.reverse.find? (·.1 == fv) with
  | some (_, v) => return v
  | none =>
    match st.lazyGroundStrMap.reverse.find? (·.1 == fv) with
    | some (_, fn) =>
      let sym := LeanCompat.symbolNameOf st.env fn
      let ptrAddr ← freshVReg
      let dst ← freshVReg
      pushInstr (.globalAddr ptrAddr sym)
      pushInstr (.load dst .w64 ptrAddr 0)
      return dst
    | none =>
      match st.lazyLitStrMap.reverse.find? (·.1 == fv) with
      | some (_, s) =>
        let sPtr ← freshVReg
        let dst ← freshVReg
        pushInstr (.strAddr sPtr s)
        let byteLen ← emitConst (UInt64.ofNat s.utf8ByteSize)
        let charLen ← emitConst (UInt64.ofNat s.length)
        pushInstr (.call (some dst) "lean_mk_string_unchecked" #[sPtr, byteLen, charLen])
        return dst
      | none => throw s!"unbound FVarId {fv.name}"

private def isUnmaterializedLazyStr (fv : FVarId) : LowerM Bool := do
  let st ← get
  if st.fvarMap.any (·.1 == fv) then return false
  return st.lazyLitStrMap.any (·.1 == fv) || st.lazyGroundStrMap.any (·.1 == fv)

private def lookupConstStr? (fv : FVarId) : LowerM (Option String) := do
  let st ← get
  return (st.constStrMap.reverse.find? (·.1 == fv)).map (·.2)

private def lookupConstU64? (fv : FVarId) : LowerM (Option UInt64) := do
  let st ← get
  return (st.constU64Map.reverse.find? (·.1 == fv)).map (·.2)

private def lookupFVarType (fv : FVarId) : LowerM Expr := do
  let st ← get
  match st.fvarTypeMap.reverse.find? (·.1 == fv) with
  | some (_, ty) => return ty
  | none => return ImpureType.tobject

private def lookupStackCtor? (fv : FVarId) : LowerM (Option (Nat × CtorInfo × Nat × Bool)) := do
  let st ← get
  return (st.stackCtorMap.reverse.find? (·.1 == fv)).map (·.2)

private def isUniqueFVar (fv : FVarId) : LowerM Bool := do
  let st ← get
  return st.trackUnique && st.uniqueFVars.contains fv && !st.nonUniqueFVars.contains fv

private def argIsUnique (a : Arg .impure) : LowerM Bool := do
  match a with
  | .fvar fv => isUniqueFVar fv
  | _ => return false

private def lookupJp (fv : FVarId) : LowerM (BlockId × Array (Param .impure) × Array VReg) := do
  let st ← get
  match st.jpMap.reverse.find? (·.1 == fv) with
  | some (_, bid, declPs, ps) => return (bid, declPs, ps)
  | none => throw s!"unbound join point {fv.name}"

private def argToVReg (a : Arg .impure) : LowerM VReg := do
  match a with
  | .fvar fv => lookupFVar fv
  | .erased | .type .. =>
    -- Matches `EmitC.lean`: `.erased` is `lean_box(0) = 1` (valid tagged scalar for RC/proj).
    emitConst 1

private def valTyOfImpureType (e : Expr) : ValTy :=
  if e == ImpureType.float || e == .const `Float [] then .f64
  else if e == ImpureType.float32 || e == .const `Float32 [] then .f32
  else .int

private def widthOfImpureType (e : Expr) : Width :=
  if e == ImpureType.float || e == .const `Float [] then .f64
  else if e == ImpureType.float32 || e == .const `Float32 [] then .f32
  else if e == ImpureType.uint8 || e == .const `UInt8 [] || e == .const `Bool [] then .w8
  else if e == ImpureType.uint16 || e == .const `UInt16 [] then .w16
  else if e == ImpureType.uint32 || e == .const `UInt32 [] then .w32
  else .w64

private def isHeapBoxedScalarType (e : Expr) : Bool :=
  e == ImpureType.uint64 || e == ImpureType.usize ||
  e == ImpureType.float || e == ImpureType.float32 ||
  e == .const `UInt64 [] || e == .const `USize [] ||
  e == .const `Float [] || e == .const `Float32 []

/-! ## `UnboxScalars` (`_lean_ur_*`) C99 Struct Layout & Pack/Unpack Helpers -/

private structure UnboxStructLayout where
  widths : Array Width
  offsets : Array Int32
  totalSize : Nat
  slotSize : Nat
  retValTy : ValTy

private def widthOfUnboxScalarTy : LeanCompat.UnboxScalarTyCompat → Width
  | .uint8   => .w8
  | .uint16  => .w16
  | .uint32  => .w32
  | .uint64  => .w64
  | .usize   => .w64
  | .float   => .f64
  | .float32 => .f32

private def isHeapBoxedUnboxScalar : LeanCompat.UnboxScalarTyCompat → Bool
  | .uint64 | .usize | .float | .float32 => true
  | .uint8  | .uint16 | .uint32 => false

private def alignUpNat (n a : Nat) : Nat :=
  if a <= 1 then n else ((n + a - 1) / a) * a

private def computeUnboxStructLayout (shape : LeanCompat.UnboxReturnShapeCompat) : UnboxStructLayout := Id.run do
  let leaves := shape.flatten
  let mut widths : Array Width := Array.mkEmpty leaves.size
  let mut natOffs : Array Nat := Array.mkEmpty leaves.size
  let mut offsets : Array Int32 := Array.mkEmpty leaves.size
  let mut cursor : Nat := 0
  let mut maxAlign : Nat := 1
  for ty in leaves do
    let w := widthOfUnboxScalarTy ty
    let sz := w.bytes
    let off := alignUpNat cursor sz
    widths := widths.push w
    natOffs := natOffs.push off
    offsets := offsets.push (Int32.ofInt (Int.ofNat off))
    cursor := off + sz
    maxAlign := max maxAlign sz
  let totalSize := alignUpNat cursor maxAlign
  let slotSize := alignUpNat (max totalSize 16) 8
  let (hfaKind, hfaCount) : UInt8 × Nat :=
    if 1 <= leaves.size && leaves.size <= 4 then
      if leaves.all (· == .float) then (2, leaves.size)
      else if leaves.all (· == .float32) then (1, leaves.size)
      else (0, 0)
    else (0, 0)
  let mut eb0HasField := false
  let mut eb0AllFp := true
  let mut eb1HasField := false
  let mut eb1AllFp := true
  for h : i in 0...leaves.size do
    let off := natOffs[i]!
    let isFp := leaves[i].isFloat
    if off < 8 then
      eb0HasField := true
      if !isFp then eb0AllFp := false
    else if off < 16 then
      eb1HasField := true
      if !isFp then eb1AllFp := false
  let eb0Sse := eb0HasField && eb0AllFp
  let eb1Sse := eb1HasField && eb1AllFp
  return {
    widths
    offsets
    totalSize
    slotSize
    retValTy := .cStructRet totalSize hfaKind hfaCount eb0Sse eb1Sse
  }

private partial def exprMentionsSecretType (env : Environment) : Expr → Bool
  | .const c _ =>
    match env.find? c with
    | some (.inductInfo iv) => iv.ctors.any (LeanCompat.isSecretCtor env)
    | _ => LeanCompat.isSecretCtor env c
  | .app f a => exprMentionsSecretType env f || exprMentionsSecretType env a
  | .forallE _ d b _ | .lam _ d b _ => exprMentionsSecretType env d || exprMentionsSecretType env b
  | .letE _ t v b _ =>
    exprMentionsSecretType env t || exprMentionsSecretType env v || exprMentionsSecretType env b
  | .mdata _ e | .proj _ _ e => exprMentionsSecretType env e
  | _ => false

private def declReturnsSecretType (env : Environment) (declName : Name) : Bool :=
  let baseName :=
    match declName with
    | .str p "_redArg" => p
    | _ => declName
  let checkOne (n : Name) : Bool :=
    match env.find? n with
    | some ci => exprMentionsSecretType env ci.type.getForallBody
    | none => false
  checkOne declName || (baseName != declName && checkOne baseName)

private def isSafeUnboxCallee (env : Environment) (calleeName : Name) : Bool :=
  !isBoxedName calleeName &&
  !LeanCompat.isSecretDecl env calleeName &&
  !LeanCompat.isSecretFnForManifest env calleeName &&
  (LeanCompat.getSecretScrubBytes? env calleeName).isNone &&
  !declReturnsSecretType env calleeName

private def canDeclUseUnboxScalars (env : Environment) (opts : Options)
    (decl : Decl .impure) : Bool :=
  LeanCompat.isUnboxScalarsEnabled opts &&
  isSafeUnboxCallee env decl.name

private def splitBoolCasesImpure (cs : Cases .impure) : Option (Code .impure × Code .impure) :=
  if h : cs.alts.size = 2 then
    match cs.alts[0], cs.alts[1] with
    | .ctorAlt info0 c0 _, .ctorAlt info1 c1 _ =>
      if info0.cidx == 0 && info1.cidx == 1 then some (c0, c1)
      else if info0.cidx == 1 && info1.cidx == 0 then some (c1, c0)
      else none
    | .ctorAlt info0 c0 _, .default c1 =>
      if info0.cidx == 0 then some (c0, c1)
      else if info0.cidx == 1 then some (c1, c0)
      else none
    | .default c0, .ctorAlt info1 c1 _ =>
      if info1.cidx == 0 then some (c1, c0)
      else if info1.cidx == 1 then some (c0, c1)
      else none
    | _, _ => none
  else
    none

/-! ## Lean Runtime Inline Helpers (Exact `lean.h` 64-bit ABI) -/

/-- `lean_is_scalar(o) := (o & 1) != 0` (returns 0 or 1). -/
private def emitIsScalar (o : VReg) : LowerM VReg := do
  let one ← emitConst 1
  emitBin .and o one

/-- `lean_box(n) := (n << 1) | 1`. -/
private def emitBoxTagged (n : VReg) : LowerM VReg := do
  let one ← emitConst 1
  let sh ← emitBin .shl n one
  emitBin .or sh one

/-- `lean_unbox(o) := o >>> 1`. -/
private def emitUnboxTagged (o : VReg) : LowerM VReg := do
  let one ← emitConst 1
  emitBin .lshr o one

/-- `lean_usize_to_nat(n)`: fast tagged box if `n <= LEAN_MAX_SMALL_NAT`, else `lean_big_usize_to_nat`. -/
private def emitUsizeToNat (n : VReg) (coldSym : String := "lean_big_usize_to_nat") : LowerM VReg := do
  let maxSmall ← emitConst 0x7FFFFFFFFFFFFFFF
  let isSmall ← emitBin .ule n maxSmall
  emitIfThenElse isSmall true
    (emitBoxTagged n)
    (emitCall coldSym #[n])

/-- `lean_obj_tag(o)`: if scalar then `o >>> 1` else `load .w8 o 7`. -/
private def emitObjTag (o : VReg) (ty : Expr) : LowerM VReg := do
  if ty == ImpureType.object then
    emitLoad .w8 o 7
  else if ty == ImpureType.tagged then
    emitUnboxTagged o
  else
    let isScal ← emitIsScalar o
    emitIfThenElse isScal true
      (emitUnboxTagged o)
      (emitLoad .w8 o 7)

/-- Allocate a heap `lean_ctor_object` via `lean_alloc_object` and initialize its ST header
    (`m_rc = 1`, `m_other = numObjs`, `m_tag = cidx`; preserves `m_cs_sz`). -/
private def emitAllocHeapCtor (cidx numObjs scalarBytes : Nat) : LowerM VReg := do
  let totalBytes := 8 + 8 * numObjs + scalarBytes
  let szReg ← emitConst (UInt64.ofNat totalBytes)
  let obj ← emitCall "lean_alloc_object" #[szReg]
  let one ← emitConst 1
  pushInstr (.store .w32 obj 0 one)
  let oth ← emitConst (UInt64.ofNat numObjs)
  pushInstr (.store .w8 obj 6 oth)
  let tag ← emitConst (UInt64.ofNat cidx)
  pushInstr (.store .w8 obj 7 tag)
  return obj

/-- Emit `lean_inc` / `lean_inc_ref` / `lean_inc_n` / `lean_inc_ref_n` matching `lean.h` lines 730–765. -/
private def emitInc (o : VReg) (n : Nat) (check : Bool) : LowerM Unit := do
  let doPtr : LowerM Unit := do
    if n > 0x10000 then
      let nReg ← emitConst (UInt64.ofNat n)
      pushInstr (.call none "lean_inc_ref_huge_n" #[o, nReg])
    else
      let rc32 ← emitLoad .w32 o 0
      let rc ← emitUn (.sext .w32) rc32
      let zeroV ← emitConst 0
      let isSt ← emitBin .sgt rc zeroV
      let stBid ← freshBlockId
      let mtChkBid ← freshBlockId
      let mtBid ← freshBlockId
      let doneBid ← freshBlockId
      finishBlock (.br isSt stBid #[] mtChkBid #[] true)
      startBlock stBid
      let nReg ← emitConst (UInt64.ofNat n)
      let rcNew ← emitBin .add rc32 nReg
      pushInstr (.store .w32 o 0 rcNew)
      finishBlock (.jmp doneBid #[])
      startBlock mtChkBid
      -- `LEAN_RC_STICKY = INT_MIN + 0x10000000 = 0x90000000` (unsigned 32-bit comparison)
      let sticky ← emitConst 0x90000000
      let isUnstuckMt ← emitBin .ugt rc32 sticky
      finishBlock (.br isUnstuckMt mtBid #[] doneBid #[] true)
      startBlock mtBid
      let nReg2 ← emitConst (UInt64.ofNat n)
      pushInstr (.atomicSub32 o nReg2)
      finishBlock (.jmp doneBid #[])
      startBlock doneBid
  if check then
    let isScal ← emitIsScalar o
    let zeroV ← emitConst 0
    let isPtr ← emitBin .eq isScal zeroV
    emitIfDo isPtr true doPtr
  else
    doPtr

/-- Emit `lean_dec` / `lean_dec_ref` matching `lean.h` lines 757–766. -/
private def emitDec (o : VReg) (check : Bool) : LowerM Unit := do
  let doPtr : LowerM Unit := do
    let rc32 ← emitLoad .w32 o 0
    let rc ← emitUn (.sext .w32) rc32
    let one ← emitConst 1
    let gt1 ← emitBin .sgt rc one
    let fastBid ← freshBlockId
    let slowChkBid ← freshBlockId
    let coldBid ← freshBlockId
    let doneBid ← freshBlockId
    finishBlock (.br gt1 fastBid #[] slowChkBid #[] true)
    startBlock fastBid
    let one2 ← emitConst 1
    let rcNew ← emitBin .sub rc32 one2
    pushInstr (.store .w32 o 0 rcNew)
    finishBlock (.jmp doneBid #[])
    startBlock slowChkBid
    let zeroV ← emitConst 0
    let nz ← emitBin .ne rc32 zeroV
    finishBlock (.br nz coldBid #[] doneBid #[] true)
    startBlock coldBid
    pushInstr (.call none "lean_dec_ref_cold" #[o])
    finishBlock (.jmp doneBid #[])
    startBlock doneBid
  if check then
    let isScal ← emitIsScalar o
    let zeroV ← emitConst 0
    let isPtr ← emitBin .eq isScal zeroV
    emitIfDo isPtr true doPtr
  else
    doPtr

/-- Emit `lean_del_object(o)`: free if pointer (`!lean_is_scalar(o)`). -/
private def emitDel (o : VReg) : LowerM Unit := do
  let isScal ← emitIsScalar o
  let zeroV ← emitConst 0
  let isPtr ← emitBin .eq isScal zeroV
  emitIfDo isPtr true do
    pushInstr (.call none "lean_free_object" #[o])

/-- Pack an unboxed C struct at `structPtr` (`layout`) into a boxed `lean_object*` matching `shape`
    (used ONLY inside thin exported `<sym>` ABI wrappers). -/
private partial def emitUnboxPackAlloc (layout : UnboxStructLayout)
    (sub : LeanCompat.UnboxReturnShapeCompat) (structPtr : VReg) (leafIdx : Nat) :
    LowerM (VReg × Nat) := do
  match sub with
  | .unitVal =>
    return (← emitConst 1, leafIdx)
  | .boxedScalar ty =>
    let w := layout.widths[leafIdx]!
    let off := layout.offsets[leafIdx]!
    let val ← emitLoad w structPtr off
    if isHeapBoxedUnboxScalar ty then
      let scalarSz := if w == .f32 then 4 else 8
      let obj ← emitAllocHeapCtor 0 0 scalarSz
      pushInstr (.store w obj 8 val)
      return (obj, leafIdx + 1)
    else
      let boxed ← emitBoxTagged val
      return (boxed, leafIdx + 1)
  | .scalarCtor cidx numUsize ssize slots =>
    let obj ← emitAllocHeapCtor cidx 0 (8 * numUsize + ssize)
    let mut k := leafIdx
    for slot in slots do
      let w := layout.widths[k]!
      let val ← emitLoad w structPtr layout.offsets[k]!
      let dstOff : Nat :=
        if slot.isUsize then 8 + 8 * slot.wordIdx
        else 8 + 8 * slot.wordIdx + slot.byteOffset
      pushInstr (.store (if slot.isUsize then .w64 else w) obj (Int32.ofInt (Int.ofNat dstOff)) val)
      k := k + 1
    return (obj, k)
  | .objCtor cidx fields =>
    let mut k := leafIdx
    let mut children : Array VReg := Array.mkEmpty fields.size
    for f in fields do
      let (ch, k') ← emitUnboxPackAlloc layout f structPtr k
      children := children.push ch
      k := k'
    let obj ← emitAllocHeapCtor cidx fields.size 0
    for h : i in 0...children.size do
      pushInstr (.store .w64 obj (Int32.ofInt (Int.ofNat (8 + 8 * i))) children[i])
    return (obj, k)
  | .mixedCtor cidx fields numUsize ssize slots =>
    let mut k := leafIdx
    let mut children : Array VReg := Array.mkEmpty fields.size
    for f in fields do
      let (ch, k') ← emitUnboxPackAlloc layout f structPtr k
      children := children.push ch
      k := k'
    let obj ← emitAllocHeapCtor cidx fields.size (8 * numUsize + ssize)
    for h : i in 0...children.size do
      pushInstr (.store .w64 obj (Int32.ofInt (Int.ofNat (8 + 8 * i))) children[i])
    for slot in slots do
      let w := layout.widths[k]!
      let val ← emitLoad w structPtr layout.offsets[k]!
      let dstOff : Nat :=
        if slot.isUsize then 8 + 8 * slot.wordIdx
        else 8 + 8 * slot.wordIdx + slot.byteOffset
      pushInstr (.store (if slot.isUsize then .w64 else w) obj (Int32.ofInt (Int.ofNat dstOff)) val)
      k := k + 1
    return (obj, k)
  | .optionShape inner =>
    let tag ← emitLoad .w8 structPtr layout.offsets[leafIdx]!
    let zeroV ← emitConst 0
    let isSome ← emitBin .ne tag zeroV
    let res ← emitIfThenElse isSome true
      (do
        let (innerObj, _) ← emitUnboxPackAlloc layout inner structPtr (leafIdx + 1)
        let optObj ← emitAllocHeapCtor 1 1 0
        pushInstr (.store .w64 optObj 8 innerObj)
        return optObj)
      (emitConst 1)
    return (res, leafIdx + 1 + inner.leafCount)

/-- Zero-allocation unpack of an owned/borrowed `lean_object*` `srcObj` of known `sub` into
    consecutive fields of `dstStructPtr` starting at `leafIdx`. -/
private partial def emitUnboxUnpackObj (layout : UnboxStructLayout)
    (sub : LeanCompat.UnboxReturnShapeCompat) (srcObj dstStructPtr : VReg)
    (leafIdx : Nat) (owned : Bool) : LowerM Nat := do
  match sub with
  | .unitVal =>
    return leafIdx
  | .boxedScalar ty =>
    let w := layout.widths[leafIdx]!
    let dstOff := layout.offsets[leafIdx]!
    if isHeapBoxedUnboxScalar ty then
      let val ← emitLoad w srcObj 8
      pushInstr (.store w dstStructPtr dstOff val)
      if owned then emitDec srcObj false
    else
      let unb ← emitUnboxTagged srcObj
      pushInstr (.store w dstStructPtr dstOff unb)
    return leafIdx + 1
  | .scalarCtor _ _ _ slots =>
    let mut k := leafIdx
    for slot in slots do
      let w := layout.widths[k]!
      let srcOff : Nat :=
        if slot.isUsize then 8 + 8 * slot.wordIdx
        else 8 + 8 * slot.wordIdx + slot.byteOffset
      let val ← emitLoad (if slot.isUsize then .w64 else w) srcObj (Int32.ofInt (Int.ofNat srcOff))
      pushInstr (.store w dstStructPtr layout.offsets[k]! val)
      k := k + 1
    if owned then emitDec srcObj false
    return k
  | .objCtor _ fields =>
    let mut k := leafIdx
    for h : i in 0...fields.size do
      let cv ← emitLoad .w64 srcObj (Int32.ofInt (Int.ofNat (8 + 8 * i)))
      k ← emitUnboxUnpackObj layout fields[i] cv dstStructPtr k false
    if owned then emitDec srcObj false
    return k
  | .mixedCtor _ fields _ _ slots =>
    let mut k := leafIdx
    for h : i in 0...fields.size do
      let cv ← emitLoad .w64 srcObj (Int32.ofInt (Int.ofNat (8 + 8 * i)))
      k ← emitUnboxUnpackObj layout fields[i] cv dstStructPtr k false
    for slot in slots do
      let w := layout.widths[k]!
      let srcOff : Nat :=
        if slot.isUsize then 8 + 8 * slot.wordIdx
        else 8 + 8 * slot.wordIdx + slot.byteOffset
      let val ← emitLoad (if slot.isUsize then .w64 else w) srcObj (Int32.ofInt (Int.ofNat srcOff))
      pushInstr (.store w dstStructPtr layout.offsets[k]! val)
      k := k + 1
    if owned then emitDec srcObj false
    return k
  | .optionShape inner =>
    let tag ← emitObjTag srcObj ImpureType.tobject
    let zeroV ← emitConst 0
    let isSome ← emitBin .ne tag zeroV
    let someBid ← freshBlockId
    let noneBid ← freshBlockId
    let doneBid ← freshBlockId
    finishBlock (.br isSome someBid #[] noneBid #[] true)
    startBlock noneBid
    let z8 ← emitConst 0
    pushInstr (.store .w8 dstStructPtr layout.offsets[leafIdx]! z8)
    let innerTys := inner.flatten
    for h : i in 0...innerTys.size do
      let iw := layout.widths[leafIdx + 1 + i]!
      let ioff := layout.offsets[leafIdx + 1 + i]!
      let zv ← if iw == .f64 then emitFConst 0 false else if iw == .f32 then emitFConst 0 true else emitConst 0
      pushInstr (.store iw dstStructPtr ioff zv)
    finishBlock (.jmp doneBid #[])
    startBlock someBid
    let one8 ← emitConst 1
    pushInstr (.store .w8 dstStructPtr layout.offsets[leafIdx]! one8)
    let cv ← emitLoad .w64 srcObj 8
    let _ ← emitUnboxUnpackObj layout inner cv dstStructPtr (leafIdx + 1) false
    if owned then emitDec srcObj false
    finishBlock (.jmp doneBid #[])
    startBlock doneBid
    return leafIdx + 1 + inner.leafCount

/-- Populate all leaves of `dstStructPtr` from `vals`. -/
private def emitAssignUnboxLeaves (layout : UnboxStructLayout) (dstStructPtr : VReg)
    (vals : Array LeanCompat.UnboxLeafExprCompat) : LowerM Unit := do
  if layout.totalSize <= 16 then
    let z ← emitConst 0
    pushInstr (.store .w64 dstStructPtr 0 z)
    if layout.totalSize > 8 then
      pushInstr (.store .w64 dstStructPtr 8 z)
  let mut k : Nat := 0
  for leaf in vals do
    match leaf with
    | .fvar x =>
      let v ← lookupFVar x
      pushInstr (.store layout.widths[k]! dstStructPtr layout.offsets[k]! v)
      k := k + 1
    | .lit bits ty =>
      let w := widthOfUnboxScalarTy ty
      let v ←
        if w == .f64 then emitFConst bits false
        else if w == .f32 then emitFConst bits true
        else emitConst bits
      pushInstr (.store w dstStructPtr layout.offsets[k]! v)
      k := k + 1
    | .callLeaf cid leafIdx =>
      let some uc := (← get).unboxByCallId[cid]?
        | throw s!"missing unboxByCallId for callLeaf {cid.name}"
      let srcLayout := computeUnboxStructLayout uc.shape
      let callPtr ← lookupFVar cid
      let val ← emitLoad srcLayout.widths[leafIdx]! callPtr srcLayout.offsets[leafIdx]!
      pushInstr (.store layout.widths[k]! dstStructPtr layout.offsets[k]! val)
      k := k + 1
    | .unpackObj x sub =>
      let xReg ← lookupFVar x
      k ← emitUnboxUnpackObj layout sub xReg dstStructPtr k true

/-- Materialize a struct pointer `VReg` for `plan.retExprs[fv]` (for `.return` or unboxed `jmp` arg). -/
private def materializeUnboxRetExpr (plan : LeanCompat.CalleeUnboxPlanCompat) (fv : FVarId) :
    LowerM VReg := do
  match plan.retExprs[fv]? with
  | some (.structVar x) => lookupFVar x
  | some (.leaves vals) =>
    let uLayout := computeUnboxStructLayout plan.shape
    let slotId ← allocStackSlot uLayout.slotSize 8 false
    let ptr ← freshVReg
    pushInstr (.stackAddr ptr slotId)
    emitAssignUnboxLeaves uLayout ptr vals
    return ptr
  | none => throw s!"missing UnboxRetExpr for {fv.name}"

/-- Emit `lean_ensure_exclusive_array(a)`: if `rc == 1` return `a`, else `lean_copy_expand_array_nonlinear(a, 0)`. -/
private def emitEnsureExclusiveArray (a : VReg) : LowerM VReg := do
  let rc32 ← emitLoad .w32 a 0
  let one ← emitConst 1
  let isExcl ← emitBin .eq rc32 one
  emitIfThenElse isExcl true
    (pure a)
    (do
      let z ← emitConst 0
      emitCall "lean_copy_expand_array_nonlinear" #[a, z])

/-- Emit `lean_sarray_ensure_exclusive(a)`: if `rc == 1` return `a`, else `lean_copy_sarray_nonlinear(a, a->m_capacity)`. -/
private def emitEnsureExclusiveSArray (a : VReg) : LowerM VReg := do
  let rc32 ← emitLoad .w32 a 0
  let one ← emitConst 1
  let isExcl ← emitBin .eq rc32 one
  emitIfThenElse isExcl true
    (pure a)
    (do
      let cap ← emitLoad .w64 a 16
      emitCall "lean_copy_sarray_nonlinear" #[a, cap])

/-- Emit `lean_scalar_to_int64(a)`: `(int64_t)(int32_t)(uint32_t)(a >>> 1)`. -/
private def emitScalarToInt64 (a : VReg) : LowerM VReg := do
  let u ← emitUnboxTagged a
  emitUn (.sext .w32) u

/-- Emit `lean_int64_to_int(n)`: if `-2147483648 <= n <= 2147483647`, return `lean_box((uint32_t)n)`,
    else `lean_big_int64_to_int(n)`. -/
private def emitInt64ToInt (n : VReg) : LowerM VReg := do
  let minSmall ← emitConst 0xFFFFFFFF80000000 -- -2147483648 (INT_MIN)
  let maxSmall ← emitConst 0x000000007FFFFFFF --  2147483647 (INT_MAX)
  let geMin ← emitBin .sge n minSmall
  let leMax ← emitBin .sle n maxSmall
  let fits ← emitBin .and geMin leMax
  emitIfThenElse fits true
    (do
      let lo32 ← emitUn (.trunc .w32) n
      emitBoxTagged lo32)
    (emitCall "lean_big_int64_to_int" #[n])

/-- Emit `lean_int_lt(a1, a2)`. -/
private def emitIntLt (a1 a2 : VReg) : LowerM VReg := do
  let ab ← emitBin .and a1 a2
  let fast ← emitIsScalar ab
  emitIfThenElse fast true
    (do
      let n1 ← emitScalarToInt64 a1
      let n2 ← emitScalarToInt64 a2
      emitBin .slt n1 n2)
    (emitCallNarrow "lean_int_big_lt" #[a1, a2] .w8)

/-- Emit `lean_int_neg(a)`. -/
private def emitIntNeg (a : VReg) : LowerM VReg := do
  let fast ← emitIsScalar a
  emitIfThenElse fast true
    (do
      let n ← emitScalarToInt64 a
      let negN ← emitUn .neg n
      emitInt64ToInt negN)
    (emitCall "lean_int_big_neg" #[a])

/-- Emit `lean_int_to_nat(a)` (consumes `a`). -/
private def emitIntToNat (a : VReg) : LowerM VReg := do
  let fast ← emitIsScalar a
  emitIfThenElse fast true
    (pure a)
    (emitCall "lean_big_int_to_nat" #[a])

/-- Emit `lean_thunk_get(t)`. -/
private def emitThunkGet (t : VReg) : LowerM VReg := do
  let val ← emitLoad .w64 t 8
  let zeroV ← emitConst 0
  let ready ← emitBin .ne val zeroV
  emitIfThenElse ready true
    (pure val)
    (emitCall "lean_thunk_get_core" #[t])

set_option maxHeartbeats 800000 in
/-- Lower `static inline` `lean.h` C externs into direct `LowIR` fast paths + `LEAN_EXPORT` cold fallbacks. -/
private def lowerLeanCInline? (dst : VReg) (cfn : String) (args : Array VReg)
    (arg0Unique : Bool := false) : LowerM (Option Bool) := do
  let setRes (v : VReg) : LowerM (Option Bool) := do
    pushInstr (.copy dst v)
    return some true
  let binDirect (op : BinOp) : LowerM (Option Bool) := do
    if h : args.size ≥ 2 then
      pushInstr (.bin dst op args[0] args[1])
      return some true
    else throw s!"{cfn} expects >= 2 args"
  let unDirect (op : UnOp) : LowerM (Option Bool) := do
    if h : args.size ≥ 1 then
      pushInstr (.un dst op args[0])
      return some true
    else throw s!"{cfn} expects >= 1 arg"
  let truncBin (op : BinOp) (w : Width) : LowerM (Option Bool) := do
    if h : args.size ≥ 2 then
      let t ← emitBin op args[0] args[1]
      pushInstr (.un dst (.trunc w) t)
      return some true
    else throw s!"{cfn} expects >= 2 args"
  let truncUn (op : UnOp) (w : Width) : LowerM (Option Bool) := do
    if h : args.size ≥ 1 then
      let t ← emitUn op args[0]
      pushInstr (.un dst (.trunc w) t)
      return some true
    else throw s!"{cfn} expects >= 1 arg"
  let maskedShift (op : BinOp) (mask : UInt64) (truncW? : Option Width) : LowerM (Option Bool) := do
    if h : args.size ≥ 2 then
      let m ← emitConst mask
      let sh ← emitBin .and args[1] m
      let t ← emitBin op args[0] sh
      match truncW? with
      | some w => pushInstr (.un dst (.trunc w) t)
      | none => pushInstr (.copy dst t)
      return some true
    else throw s!"{cfn} expects >= 2 args"
  let safeDivMod (isDiv : Bool) (w? : Option Width) : LowerM (Option Bool) := do
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let z ← emitConst 0
      let isZero ← emitBin .eq b z
      let r ← emitIfThenElse isZero true
        (if isDiv then emitConst 0 else pure a)
        (do
          let q ← emitBin (if isDiv then .udiv else .urem) a b
          match w? with
          | some w => emitUn (.trunc w) q
          | none => pure q)
      setRes r
    else throw s!"{cfn} expects >= 2 args"
  let bothSmall (a b : VReg) : LowerM VReg := do
    let ab ← emitBin .and a b
    emitIsScalar ab

  match cfn with
  -- Constant-time barrier
  | "lean_ct_barrier_u64" =>
    if h : args.size ≥ 1 then
      pushInstr (.ctBarrier dst args[0]); return some true
    else throw "lean_ct_barrier_u64 expects 1 arg"
  -- UInt64 / USize scalar C externs
  | "lean_uint64_add" | "lean_usize_add" => binDirect .add
  | "lean_uint64_sub" | "lean_usize_sub" => binDirect .sub
  | "lean_uint64_mul" | "lean_usize_mul" => binDirect .mul
  | "lean_uint64_div" | "lean_usize_div" => safeDivMod true none
  | "lean_uint64_mod" | "lean_usize_mod" => safeDivMod false none
  | "lean_uint64_land" | "lean_usize_land" => binDirect .and
  | "lean_uint64_lor"  | "lean_usize_lor"  => binDirect .or
  | "lean_uint64_xor"  | "lean_usize_xor"  => binDirect .xor
  | "lean_uint64_shift_left"  | "lean_usize_shift_left"  => binDirect .shl
  | "lean_uint64_shift_right" | "lean_usize_shift_right" => binDirect .lshr
  | "lean_uint64_complement"  | "lean_usize_complement"  => unDirect .not
  | "lean_uint64_neg"         | "lean_usize_neg"         => unDirect .neg
  | "lean_uint64_dec_eq" | "lean_usize_dec_eq" => binDirect .eq
  | "lean_uint64_dec_lt" | "lean_usize_dec_lt" => binDirect .ult
  | "lean_uint64_dec_le" | "lean_usize_dec_le" => binDirect .ule
  | "lean_uint64_mix_hash" =>
    if h : args.size ≥ 2 then
      let m ← emitConst 0xc6a4a7935bd1e995
      let r ← emitConst 47
      let k1 ← emitBin .mul args[1] m
      let k1s ← emitBin .lshr k1 r
      let k2 ← emitBin .xor k1 k1s
      let k3 ← emitBin .xor k2 m
      let h1 ← emitBin .xor args[0] k3
      let h2 ← emitBin .mul h1 m
      setRes h2
    else throw "lean_uint64_mix_hash expects 2 args"
  -- UInt32 / UInt16 / UInt8 scalar C externs
  | "lean_uint32_add" => truncBin .add .w32
  | "lean_uint32_sub" => truncBin .sub .w32
  | "lean_uint32_mul" => truncBin .mul .w32
  | "lean_uint32_div" => safeDivMod true (some .w32)
  | "lean_uint32_mod" => safeDivMod false (some .w32)
  | "lean_uint32_land" => binDirect .and
  | "lean_uint32_lor"  => binDirect .or
  | "lean_uint32_xor"  => binDirect .xor
  | "lean_uint32_shift_left"  => maskedShift .shl 31 (some .w32)
  | "lean_uint32_shift_right" => maskedShift .lshr 31 none
  | "lean_uint32_complement"  => truncUn .not .w32
  | "lean_uint32_neg"         => truncUn .neg .w32
  | "lean_uint32_dec_eq" => binDirect .eq
  | "lean_uint32_dec_lt" => binDirect .ult
  | "lean_uint32_dec_le" => binDirect .ule
  | "lean_uint16_add" => truncBin .add .w16
  | "lean_uint16_sub" => truncBin .sub .w16
  | "lean_uint16_mul" => truncBin .mul .w16
  | "lean_uint16_div" => safeDivMod true (some .w16)
  | "lean_uint16_mod" => safeDivMod false (some .w16)
  | "lean_uint16_land" => binDirect .and
  | "lean_uint16_lor"  => binDirect .or
  | "lean_uint16_xor"  => binDirect .xor
  | "lean_uint16_shift_left"  => maskedShift .shl 15 (some .w16)
  | "lean_uint16_shift_right" => maskedShift .lshr 15 none
  | "lean_uint16_complement"  => truncUn .not .w16
  | "lean_uint16_neg"         => truncUn .neg .w16
  | "lean_uint16_dec_eq" => binDirect .eq
  | "lean_uint16_dec_lt" => binDirect .ult
  | "lean_uint16_dec_le" => binDirect .ule
  | "lean_uint8_add" => truncBin .add .w8
  | "lean_uint8_sub" => truncBin .sub .w8
  | "lean_uint8_mul" => truncBin .mul .w8
  | "lean_uint8_div" => safeDivMod true (some .w8)
  | "lean_uint8_mod" => safeDivMod false (some .w8)
  | "lean_uint8_land" => binDirect .and
  | "lean_uint8_lor"  => binDirect .or
  | "lean_uint8_xor"  => binDirect .xor
  | "lean_uint8_shift_left"  => maskedShift .shl 7 (some .w8)
  | "lean_uint8_shift_right" => maskedShift .lshr 7 none
  | "lean_uint8_complement"  => truncUn .not .w8
  | "lean_uint8_neg"         => truncUn .neg .w8
  | "lean_uint8_dec_eq" => binDirect .eq
  | "lean_uint8_dec_lt" => binDirect .ult
  | "lean_uint8_dec_le" => binDirect .ule
  -- Width conversions
  | "lean_uint64_to_uint8" | "lean_usize_to_uint8" | "lean_uint32_to_uint8" | "lean_uint16_to_uint8" =>
    unDirect (.trunc .w8)
  | "lean_uint64_to_uint16" | "lean_usize_to_uint16" | "lean_uint32_to_uint16" =>
    unDirect (.trunc .w16)
  | "lean_uint64_to_uint32" | "lean_usize_to_uint32" =>
    unDirect (.trunc .w32)
  | "lean_uint8_to_uint64" | "lean_uint8_to_uint32" | "lean_uint8_to_uint16" | "lean_uint8_to_usize" =>
    unDirect (.zext .w8)
  | "lean_uint16_to_uint64" | "lean_uint16_to_uint32" | "lean_uint16_to_usize" =>
    unDirect (.zext .w16)
  | "lean_uint32_to_uint64" | "lean_uint32_to_usize" =>
    unDirect (.zext .w32)
  | "lean_uint64_to_usize" | "lean_usize_to_uint64" =>
    if h : args.size ≥ 1 then setRes args[0] else throw s!"{cfn} expects 1 arg"
  | "lean_bool_to_uint64" | "lean_bool_to_usize" | "lean_bool_to_uint32"
  | "lean_bool_to_uint16" | "lean_bool_to_uint8" =>
    unDirect (.zext .w8)
  | "lean_strict_or"  => binDirect .or
  | "lean_strict_and" => binDirect .and
  -- Scalar <-> Nat conversions
  | "lean_uint64_to_nat" =>
    if h : args.size ≥ 1 then
      let r ← emitUsizeToNat args[0] "lean_big_uint64_to_nat"
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_usize_to_nat" =>
    if h : args.size ≥ 1 then
      let r ← emitUsizeToNat args[0] "lean_big_usize_to_nat"
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_uint32_to_nat" | "lean_uint16_to_nat" | "lean_uint8_to_nat" =>
    if h : args.size ≥ 1 then
      let r ← emitBoxTagged args[0]
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_uint64_of_nat" | "lean_uint64_of_nat_mk" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let r ← emitIfThenElse isScal true
        (emitUnboxTagged a)
        (emitCall "lean_uint64_of_big_nat" #[a])
      if cfn == "lean_uint64_of_nat_mk" then emitDec a true
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_usize_of_nat" | "lean_usize_of_nat_mk" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let r ← emitIfThenElse isScal true
        (emitUnboxTagged a)
        (emitCall "lean_usize_of_big_nat" #[a])
      if cfn == "lean_usize_of_nat_mk" then emitDec a true
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_uint32_of_nat" | "lean_uint32_of_nat_mk" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let r ← emitIfThenElse isScal true
        (do let u ← emitUnboxTagged a; emitUn (.trunc .w32) u)
        (emitCallNarrow "lean_uint32_of_big_nat" #[a] .w32)
      if cfn == "lean_uint32_of_nat_mk" then emitDec a true
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_uint16_of_nat" | "lean_uint16_of_nat_mk" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let r ← emitIfThenElse isScal true
        (do let u ← emitUnboxTagged a; emitUn (.trunc .w16) u)
        (emitCallNarrow "lean_uint16_of_big_nat" #[a] .w16)
      if cfn == "lean_uint16_of_nat_mk" then emitDec a true
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_uint8_of_nat" | "lean_uint8_of_nat_mk" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let r ← emitIfThenElse isScal true
        (do let u ← emitUnboxTagged a; emitUn (.trunc .w8) u)
        (emitCallNarrow "lean_uint8_of_big_nat" #[a] .w8)
      if cfn == "lean_uint8_of_nat_mk" then emitDec a true
      setRes r
    else throw s!"{cfn} expects 1 arg"
  -- Nat operations (fast tagged-small path + `LEAN_EXPORT` big fallback)
  | "lean_nat_succ" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let maxTagged ← emitConst 0xFFFFFFFFFFFFFFFF
      let notMax ← emitBin .ne a maxTagged
      let fast ← emitBin .and isScal notMax
      let r ← emitIfThenElse fast true
        (do let two ← emitConst 2; emitBin .add a two)
        (emitCall "lean_nat_big_succ" #[a])
      setRes r
    else throw "lean_nat_succ expects 1 arg"
  | "lean_nat_add" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitUnboxTagged a
          let n2 ← emitUnboxTagged b
          let sum ← emitBin .add n1 n2
          emitUsizeToNat sum "lean_big_usize_to_nat")
        (emitCall "lean_nat_big_add" #[a, b])
      setRes r
    else throw "lean_nat_add expects 2 args"
  | "lean_nat_sub" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let lt ← emitBin .ult a b
          emitIfThenElse lt true
            (emitConst 1)
            (do
              let diff ← emitBin .sub a b
              let one ← emitConst 1
              emitBin .or diff one))
        (emitCall "lean_nat_big_sub" #[a, b])
      setRes r
    else throw "lean_nat_sub expects 2 args"
  | "lean_nat_mul" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitUnboxTagged a
          let z ← emitConst 0
          let isZ ← emitBin .eq n1 z
          emitIfThenElse isZ true
            (emitConst 1)
            (do
              let n2 ← emitUnboxTagged b
              let prod ← emitBin .mul n1 n2
              let maxSmall ← emitConst 0x7FFFFFFFFFFFFFFF
              let fits ← emitBin .ule prod maxSmall
              let q ← emitBin .udiv prod n1
              let noWrap ← emitBin .eq q n2
              let ok ← emitBin .and fits noWrap
              emitIfThenElse ok true
                (emitBoxTagged prod)
                (emitCall "lean_nat_overflow_mul" #[n1, n2])))
        (emitCall "lean_nat_big_mul" #[a, b])
      setRes r
    else throw "lean_nat_mul expects 2 args"
  | "lean_nat_div" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let one ← emitConst 1
          let isZ ← emitBin .eq b one
          emitIfThenElse isZ true
            (emitConst 1)
            (do
              let n1 ← emitUnboxTagged a
              let n2 ← emitUnboxTagged b
              let q ← emitBin .udiv n1 n2
              emitBoxTagged q))
        (emitCall "lean_nat_big_div" #[a, b])
      setRes r
    else throw "lean_nat_div expects 2 args"
  | "lean_nat_mod" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let one ← emitConst 1
          let isZ ← emitBin .eq b one
          emitIfThenElse isZ true
            (pure a)
            (do
              let n1 ← emitUnboxTagged a
              let n2 ← emitUnboxTagged b
              let rem ← emitBin .urem n1 n2
              emitBoxTagged rem))
        (emitCall "lean_nat_big_mod" #[a, b])
      setRes r
    else throw "lean_nat_mod expects 2 args"
  | "lean_nat_dec_eq" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (emitBin .eq a b)
        (do
          let either ← emitBin .or a b
          let oneScal ← emitIsScalar either
          emitIfThenElse oneScal true
            (emitConst 0)
            (emitCallNarrow "lean_nat_big_eq" #[a, b] .w8))
      setRes r
    else throw "lean_nat_dec_eq expects 2 args"
  | "lean_nat_dec_lt" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (emitBin .ult a b)
        (emitCallNarrow "lean_nat_big_lt" #[a, b] .w8)
      setRes r
    else throw "lean_nat_dec_lt expects 2 args"
  | "lean_nat_dec_le" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (emitBin .ule a b)
        (emitCallNarrow "lean_nat_big_le" #[a, b] .w8)
      setRes r
    else throw "lean_nat_dec_le expects 2 args"
  | "lean_nat_land" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (emitBin .and a b)
        (emitCall "lean_nat_big_land" #[a, b])
      setRes r
    else throw "lean_nat_land expects 2 args"
  | "lean_nat_lor" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (emitBin .or a b)
        (emitCall "lean_nat_big_lor" #[a, b])
      setRes r
    else throw "lean_nat_lor expects 2 args"
  | "lean_nat_lxor" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do let x ← emitBin .xor a b; let one ← emitConst 1; emitBin .or x one)
        (emitCall "lean_nat_big_xor" #[a, b])
      setRes r
    else throw "lean_nat_lxor expects 2 args"
  | "lean_nat_shiftl" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let isScalA ← emitIsScalar a
      let r ← emitIfThenElse isScalA true
        (do
          let s1 ← emitUnboxTagged a
          let z ← emitConst 0
          let isZero ← emitBin .eq s1 z
          emitIfThenElse isZero true
            (pure a)
            (do
              let isScalB ← emitIsScalar b
              emitIfThenElse isScalB true
                (do
                  let s2 ← emitUnboxTagged b
                  let lim ← emitConst 64
                  let inRange ← emitBin .ult s2 lim
                  emitIfThenElse inRange true
                    (do
                      let sh ← emitBin .shl s1 s2
                      let maxSmall ← emitConst 0x7FFFFFFFFFFFFFFF
                      let fits ← emitBin .ule sh maxSmall
                      let back ← emitBin .lshr sh s2
                      let lossless ← emitBin .eq back s1
                      let ok ← emitBin .and fits lossless
                      emitIfThenElse ok true
                        (emitBoxTagged sh)
                        (emitCall "lean_nat_big_shiftl" #[a, b]))
                    (emitCall "lean_nat_big_shiftl" #[a, b]))
                (emitCall "lean_nat_big_shiftl" #[a, b])))
        (emitCall "lean_nat_big_shiftl" #[a, b])
      setRes r
    else throw "lean_nat_shiftl expects 2 args"
  | "lean_nat_shiftr" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let s1 ← emitUnboxTagged a
          let s2 ← emitUnboxTagged b
          let lim ← emitConst 64
          let inRange ← emitBin .ult s2 lim
          let resU ← emitIfThenElse inRange true
            (emitBin .lshr s1 s2)
            (emitConst 0)
          emitBoxTagged resU)
        (emitCall "lean_nat_big_shiftr" #[a, b])
      setRes r
    else throw "lean_nat_shiftr expects 2 args"
  -- Int inline helpers (64-bit `LEAN_MIN_SMALL_INT = -2^31`, `LEAN_MAX_SMALL_INT = 2^31 - 1`)
  | "lean_nat_to_int" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let isScal ← emitIsScalar a
      let r ← emitIfThenElse isScal true
        (do
          let v ← emitUnboxTagged a
          let maxI ← emitConst 0x7FFFFFFF
          let fits ← emitBin .ule v maxI
          emitIfThenElse fits true
            (pure a)
            (emitCall "lean_big_size_t_to_int" #[v]))
        (pure a)
      setRes r
    else throw "lean_nat_to_int expects 1 arg"
  | "lean_int_to_nat" =>
    if h : args.size ≥ 1 then
      let r ← emitIntToNat args[0]
      setRes r
    else throw "lean_int_to_nat expects 1 arg"
  | "lean_nat_abs" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let boxZ ← emitConst 1
      let isNeg ← emitIntLt a boxZ
      let r ← emitIfThenElse isNeg true
        (do let neg ← emitIntNeg a; emitIntToNat neg)
        (do emitInc a 1 true; emitIntToNat a)
      setRes r
    else throw "lean_nat_abs expects 1 arg"
  | "lean_int_neg" =>
    if h : args.size ≥ 1 then
      let r ← emitIntNeg args[0]
      setRes r
    else throw "lean_int_neg expects 1 arg"
  | "lean_int_add" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitScalarToInt64 a
          let n2 ← emitScalarToInt64 b
          let s ← emitBin .add n1 n2
          emitInt64ToInt s)
        (emitCall "lean_int_big_add" #[a, b])
      setRes r
    else throw "lean_int_add expects 2 args"
  | "lean_int_sub" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitScalarToInt64 a
          let n2 ← emitScalarToInt64 b
          let d ← emitBin .sub n1 n2
          emitInt64ToInt d)
        (emitCall "lean_int_big_sub" #[a, b])
      setRes r
    else throw "lean_int_sub expects 2 args"
  | "lean_int_mul" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitScalarToInt64 a
          let n2 ← emitScalarToInt64 b
          let p ← emitBin .mul n1 n2
          emitInt64ToInt p)
        (emitCall "lean_int_big_mul" #[a, b])
      setRes r
    else throw "lean_int_mul expects 2 args"
  | "lean_int_div" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitScalarToInt64 a
          let n2 ← emitScalarToInt64 b
          let z ← emitConst 0
          let isZ ← emitBin .eq n2 z
          emitIfThenElse isZ true
            (emitConst 1)
            (do let q ← emitBin .sdiv n1 n2; emitInt64ToInt q))
        (emitCall "lean_int_big_div" #[a, b])
      setRes r
    else throw "lean_int_div expects 2 args"
  | "lean_int_mod" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitScalarToInt64 a
          let n2 ← emitScalarToInt64 b
          let z ← emitConst 0
          let isZ ← emitBin .eq n2 z
          emitIfThenElse isZ true
            (pure a)
            (do let rem ← emitBin .srem n1 n2; emitInt64ToInt rem))
        (emitCall "lean_int_big_mod" #[a, b])
      setRes r
    else throw "lean_int_mod expects 2 args"
  | "lean_int_ediv" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n ← emitScalarToInt64 a
          let d ← emitScalarToInt64 b
          let z ← emitConst 0
          let isZ ← emitBin .eq d z
          emitIfThenElse isZ true
            (emitConst 1)
            (do
              let q ← emitBin .sdiv n d
              let rem ← emitBin .srem n d
              let rNeg ← emitBin .slt rem z
              let qAdj ← emitIfThenElse rNeg true
                (do
                  let dPos ← emitBin .sgt d z
                  let one ← emitConst 1
                  emitIfThenElse dPos true
                    (emitBin .sub q one)
                    (emitBin .add q one))
                (pure q)
              emitInt64ToInt qAdj))
        (emitCall "lean_int_big_ediv" #[a, b])
      setRes r
    else throw "lean_int_ediv expects 2 args"
  | "lean_int_emod" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n ← emitScalarToInt64 a
          let d ← emitScalarToInt64 b
          let z ← emitConst 0
          let isZ ← emitBin .eq d z
          emitIfThenElse isZ true
            (pure a)
            (do
              let rem ← emitBin .srem n d
              let rNeg ← emitBin .slt rem z
              let rAdj ← emitIfThenElse rNeg true
                (do
                  let dPos ← emitBin .sgt d z
                  emitIfThenElse dPos true
                    (emitBin .add rem d)
                    (emitBin .sub rem d))
                (pure rem)
              emitInt64ToInt rAdj))
        (emitCall "lean_int_big_emod" #[a, b])
      setRes r
    else throw "lean_int_emod expects 2 args"
  | "lean_int_dec_eq" | "lean_int_eq" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (emitBin .eq a b)
        (emitCallNarrow "lean_int_big_eq" #[a, b] .w8)
      setRes r
    else throw s!"{cfn} expects 2 args"
  | "lean_int_dec_lt" | "lean_int_lt" =>
    if h : args.size ≥ 2 then
      let r ← emitIntLt args[0] args[1]
      setRes r
    else throw s!"{cfn} expects 2 args"
  | "lean_int_dec_le" | "lean_int_le" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let b := args[1]
      let fast ← bothSmall a b
      let r ← emitIfThenElse fast true
        (do
          let n1 ← emitScalarToInt64 a
          let n2 ← emitScalarToInt64 b
          emitBin .sle n1 n2)
        (emitCallNarrow "lean_int_big_le" #[a, b] .w8)
      setRes r
    else throw s!"{cfn} expects 2 args"
  | "lean_int_dec_nonneg" =>
    if h : args.size ≥ 1 then
      let a := args[0]
      let fast ← emitIsScalar a
      let r ← emitIfThenElse fast true
        (do
          let n ← emitScalarToInt64 a
          let z ← emitConst 0
          emitBin .sge n z)
        (emitCallNarrow "lean_int_big_nonneg" #[a] .w8)
      setRes r
    else throw "lean_int_dec_nonneg expects 1 arg"
  -- Array inline helpers (`lean_array_object`: hdr 8B, m_size +8, m_capacity +16, m_data[] +24)
  | "lean_mk_empty_array" =>
    let sz ← emitConst 24
    let arr ← emitCall "lean_alloc_object" #[sz]
    let one ← emitConst 1
    let zeroV ← emitConst 0
    let tag ← emitConst 246
    pushInstr (.store .w32 arr 0 one)
    pushInstr (.store .w8 arr 6 zeroV)
    pushInstr (.store .w8 arr 7 tag)
    pushInstr (.store .w64 arr 8 zeroV)
    pushInstr (.store .w64 arr 16 zeroV)
    setRes arr
  | "lean_mk_empty_array_with_capacity" =>
    if h : args.size ≥ 1 then
      let capNat := args[0]
      let isScal ← emitIsScalar capNat
      let cap ← emitIfThenElse isScal true
        (emitUnboxTagged capNat)
        (emitConst 0)
      let eight ← emitConst 8
      let dataBytes ← emitBin .mul cap eight
      let hdrBytes ← emitConst 24
      let totalBytes ← emitBin .add hdrBytes dataBytes
      let arr ← emitCall "lean_alloc_object" #[totalBytes]
      let one ← emitConst 1
      let zeroV ← emitConst 0
      let tag ← emitConst 246
      pushInstr (.store .w32 arr 0 one)
      pushInstr (.store .w8 arr 6 zeroV)
      pushInstr (.store .w8 arr 7 tag)
      pushInstr (.store .w64 arr 8 zeroV)
      pushInstr (.store .w64 arr 16 cap)
      setRes arr
    else throw "lean_mk_empty_array_with_capacity expects 1 arg"
  | "lean_array_get_size" =>
    if h : args.size ≥ 1 then
      let sz ← emitLoad .w64 args[0] 8
      let r ← emitUsizeToNat sz "lean_big_usize_to_nat"
      setRes r
    else throw "lean_array_get_size expects 1 arg"
  | "lean_array_size" =>
    if h : args.size ≥ 1 then
      let sz ← emitLoad .w64 args[0] 8
      setRes sz
    else throw "lean_array_size expects 1 arg"
  | "lean_array_uget" | "lean_array_uget_borrowed" =>
    if h : args.size ≥ 2 then
      let arr := args[0]; let idx := args[1]
      let three ← emitConst 3
      let byteOff ← emitBin .shl idx three
      let ptr ← emitBin .add arr byteOff
      let elem ← emitLoad .w64 ptr 24
      if cfn == "lean_array_uget" then emitInc elem 1 true
      setRes elem
    else throw s!"{cfn} expects 2 args"
  | "lean_array_fget" | "lean_array_fget_borrowed" =>
    if h : args.size ≥ 2 then
      let arr := args[0]; let idxNat := args[1]
      let idx ← emitUnboxTagged idxNat
      let three ← emitConst 3
      let byteOff ← emitBin .shl idx three
      let ptr ← emitBin .add arr byteOff
      let elem ← emitLoad .w64 ptr 24
      if cfn == "lean_array_fget" then emitInc elem 1 true
      setRes elem
    else throw s!"{cfn} expects 2 args"
  | "lean_array_uset" | "lean_array_fset" =>
    if h : args.size ≥ 3 then
      let arr := args[0]; let idxArg := args[1]; let val := args[2]
      let idx ← if cfn == "lean_array_fset" then emitUnboxTagged idxArg else pure idxArg
      let r ← emitEnsureExclusiveArray arr
      let three ← emitConst 3
      let byteOff ← emitBin .shl idx three
      let ptr ← emitBin .add r byteOff
      let old ← emitLoad .w64 ptr 24
      emitDec old true
      pushInstr (.store .w64 ptr 24 val)
      setRes r
    else throw s!"{cfn} expects 3 args"
  | "lean_array_get" | "lean_array_get_borrowed" =>
    if h : args.size ≥ 3 then
      let defVal := args[0]; let arr := args[1]; let idxNat := args[2]
      let isScal ← emitIsScalar idxNat
      let r ← emitIfThenElse isScal true
        (do
          let idx ← emitUnboxTagged idxNat
          let sz ← emitLoad .w64 arr 8
          let inB ← emitBin .ult idx sz
          emitIfThenElse inB true
            (do
              let three ← emitConst 3
              let byteOff ← emitBin .shl idx three
              let ptr ← emitBin .add arr byteOff
              let elem ← emitLoad .w64 ptr 24
              if cfn == "lean_array_get" then emitInc elem 1 true
              pure elem)
            (do
              emitInc defVal 1 true
              emitCall "lean_array_get_panic" #[defVal]))
        (do
          emitInc defVal 1 true
          emitCall "lean_array_get_panic" #[defVal])
      setRes r
    else throw s!"{cfn} expects 3 args"
  | "lean_array_mark_linear" =>
    if h : args.size ≥ 1 then
      let r ← emitEnsureExclusiveArray args[0]
      let oth ← emitLoad .w8 r 6
      let mask ← emitConst 0x80
      let marked ← emitBin .or oth mask
      pushInstr (.store .w8 r 6 marked)
      setRes r
    else throw "lean_array_mark_linear expects 1 arg"
  | "lean_array_propagate_mark" =>
    if h : args.size ≥ 2 then
      let src := args[0]; let dstArr := args[1]
      let oth ← emitLoad .w8 src 6
      let mask ← emitConst 0x80
      let isMarked ← emitBin .and oth mask
      let r ← emitIfThenElse isMarked true
        (do
          let rEx ← emitEnsureExclusiveArray dstArr
          let dOth ← emitLoad .w8 rEx 6
          let m2 ← emitConst 0x80
          let marked ← emitBin .or dOth m2
          pushInstr (.store .w8 rEx 6 marked)
          pure rEx)
        (pure dstArr)
      setRes r
    else throw "lean_array_propagate_mark expects 2 args"
  | "lean_array_set" =>
    if h : args.size ≥ 3 then
      let arr := args[0]; let idxNat := args[1]; let val := args[2]
      let isScal ← emitIsScalar idxNat
      let r ← emitIfThenElse isScal true
        (do
          let idx ← emitUnboxTagged idxNat
          let sz ← emitLoad .w64 arr 8
          let inB ← emitBin .ult idx sz
          emitIfThenElse inB true
            (do
              let rEx ← emitEnsureExclusiveArray arr
              let three ← emitConst 3
              let byteOff ← emitBin .shl idx three
              let ptr ← emitBin .add rEx byteOff
              let old ← emitLoad .w64 ptr 24
              emitDec old true
              pushInstr (.store .w64 ptr 24 val)
              pure rEx)
            (emitCall "lean_array_set_panic" #[arr, val]))
        (emitCall "lean_array_set_panic" #[arr, val])
      setRes r
    else throw "lean_array_set expects 3 args"
  | "lean_array_pop" =>
    if h : args.size ≥ 1 then
      let r ← emitEnsureExclusiveArray args[0]
      let sz ← emitLoad .w64 r 8
      let z ← emitConst 0
      let nonEmpty ← emitBin .ne sz z
      emitIfDo nonEmpty true do
        let one ← emitConst 1
        let sz1 ← emitBin .sub sz one
        let three ← emitConst 3
        let byteOff ← emitBin .shl sz1 three
        let ptr ← emitBin .add r byteOff
        let last ← emitLoad .w64 ptr 24
        pushInstr (.store .w64 r 8 sz1)
        emitDec last true
      setRes r
    else throw "lean_array_pop expects 1 arg"
  | "lean_array_uswap" | "lean_array_fswap" =>
    if h : args.size ≥ 3 then
      let arr := args[0]
      let i ← if cfn == "lean_array_fswap" then emitUnboxTagged args[1] else pure args[1]
      let j ← if cfn == "lean_array_fswap" then emitUnboxTagged args[2] else pure args[2]
      let r ← emitEnsureExclusiveArray arr
      let three ← emitConst 3
      let offI ← emitBin .shl i three
      let offJ ← emitBin .shl j three
      let ptrI ← emitBin .add r offI
      let ptrJ ← emitBin .add r offJ
      let v1 ← emitLoad .w64 ptrI 24
      let v2 ← emitLoad .w64 ptrJ 24
      pushInstr (.store .w64 ptrI 24 v2)
      pushInstr (.store .w64 ptrJ 24 v1)
      setRes r
    else throw s!"{cfn} expects 3 args"
  | "lean_array_swap" =>
    if h : args.size ≥ 3 then
      let arr := args[0]; let iNat := args[1]; let jNat := args[2]
      let both ← bothSmall iNat jNat
      let r ← emitIfThenElse both true
        (do
          let ui ← emitUnboxTagged iNat
          let uj ← emitUnboxTagged jNat
          let sz ← emitLoad .w64 arr 8
          let ok1 ← emitBin .ult ui sz
          let ok2 ← emitBin .ult uj sz
          let ok ← emitBin .and ok1 ok2
          emitIfThenElse ok true
            (do
              let rEx ← emitEnsureExclusiveArray arr
              let three ← emitConst 3
              let offI ← emitBin .shl ui three
              let offJ ← emitBin .shl uj three
              let ptrI ← emitBin .add rEx offI
              let ptrJ ← emitBin .add rEx offJ
              let v1 ← emitLoad .w64 ptrI 24
              let v2 ← emitLoad .w64 ptrJ 24
              pushInstr (.store .w64 ptrI 24 v2)
              pushInstr (.store .w64 ptrJ 24 v1)
              pure rEx)
            (pure arr))
        (pure arr)
      setRes r
    else throw "lean_array_swap expects 3 args"
  -- ByteArray inline helpers (`lean_sarray_object`: hdr 8B, m_size +8, m_capacity +16, m_data[] +24)
  | "lean_mk_empty_byte_array" =>
    if h : args.size ≥ 1 then
      let capNat := args[0]
      let isScal ← emitIsScalar capNat
      let cap ← emitIfThenElse isScal true (emitUnboxTagged capNat) (emitConst 0)
      let hdrBytes ← emitConst 24
      let totalBytes ← emitBin .add hdrBytes cap
      let arr ← emitCall "lean_alloc_object" #[totalBytes]
      let one ← emitConst 1
      let zeroV ← emitConst 0
      let tag ← emitConst 248
      pushInstr (.store .w32 arr 0 one)
      pushInstr (.store .w8 arr 6 one) -- elem_size = 1
      pushInstr (.store .w8 arr 7 tag)
      pushInstr (.store .w64 arr 8 zeroV)
      pushInstr (.store .w64 arr 16 cap)
      setRes arr
    else throw "lean_mk_empty_byte_array expects 1 arg"
  | "lean_byte_array_size" =>
    if h : args.size ≥ 1 then
      let sz ← emitLoad .w64 args[0] 8
      let r ← emitUsizeToNat sz "lean_big_usize_to_nat"
      setRes r
    else throw "lean_byte_array_size expects 1 arg"
  | "lean_sarray_size" =>
    if h : args.size ≥ 1 then
      let sz ← emitLoad .w64 args[0] 8
      setRes sz
    else throw "lean_sarray_size expects 1 arg"
  | "lean_sarray_dec_eq" | "lean_sarray_eq" =>
    if h : args.size ≥ 2 then
      let a1 := args[0]; let a2 := args[1]
      let same ← emitBin .eq a1 a2
      let r ← emitIfThenElse same true
        (emitConst 1)
        (do
          let sz1 ← emitLoad .w64 a1 8
          let sz2 ← emitLoad .w64 a2 8
          let eqSz ← emitBin .eq sz1 sz2
          emitIfThenElse eqSz true
            (emitCallNarrow "lean_sarray_eq_cold" #[a1, a2] .w8)
            (emitConst 0))
      setRes r
    else throw s!"{cfn} expects 2 args"
  | "lean_byte_array_uget" =>
    if h : args.size ≥ 2 then
      let ptr ← emitBin .add args[0] args[1]
      let b ← emitLoad .w8 ptr 24
      setRes b
    else throw "lean_byte_array_uget expects 2 args"
  | "lean_byte_array_uget_uint16_le" =>
    if h : args.size ≥ 2 then
      let ptr ← emitBin .add args[0] args[1]
      let v ← emitLoad .w16 ptr 24
      setRes v
    else throw "lean_byte_array_uget_uint16_le expects 2 args"
  | "lean_byte_array_uget_uint32_le" =>
    if h : args.size ≥ 2 then
      let ptr ← emitBin .add args[0] args[1]
      let v ← emitLoad .w32 ptr 24
      setRes v
    else throw "lean_byte_array_uget_uint32_le expects 2 args"
  | "lean_byte_array_uget_uint64_le" =>
    if h : args.size ≥ 2 then
      let ptr ← emitBin .add args[0] args[1]
      let v ← emitLoad .w64 ptr 24
      setRes v
    else throw "lean_byte_array_uget_uint64_le expects 2 args"
  | "lean_byte_array_fget" =>
    if h : args.size ≥ 2 then
      let idx ← emitUnboxTagged args[1]
      let ptr ← emitBin .add args[0] idx
      let b ← emitLoad .w8 ptr 24
      setRes b
    else throw "lean_byte_array_fget expects 2 args"
  | "lean_byte_array_get" =>
    if h : args.size ≥ 2 then
      let arr := args[0]; let idxNat := args[1]
      let isScal ← emitIsScalar idxNat
      let r ← emitIfThenElse isScal true
        (do
          let idx ← emitUnboxTagged idxNat
          let sz ← emitLoad .w64 arr 8
          let inB ← emitBin .ult idx sz
          emitIfThenElse inB true
            (do let ptr ← emitBin .add arr idx; emitLoad .w8 ptr 24)
            (emitConst 0))
        (emitConst 0)
      setRes r
    else throw "lean_byte_array_get expects 2 args"
  | "lean_byte_array_uset" | "lean_byte_array_fset" =>
    if h : args.size ≥ 3 then
      let arr := args[0]; let val := args[2]
      let idx ← if cfn == "lean_byte_array_fset" then emitUnboxTagged args[1] else pure args[1]
      let r ← if arg0Unique then pure arr else emitEnsureExclusiveSArray arr
      let ptr ← emitBin .add r idx
      pushInstr (.store .w8 ptr 24 val)
      setRes r
    else throw s!"{cfn} expects 3 args"
  | "lean_byte_array_uset_uint16_le" =>
    if h : args.size ≥ 3 then
      let r ← if arg0Unique then pure args[0] else emitEnsureExclusiveSArray args[0]
      let ptr ← emitBin .add r args[1]
      pushInstr (.store .w16 ptr 24 args[2])
      setRes r
    else throw "lean_byte_array_uset_uint16_le expects 3 args"
  | "lean_byte_array_uset_uint32_le" =>
    if h : args.size ≥ 3 then
      let r ← if arg0Unique then pure args[0] else emitEnsureExclusiveSArray args[0]
      let ptr ← emitBin .add r args[1]
      pushInstr (.store .w32 ptr 24 args[2])
      setRes r
    else throw "lean_byte_array_uset_uint32_le expects 3 args"
  | "lean_byte_array_uset_uint64_le" =>
    if h : args.size ≥ 3 then
      let r ← if arg0Unique then pure args[0] else emitEnsureExclusiveSArray args[0]
      let ptr ← emitBin .add r args[1]
      pushInstr (.store .w64 ptr 24 args[2])
      setRes r
    else throw "lean_byte_array_uset_uint64_le expects 3 args"
  | "lean_byte_array_set" =>
    if h : args.size ≥ 3 then
      let arr := args[0]; let idxNat := args[1]; let val := args[2]
      let isScal ← emitIsScalar idxNat
      let r ← emitIfThenElse isScal true
        (do
          let idx ← emitUnboxTagged idxNat
          let sz ← emitLoad .w64 arr 8
          let inB ← emitBin .ult idx sz
          emitIfThenElse inB true
            (do
              let rEx ← emitEnsureExclusiveSArray arr
              let ptr ← emitBin .add rEx idx
              pushInstr (.store .w8 ptr 24 val)
              pure rEx)
            (pure arr))
        (pure arr)
      setRes r
    else throw "lean_byte_array_set expects 3 args"
  -- Thunk inline helpers (`LeanThunk = 251`: hdr 8B, m_value +8, m_closure +16)
  | "lean_mk_thunk" =>
    if h : args.size ≥ 1 then
      let sz ← emitConst 24
      let obj ← emitCall "lean_alloc_object" #[sz]
      let one ← emitConst 1
      let z ← emitConst 0
      let tag ← emitConst 251
      pushInstr (.store .w32 obj 0 one)
      pushInstr (.store .w8 obj 6 z)
      pushInstr (.store .w8 obj 7 tag)
      pushInstr (.store .w64 obj 8 z)
      pushInstr (.store .w64 obj 16 args[0])
      setRes obj
    else throw "lean_mk_thunk expects 1 arg"
  | "lean_thunk_pure" =>
    if h : args.size ≥ 1 then
      let sz ← emitConst 24
      let obj ← emitCall "lean_alloc_object" #[sz]
      let one ← emitConst 1
      let z ← emitConst 0
      let tag ← emitConst 251
      pushInstr (.store .w32 obj 0 one)
      pushInstr (.store .w8 obj 6 z)
      pushInstr (.store .w8 obj 7 tag)
      pushInstr (.store .w64 obj 8 args[0])
      pushInstr (.store .w64 obj 16 z)
      setRes obj
    else throw "lean_thunk_pure expects 1 arg"
  | "lean_thunk_get" =>
    if h : args.size ≥ 1 then
      let r ← emitThunkGet args[0]
      setRes r
    else throw "lean_thunk_get expects 1 arg"
  | "lean_thunk_get_own" =>
    if h : args.size ≥ 1 then
      let r ← emitThunkGet args[0]
      emitInc r 1 true
      setRes r
    else throw "lean_thunk_get_own expects 1 arg"
  -- String inline helpers (`lean_string_object`: hdr 8B, m_size +8, m_capacity +16, m_length +24, m_data[] +32)
  | "lean_string_length" =>
    if h : args.size ≥ 1 then
      let len ← emitLoad .w64 args[0] 24
      let r ← emitUsizeToNat len "lean_big_usize_to_nat"
      setRes r
    else throw "lean_string_length expects 1 arg"
  | "lean_string_utf8_byte_size" =>
    if h : args.size ≥ 1 then
      let sz ← emitLoad .w64 args[0] 8
      let one ← emitConst 1
      let byteLen ← emitBin .sub sz one
      let r ← emitUsizeToNat byteLen "lean_big_usize_to_nat"
      setRes r
    else throw "lean_string_utf8_byte_size expects 1 arg"
  | "lean_string_dec_eq" | "lean_string_eq" =>
    if h : args.size ≥ 2 then
      let s1 := args[0]; let s2 := args[1]
      let same ← emitBin .eq s1 s2
      let r ← emitIfThenElse same true
        (emitConst 1)
        (emitCallNarrow "lean_string_eq_cold" #[s1, s2] .w8)
      setRes r
    else throw s!"{cfn} expects 2 args"
  | "lean_string_dec_lt" =>
    if h : args.size ≥ 2 then
      let r ← emitCallNarrow "lean_string_lt" #[args[0], args[1]] .w8
      setRes r
    else throw "lean_string_dec_lt expects 2 args"
  | "lean_string_get_byte_fast" =>
    if h : args.size ≥ 2 then
      let idx ← emitUnboxTagged args[1]
      let ptr ← emitBin .add args[0] idx
      let b ← emitLoad .w8 ptr 32
      setRes b
    else throw "lean_string_get_byte_fast expects 2 args"
  | "lean_string_utf8_get_fast" =>
    if h : args.size ≥ 2 then
      let s := args[0]
      let idx ← emitUnboxTagged args[1]
      let ptr ← emitBin .add s idx
      let c ← emitLoad .w8 ptr 32
      let hi ← emitConst 0x80
      let masked ← emitBin .and c hi
      let z ← emitConst 0
      let isAscii ← emitBin .eq masked z
      let r ← emitIfThenElse isAscii true
        (pure c)
        (do
          let cstrOff ← emitConst 32
          let cstr ← emitBin .add s cstrOff
          let sz ← emitLoad .w64 s 8
          emitCallNarrow "lean_string_utf8_get_fast_cold" #[cstr, idx, sz, c] .w32)
      setRes r
    else throw "lean_string_utf8_get_fast expects 2 args"
  | "lean_string_utf8_next_fast" =>
    if h : args.size ≥ 2 then
      let s := args[0]
      let idx ← emitUnboxTagged args[1]
      let ptr ← emitBin .add s idx
      let c ← emitLoad .w8 ptr 32
      let hi ← emitConst 0x80
      let masked ← emitBin .and c hi
      let z ← emitConst 0
      let isAscii ← emitBin .eq masked z
      let r ← emitIfThenElse isAscii true
        (do let one ← emitConst 1; let nxt ← emitBin .add idx one; emitBoxTagged nxt)
        (emitCall "lean_string_utf8_next_fast_cold" #[idx, c])
      setRes r
    else throw "lean_string_utf8_next_fast expects 2 args"
  | "lean_string_push" =>
    if h : args.size ≥ 2 then
      let r ← emitCall LeanCompat.stringPushCfn #[args[0], args[1]]
      setRes r
    else throw "lean_string_push expects 2 args"
  -- Task inline helpers (`lean.h`)
  | "lean_task_spawn" =>
    if h : args.size ≥ 2 then
      let prio ← emitUnboxTagged args[1]
      let keepAlive ← emitConst 0
      let r ← emitCall "lean_task_spawn_core" #[args[0], prio, keepAlive]
      setRes r
    else throw "lean_task_spawn expects 2 args"
  | "lean_task_bind" =>
    if h : args.size ≥ 4 then
      let prio ← emitUnboxTagged args[2]
      let keepAlive ← emitConst 0
      let r ← emitCall "lean_task_bind_core" #[args[0], args[1], prio, args[3], keepAlive]
      setRes r
    else throw "lean_task_bind expects 4 args"
  | "lean_task_map" =>
    if h : args.size ≥ 4 then
      let prio ← emitUnboxTagged args[2]
      let keepAlive ← emitConst 0
      let r ← emitCall "lean_task_map_core" #[args[0], args[1], prio, args[3], keepAlive]
      setRes r
    else throw "lean_task_map expects 4 args"
  | "lean_task_get_own" =>
    if h : args.size ≥ 1 then
      let r ← emitCall "lean_task_get" #[args[0]]
      emitInc r 1 true
      emitDec args[0] true
      setRes r
    else throw "lean_task_get_own expects 1 arg"
  -- IO result helpers
  | "lean_io_result_mk_ok" =>
    if h : args.size ≥ 1 then
      let r ← emitAllocHeapCtor 0 1 0
      pushInstr (.store .w64 r 8 args[0])
      setRes r
    else throw "lean_io_result_mk_ok expects 1 arg"
  | "lean_io_result_mk_error" =>
    if h : args.size ≥ 1 then
      let r ← emitAllocHeapCtor 1 1 0
      pushInstr (.store .w64 r 8 args[0])
      setRes r
    else throw "lean_io_result_mk_error expects 1 arg"
  | "lean_obj_tag_nat" =>
    if h : args.size ≥ 1 then
      let t ← emitObjTag args[0] ImpureType.tobject
      let r ← emitBoxTagged t
      setRes r
    else throw "lean_obj_tag_nat expects 1 arg"
  -- Float (`double`) inline helpers (`lean.h`)
  | "lean_float_add" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fadd64 args[0] args[1]); return some true
    else throw "lean_float_add expects 2 args"
  | "lean_float_sub" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fsub64 args[0] args[1]); return some true
    else throw "lean_float_sub expects 2 args"
  | "lean_float_mul" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fmul64 args[0] args[1]); return some true
    else throw "lean_float_mul expects 2 args"
  | "lean_float_div" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fdiv64 args[0] args[1]); return some true
    else throw "lean_float_div expects 2 args"
  | "lean_float_negate" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .fneg64 args[0]); return some true
    else throw "lean_float_negate expects 1 arg"
  | "lean_float_beq" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .feq64 args[0] args[1]); return some true
    else throw "lean_float_beq expects 2 args"
  | "lean_float_decLt" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .flt64 args[0] args[1]); return some true
    else throw "lean_float_decLt expects 2 args"
  | "lean_float_decLe" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fle64 args[0] args[1]); return some true
    else throw "lean_float_decLe expects 2 args"
  | "lean_float_of_bits" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .bitsToF64 args[0]); return some true
    else throw "lean_float_of_bits expects 1 arg"
  | "lean_float_to_bits" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .f64ToBits args[0]); return some true
    else throw "lean_float_to_bits expects 1 arg"
  | "sqrt" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .fsqrt64 args[0]); return some true
    else throw "sqrt expects 1 arg"
  | "fabs" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .fabs64 args[0]); return some true
    else throw "fabs expects 1 arg"
  | "lean_float_isnan" =>
    if h : args.size ≥ 1 then pushInstr (.bin dst .fne64 args[0] args[0]); return some true
    else throw "lean_float_isnan expects 1 arg"
  | "lean_float_isinf" =>
    if h : args.size ≥ 1 then
      let bits ← emitUn .f64ToBits args[0]
      let mask ← emitConst 0x7FFFFFFFFFFFFFFF
      let mag ← emitBin .and bits mask
      let infBits ← emitConst 0x7FF0000000000000
      pushInstr (.bin dst .eq mag infBits)
      return some true
    else throw "lean_float_isinf expects 1 arg"
  | "lean_float_isfinite" =>
    if h : args.size ≥ 1 then
      let bits ← emitUn .f64ToBits args[0]
      let expMask ← emitConst 0x7FF0000000000000
      let exp ← emitBin .and bits expMask
      pushInstr (.bin dst .ne exp expMask)
      return some true
    else throw "lean_float_isfinite expects 1 arg"
  | "lean_float_to_float32" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .f64ToF32 args[0]); return some true
    else throw "lean_float_to_float32 expects 1 arg"
  | "lean_float32_to_float" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .f32ToF64 args[0]); return some true
    else throw "lean_float32_to_float expects 1 arg"
  | "lean_box_float" =>
    if h : args.size ≥ 1 then
      let r ← emitAllocHeapCtor 0 0 8
      pushInstr (.store .f64 r 8 args[0])
      setRes r
    else throw "lean_box_float expects 1 arg"
  | "lean_unbox_float" =>
    if h : args.size ≥ 1 then
      pushInstr (.load dst .f64 args[0] 8)
      return some true
    else throw "lean_unbox_float expects 1 arg"
  | "lean_uint8_to_float" | "lean_uint16_to_float" | "lean_uint32_to_float"
  | "lean_uint64_to_float" | "lean_usize_to_float" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .u64ToF64 args[0]); return some true
    else throw s!"{cfn} expects 1 arg"
  | "lean_int8_to_float" =>
    if h : args.size ≥ 1 then
      let s ← emitUn (.sext .w8) args[0]
      pushInstr (.un dst .i64ToF64 s); return some true
    else throw "lean_int8_to_float expects 1 arg"
  | "lean_int16_to_float" =>
    if h : args.size ≥ 1 then
      let s ← emitUn (.sext .w16) args[0]
      pushInstr (.un dst .i64ToF64 s); return some true
    else throw "lean_int16_to_float expects 1 arg"
  | "lean_int32_to_float" =>
    if h : args.size ≥ 1 then
      let s ← emitUn (.sext .w32) args[0]
      pushInstr (.un dst .i64ToF64 s); return some true
    else throw "lean_int32_to_float expects 1 arg"
  | "lean_int64_to_float" | "lean_isize_to_float" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .i64ToF64 args[0]); return some true
    else throw s!"{cfn} expects 1 arg"
  -- Float -> unsigned int (exact `lean.h` clamping + NaN -> 0 semantics)
  | "lean_float_to_uint8" | "lean_float_to_uint16" | "lean_float_to_uint32"
  | "lean_float_to_uint64" | "lean_float_to_usize" =>
    if h : args.size ≥ 1 then
      let (upperBits, maxVal) : UInt64 × UInt64 :=
        match cfn with
        | "lean_float_to_uint8"  => (0x4070000000000000, 0xFF)                -- 256.0
        | "lean_float_to_uint16" => (0x40F0000000000000, 0xFFFF)              -- 65536.0
        | "lean_float_to_uint32" => (0x41F0000000000000, 0xFFFFFFFF)          -- 4294967296.0
        | _                      => (0x43F0000000000000, 0xFFFFFFFFFFFFFFFF)  -- 2^64
      let fZero ← emitFConst 0 false
      let geZero ← emitBin .fle64 fZero args[0]
      let r ← emitIfThenElse geZero true
        (do
          let fUpper ← emitFConst upperBits false
          let ltUpper ← emitBin .flt64 args[0] fUpper
          emitIfThenElse ltUpper true
            (emitUn .f64ToU64 args[0])
            (emitConst maxVal))
        (emitConst 0)
      setRes r
    else throw s!"{cfn} expects 1 arg"
  -- Float -> signed int (exact `lean.h` clamping + NaN -> 0 semantics)
  | "lean_float_to_int8" | "lean_float_to_int16" | "lean_float_to_int32"
  | "lean_float_to_int64" | "lean_float_to_isize" =>
    if h : args.size ≥ 1 then
      let (loBits, hiBits, minVal, maxVal, truncW) : UInt64 × UInt64 × UInt64 × UInt64 × Width :=
        match cfn with
        | "lean_float_to_int8"  => (0xC060200000000000, 0x4060000000000000, 0x80, 0x7F, .w8) -- -129.0, 128.0
        | "lean_float_to_int16" => (0xC0E0002000000000, 0x40E0000000000000, 0x8000, 0x7FFF, .w16) -- -32769.0, 32768.0
        | "lean_float_to_int32" => (0xC1E0000000200000, 0x41E0000000000000, 0x80000000, 0x7FFFFFFF, .w32) -- -2^31-1, 2^31
        | _                     => (0xC3E0000000000000, 0x43E0000000000000, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF, .w64)
      let isNan ← emitBin .fne64 args[0] args[0]
      let r ← emitIfThenElse isNan true
        (emitConst 0)
        (do
          let fLo ← emitFConst loBits false
          let gtLo ← emitBin (if truncW == .w64 then .fle64 else .flt64) fLo args[0]
          emitIfThenElse gtLo true
            (do
              let fHi ← emitFConst hiBits false
              let ltHi ← emitBin .flt64 args[0] fHi
              emitIfThenElse ltHi true
                (do
                  let v ← emitUn .f64ToI64 args[0]
                  if truncW == .w64 then pure v else emitUn (.trunc truncW) v)
                (emitConst maxVal))
            (emitConst minVal))
      setRes r
    else throw s!"{cfn} expects 1 arg"
  -- Float32 (`float`) inline helpers (`lean.h`)
  | "lean_float32_add" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fadd32 args[0] args[1]); return some true
    else throw "lean_float32_add expects 2 args"
  | "lean_float32_sub" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fsub32 args[0] args[1]); return some true
    else throw "lean_float32_sub expects 2 args"
  | "lean_float32_mul" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fmul32 args[0] args[1]); return some true
    else throw "lean_float32_mul expects 2 args"
  | "lean_float32_div" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fdiv32 args[0] args[1]); return some true
    else throw "lean_float32_div expects 2 args"
  | "lean_float32_negate" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .fneg32 args[0]); return some true
    else throw "lean_float32_negate expects 1 arg"
  | "lean_float32_beq" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .feq32 args[0] args[1]); return some true
    else throw "lean_float32_beq expects 2 args"
  | "lean_float32_decLt" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .flt32 args[0] args[1]); return some true
    else throw "lean_float32_decLt expects 2 args"
  | "lean_float32_decLe" =>
    if h : args.size ≥ 2 then pushInstr (.bin dst .fle32 args[0] args[1]); return some true
    else throw "lean_float32_decLe expects 2 args"
  | "lean_float32_of_bits" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .bitsToF32 args[0]); return some true
    else throw "lean_float32_of_bits expects 1 arg"
  | "lean_float32_to_bits" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .f32ToBits args[0]); return some true
    else throw "lean_float32_to_bits expects 1 arg"
  | "sqrtf" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .fsqrt32 args[0]); return some true
    else throw "sqrtf expects 1 arg"
  | "fabsf" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .fabs32 args[0]); return some true
    else throw "fabsf expects 1 arg"
  | "lean_float32_isnan" =>
    if h : args.size ≥ 1 then pushInstr (.bin dst .fne32 args[0] args[0]); return some true
    else throw "lean_float32_isnan expects 1 arg"
  | "lean_float32_isinf" =>
    if h : args.size ≥ 1 then
      let bits ← emitUn .f32ToBits args[0]
      let mask ← emitConst 0x7FFFFFFF
      let mag ← emitBin .and bits mask
      let infBits ← emitConst 0x7F800000
      pushInstr (.bin dst .eq mag infBits)
      return some true
    else throw "lean_float32_isinf expects 1 arg"
  | "lean_float32_isfinite" =>
    if h : args.size ≥ 1 then
      let bits ← emitUn .f32ToBits args[0]
      let expMask ← emitConst 0x7F800000
      let exp ← emitBin .and bits expMask
      pushInstr (.bin dst .ne exp expMask)
      return some true
    else throw "lean_float32_isfinite expects 1 arg"
  | "lean_box_float32" =>
    if h : args.size ≥ 1 then
      let r ← emitAllocHeapCtor 0 0 4
      pushInstr (.store .f32 r 8 args[0])
      setRes r
    else throw "lean_box_float32 expects 1 arg"
  | "lean_unbox_float32" =>
    if h : args.size ≥ 1 then
      pushInstr (.load dst .f32 args[0] 8)
      return some true
    else throw "lean_unbox_float32 expects 1 arg"
  | "lean_uint8_to_float32" | "lean_uint16_to_float32" | "lean_uint32_to_float32"
  | "lean_uint64_to_float32" | "lean_usize_to_float32" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .u64ToF32 args[0]); return some true
    else throw s!"{cfn} expects 1 arg"
  | "lean_int8_to_float32" =>
    if h : args.size ≥ 1 then
      let s ← emitUn (.sext .w8) args[0]
      pushInstr (.un dst .i64ToF32 s); return some true
    else throw "lean_int8_to_float32 expects 1 arg"
  | "lean_int16_to_float32" =>
    if h : args.size ≥ 1 then
      let s ← emitUn (.sext .w16) args[0]
      pushInstr (.un dst .i64ToF32 s); return some true
    else throw "lean_int16_to_float32 expects 1 arg"
  | "lean_int32_to_float32" =>
    if h : args.size ≥ 1 then
      let s ← emitUn (.sext .w32) args[0]
      pushInstr (.un dst .i64ToF32 s); return some true
    else throw "lean_int32_to_float32 expects 1 arg"
  | "lean_int64_to_float32" | "lean_isize_to_float32" =>
    if h : args.size ≥ 1 then pushInstr (.un dst .i64ToF32 args[0]); return some true
    else throw s!"{cfn} expects 1 arg"
  | "lean_float32_to_uint8" | "lean_float32_to_uint16" | "lean_float32_to_uint32"
  | "lean_float32_to_uint64" | "lean_float32_to_usize" =>
    if h : args.size ≥ 1 then
      let (upperBits, maxVal) : UInt64 × UInt64 :=
        match cfn with
        | "lean_float32_to_uint8"  => (0x43800000, 0xFF)                -- 256.0f
        | "lean_float32_to_uint16" => (0x47800000, 0xFFFF)              -- 65536.0f
        | "lean_float32_to_uint32" => (0x4F800000, 0xFFFFFFFF)          -- 4294967296.0f
        | _                        => (0x5F800000, 0xFFFFFFFFFFFFFFFF)  -- 2^64f
      let fZero ← emitFConst 0 true
      let geZero ← emitBin .fle32 fZero args[0]
      let r ← emitIfThenElse geZero true
        (do
          let fUpper ← emitFConst upperBits true
          let ltUpper ← emitBin .flt32 args[0] fUpper
          emitIfThenElse ltUpper true
            (emitUn .f32ToU64 args[0])
            (emitConst maxVal))
        (emitConst 0)
      setRes r
    else throw s!"{cfn} expects 1 arg"
  | "lean_float32_to_int8" | "lean_float32_to_int16" | "lean_float32_to_int32"
  | "lean_float32_to_int64" | "lean_float32_to_isize" =>
    if h : args.size ≥ 1 then
      let (loBits, hiBits, minVal, maxVal, truncW) : UInt64 × UInt64 × UInt64 × UInt64 × Width :=
        match cfn with
        | "lean_float32_to_int8"  => (0xC3010000, 0x43000000, 0x80, 0x7F, .w8) -- -129.0f, 128.0f
        | "lean_float32_to_int16" => (0xC7000100, 0x47000000, 0x8000, 0x7FFF, .w16) -- -32769.0f, 32768.0f
        | "lean_float32_to_int32" => (0xCF000000, 0x4F000000, 0x80000000, 0x7FFFFFFF, .w32)
        | _                       => (0xDF000000, 0x5F000000, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF, .w64)
      let isNan ← emitBin .fne32 args[0] args[0]
      let r ← emitIfThenElse isNan true
        (emitConst 0)
        (do
          let fLo ← emitFConst loBits true
          let gtLo ← emitBin (if truncW == .w32 || truncW == .w64 then .fle32 else .flt32) fLo args[0]
          emitIfThenElse gtLo true
            (do
              let fHi ← emitFConst hiBits true
              let ltHi ← emitBin .flt32 args[0] fHi
              emitIfThenElse ltHi true
                (do
                  let v ← emitUn .f32ToI64 args[0]
                  if truncW == .w64 then pure v else emitUn (.trunc truncW) v)
                (emitConst maxVal))
            (emitConst minVal))
      setRes r
    else throw s!"{cfn} expects 1 arg"
  -- FloatArray inline helpers (`lean.h`)
  | "lean_mk_empty_float_array" =>
    if h : args.size ≥ 1 then
      let capNat := args[0]
      let isScal ← emitIsScalar capNat
      let cap ← emitIfThenElse isScal true (emitUnboxTagged capNat) (emitConst 0)
      let three ← emitConst 3
      let payloadBytes ← emitBin .shl cap three
      let hdrBytes ← emitConst 24
      let totalBytes ← emitBin .add hdrBytes payloadBytes
      let arr ← emitCall "lean_alloc_object" #[totalBytes]
      let one ← emitConst 1
      let zeroV ← emitConst 0
      let esz ← emitConst 8
      let tag ← emitConst 248
      pushInstr (.store .w32 arr 0 one)
      pushInstr (.store .w8 arr 6 esz) -- elem_size = 8
      pushInstr (.store .w8 arr 7 tag)
      pushInstr (.store .w64 arr 8 zeroV)
      pushInstr (.store .w64 arr 16 cap)
      setRes arr
    else throw "lean_mk_empty_float_array expects 1 arg"
  | "lean_float_array_size" =>
    if h : args.size ≥ 1 then
      let sz ← emitLoad .w64 args[0] 8
      let r ← emitUsizeToNat sz "lean_big_usize_to_nat"
      setRes r
    else throw "lean_float_array_size expects 1 arg"
  | "lean_float_array_uget" | "lean_float_array_fget" =>
    if h : args.size ≥ 2 then
      let idx ← if cfn == "lean_float_array_fget" then emitUnboxTagged args[1] else pure args[1]
      let three ← emitConst 3
      let byteOff ← emitBin .shl idx three
      let ptr ← emitBin .add args[0] byteOff
      let v ← emitLoad .f64 ptr 24
      setRes v
    else throw s!"{cfn} expects 2 args"
  | "lean_float_array_get" =>
    if h : args.size ≥ 2 then
      let a := args[0]; let iArg := args[1]
      let isScal ← emitIsScalar iArg
      let r ← emitIfThenElse isScal true
        (do
          let idx ← emitUnboxTagged iArg
          let sz ← emitLoad .w64 a 8
          let inB ← emitBin .ult idx sz
          emitIfThenElse inB true
            (do
              let three ← emitConst 3
              let byteOff ← emitBin .shl idx three
              let ptr ← emitBin .add a byteOff
              emitLoad .f64 ptr 24)
            (emitCallTyped "lean_float_array_get_panic" #[] #[] .f64))
        (emitCallTyped "lean_float_array_get_panic" #[] #[] .f64)
      setRes r
    else throw "lean_float_array_get expects 2 args"
  | "lean_float_array_uset" | "lean_float_array_fset" =>
    if h : args.size ≥ 3 then
      let a := args[0]
      let idx ← if cfn == "lean_float_array_fset" then emitUnboxTagged args[1] else pure args[1]
      let d := args[2]
      let rc32 ← emitLoad .w32 a 0
      let one ← emitConst 1
      let isExcl ← emitBin .eq rc32 one
      let r ← emitIfThenElse isExcl true
        (pure a)
        (do
          let cap ← emitLoad .w64 a 16
          emitCall "lean_copy_sarray_nonlinear" #[a, cap])
      let three ← emitConst 3
      let byteOff ← emitBin .shl idx three
      let ptr ← emitBin .add r byteOff
      pushInstr (.store .f64 ptr 24 d)
      setRes r
    else throw s!"{cfn} expects 3 args"
  | "lean_float_array_set" =>
    if h : args.size ≥ 3 then
      let a := args[0]; let iArg := args[1]; let d := args[2]
      let isScal ← emitIsScalar iArg
      let r ← emitIfThenElse isScal true
        (do
          let idx ← emitUnboxTagged iArg
          let sz ← emitLoad .w64 a 8
          let inB ← emitBin .ult idx sz
          emitIfThenElse inB true
            (do
              let rc32 ← emitLoad .w32 a 0
              let one ← emitConst 1
              let isExcl ← emitBin .eq rc32 one
              let arr ← emitIfThenElse isExcl true
                (pure a)
                (do
                  let cap ← emitLoad .w64 a 16
                  emitCall "lean_copy_sarray_nonlinear" #[a, cap])
              let three ← emitConst 3
              let byteOff ← emitBin .shl idx three
              let ptr ← emitBin .add arr byteOff
              pushInstr (.store .f64 ptr 24 d)
              pure arr)
            (emitCall "lean_float_array_set_panic" #[a]))
        (emitCall "lean_float_array_set_panic" #[a])
      setRes r
    else throw "lean_float_array_set expects 3 args"
  | "lean_obj_tag" =>
    if h : args.size ≥ 1 then
      let t ← emitObjTag args[0] ImpureType.tobject
      setRes t
    else throw "lean_obj_tag expects 1 arg"
  | _ => return none

/-- Lower a known Lean scalar / `CT.*` / `ByteArray` primitive full application into `LowIR.Instr`s. -/
private def lowerBuiltinFap? (dst : VReg) (fn : Name) (argVRegs : Array VReg)
    (arg0Unique : Bool := false) : LowerM (Option Bool) := do
  let bin (op : BinOp) : LowerM (Option Bool) := do
    if h : argVRegs.size ≥ 2 then
      pushInstr (.bin dst op argVRegs[0] argVRegs[1]); return some true
    else throw s!"builtin {fn} expected >= 2 args, got {argVRegs.size}"
  let un (op : UnOp) : LowerM (Option Bool) := do
    if h : argVRegs.size ≥ 1 then
      pushInstr (.un dst op argVRegs[0]); return some true
    else throw s!"builtin {fn} expected >= 1 arg, got {argVRegs.size}"
  let truncAfter (op : BinOp) (w : Width) : LowerM (Option Bool) := do
    if h : argVRegs.size ≥ 2 then
      let t ← emitBin op argVRegs[0] argVRegs[1]
      pushInstr (.un dst (.trunc w) t)
      return some true
    else throw s!"builtin {fn} expected >= 2 args"

  match fn with
  -- Constant-time primitives (`Init.Data.CT`)
  | `CT.barrier64 | `lean_ct_barrier_u64 =>
    if h : argVRegs.size ≥ 1 then pushInstr (.ctBarrier dst argVRegs[0]); return some true
    else throw "CT.barrier64 expects 1 arg"
  | `CT.mask64 =>
    if h : argVRegs.size ≥ 1 then
      let ones ← emitConst 0xFFFFFFFFFFFFFFFF
      let zVal ← emitConst 0
      pushInstr (.select dst argVRegs[0] ones zVal)
      return some true
    else throw "CT.mask64 expects 1 arg"
  | `CT.select64 =>
    if h : argVRegs.size ≥ 3 then
      let m := argVRegs[0]; let a := argVRegs[1]; let b := argVRegs[2]
      let t1 ← emitBin .and m a
      let nm ← emitUn .not m
      let t2 ← emitBin .and nm b
      pushInstr (.bin dst .or t1 t2)
      return some true
    else throw "CT.select64 expects 3 args"
  | `CT.isZero64 =>
    if h : argVRegs.size ≥ 1 then
      let z ← emitConst 0
      pushInstr (.bin dst .eq argVRegs[0] z)
      return some true
    else throw "CT.isZero64 expects 1 arg"
  -- UInt64 & USize 64-bit operations
  | `UInt64.add | `USize.add => bin .add
  | `UInt64.sub | `USize.sub => bin .sub
  | `UInt64.mul | `USize.mul => bin .mul
  | `UInt64.div | `USize.div => bin .udiv
  | `UInt64.mod | `USize.mod => bin .urem
  | `UInt64.land | `USize.land => bin .and
  | `UInt64.lor | `USize.lor => bin .or
  | `UInt64.xor | `USize.xor => bin .xor
  | `UInt64.shiftLeft | `USize.shiftLeft => bin .shl
  | `UInt64.shiftRight | `USize.shiftRight => bin .lshr
  | `UInt64.complement | `USize.complement => un .not
  | `UInt64.decEq | `USize.decEq | `UInt64.beq | `USize.beq
  | `instDecidableEqUInt64 | `instDecidableEqUSize => bin .eq
  | `UInt64.decLt | `USize.decLt => bin .ult
  | `UInt64.decLe | `USize.decLe => bin .ule
  -- UInt32 / UInt16 / UInt8 / Bool
  | `UInt32.add => truncAfter .add .w32
  | `UInt32.sub => truncAfter .sub .w32
  | `UInt32.mul => truncAfter .mul .w32
  | `UInt32.land => bin .and
  | `UInt32.lor => bin .or
  | `UInt32.xor => bin .xor
  | `UInt32.shiftLeft => truncAfter .shl .w32
  | `UInt32.shiftRight => bin .lshr
  | `UInt32.decEq | `UInt32.beq | `instDecidableEqUInt32 => bin .eq
  | `UInt32.decLt => bin .ult
  | `UInt32.decLe => bin .ule
  | `UInt16.add => truncAfter .add .w16
  | `UInt16.sub => truncAfter .sub .w16
  | `UInt16.land => bin .and
  | `UInt16.lor => bin .or
  | `UInt16.xor => bin .xor
  | `UInt16.decEq | `UInt16.beq | `instDecidableEqUInt16 => bin .eq
  | `UInt8.add => truncAfter .add .w8
  | `UInt8.sub => truncAfter .sub .w8
  | `UInt8.land => bin .and
  | `UInt8.lor => bin .or
  | `UInt8.xor => bin .xor
  | `UInt8.decEq | `UInt8.beq | `instDecidableEqUInt8 | `instDecidableEqBool => bin .eq
  | `UInt8.decLt => bin .ult
  | `UInt8.decLe => bin .ule
  | `Bool.and => bin .and
  | `Bool.or => bin .or
  | `Bool.xor => bin .xor
  | `Bool.not =>
    if h : argVRegs.size ≥ 1 then
      let one ← emitConst 1
      pushInstr (.bin dst .xor argVRegs[0] one)
      return some true
    else throw "Bool.not expects 1 arg"
  | `Bool.decEq | `Bool.beq => bin .eq
  -- Width conversions
  | `UInt64.toUInt8 | `USize.toUInt8 | `UInt32.toUInt8 | `UInt16.toUInt8 => un (.trunc .w8)
  | `UInt64.toUInt16 | `USize.toUInt16 | `UInt32.toUInt16 => un (.trunc .w16)
  | `UInt64.toUInt32 | `USize.toUInt32 => un (.trunc .w32)
  | `UInt8.toUInt64 | `UInt8.toUInt32 | `UInt8.toUInt16 | `UInt8.toUSize => un (.zext .w8)
  | `UInt16.toUInt64 | `UInt16.toUInt32 | `UInt16.toUSize => un (.zext .w16)
  | `UInt32.toUInt64 | `UInt32.toUSize => un (.zext .w32)
  | `UInt64.toUSize | `USize.toUInt64 =>
    if h : argVRegs.size ≥ 1 then pushInstr (.copy dst argVRegs[0]); return some true
    else throw s!"{fn} expects 1 arg"
  -- Proof-carrying unboxed little-endian ByteArray loads/stores (direct match by Lean name,
  -- including `._redArg` when lowered from a pure-Lean definition without `@[extern]`).
  | `ByteArray.ugetUInt16LE | `ByteArray.ugetUInt16LE._redArg =>
    if h : argVRegs.size ≥ 2 then
      let ptr ← emitBin .add argVRegs[0] argVRegs[1]
      pushInstr (.load dst .w16 ptr 24)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `ByteArray.ugetUInt32LE | `ByteArray.ugetUInt32LE._redArg =>
    if h : argVRegs.size ≥ 2 then
      let ptr ← emitBin .add argVRegs[0] argVRegs[1]
      pushInstr (.load dst .w32 ptr 24)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `ByteArray.ugetUInt64LE | `ByteArray.ugetUInt64LE._redArg =>
    if h : argVRegs.size ≥ 2 then
      let ptr ← emitBin .add argVRegs[0] argVRegs[1]
      pushInstr (.load dst .w64 ptr 24)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `ByteArray.usetUInt16LE | `ByteArray.usetUInt16LE._redArg =>
    if h : argVRegs.size ≥ 3 then
      let r ← if arg0Unique then pure argVRegs[0] else emitEnsureExclusiveSArray argVRegs[0]
      let ptr ← emitBin .add r argVRegs[1]
      pushInstr (.store .w16 ptr 24 argVRegs[2])
      pushInstr (.copy dst r)
      return some true
    else throw s!"{fn} expects >= 3 args"
  | `ByteArray.usetUInt32LE | `ByteArray.usetUInt32LE._redArg =>
    if h : argVRegs.size ≥ 3 then
      let r ← if arg0Unique then pure argVRegs[0] else emitEnsureExclusiveSArray argVRegs[0]
      let ptr ← emitBin .add r argVRegs[1]
      pushInstr (.store .w32 ptr 24 argVRegs[2])
      pushInstr (.copy dst r)
      return some true
    else throw s!"{fn} expects >= 3 args"
  | `ByteArray.usetUInt64LE | `ByteArray.usetUInt64LE._redArg =>
    if h : argVRegs.size ≥ 3 then
      let r ← if arg0Unique then pure argVRegs[0] else emitEnsureExclusiveSArray argVRegs[0]
      let ptr ← emitBin .add r argVRegs[1]
      pushInstr (.store .w64 ptr 24 argVRegs[2])
      pushInstr (.copy dst r)
      return some true
    else throw s!"{fn} expects >= 3 args"
  -- `Init.System.Volatile` freestanding MMIO loads, stores, fence, and spin-wait hint
  | `Volatile.load8 | `Volatile.load8._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.volatileLoad dst .w8 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `Volatile.load16 | `Volatile.load16._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.volatileLoad dst .w16 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `Volatile.load32 | `Volatile.load32._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.volatileLoad dst .w32 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `Volatile.load64 | `Volatile.load64._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.volatileLoad dst .w64 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `Volatile.store8 | `Volatile.store8._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.volatileStore .w8 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `Volatile.store16 | `Volatile.store16._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.volatileStore .w16 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `Volatile.store32 | `Volatile.store32._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.volatileStore .w32 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `Volatile.store64 | `Volatile.store64._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.volatileStore .w64 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `Volatile.fence | `Volatile.fence._redArg =>
    pushInstr (.memBarrier .full)
    pushInstr (.const dst 1)
    return some true
  | `Volatile.cpuPause | `Volatile.cpuPause._redArg =>
    pushInstr .hwPause
    pushInstr (.const dst 1)
    return some true
  -- `Init.Data.MutByteSlice` freestanding LE/BE raw loads and stores (hardware BSWAP / REV*)
  | `MutByteSlice.rawLoadU8 | `MutByteSlice.rawLoadU8._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.load dst .w8 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawLoadU16LE | `MutByteSlice.rawLoadU16LE._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.load dst .w16 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawLoadU32LE | `MutByteSlice.rawLoadU32LE._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.load dst .w32 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawLoadU64LE | `MutByteSlice.rawLoadU64LE._redArg =>
    if h : argVRegs.size ≥ 1 then
      pushInstr (.load dst .w64 argVRegs[0] 0)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawStoreU8 | `MutByteSlice.rawStoreU8._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.store .w8 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.rawStoreU16LE | `MutByteSlice.rawStoreU16LE._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.store .w16 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.rawStoreU32LE | `MutByteSlice.rawStoreU32LE._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.store .w32 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.rawStoreU64LE | `MutByteSlice.rawStoreU64LE._redArg =>
    if h : argVRegs.size ≥ 2 then
      pushInstr (.store .w64 argVRegs[0] 0 argVRegs[1])
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.rawLoadU16BE | `MutByteSlice.rawLoadU16BE._redArg =>
    if h : argVRegs.size ≥ 1 then
      let raw ← emitLoad .w16 argVRegs[0] 0
      pushInstr (.un dst .bswap16 raw)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawLoadU32BE | `MutByteSlice.rawLoadU32BE._redArg =>
    if h : argVRegs.size ≥ 1 then
      let raw ← emitLoad .w32 argVRegs[0] 0
      pushInstr (.un dst .bswap32 raw)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawLoadU64BE | `MutByteSlice.rawLoadU64BE._redArg =>
    if h : argVRegs.size ≥ 1 then
      let raw ← emitLoad .w64 argVRegs[0] 0
      pushInstr (.un dst .bswap64 raw)
      return some true
    else throw s!"{fn} expects >= 1 arg"
  | `MutByteSlice.rawStoreU16BE | `MutByteSlice.rawStoreU16BE._redArg =>
    if h : argVRegs.size ≥ 2 then
      let sw ← emitUn .bswap16 argVRegs[1]
      pushInstr (.store .w16 argVRegs[0] 0 sw)
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.rawStoreU32BE | `MutByteSlice.rawStoreU32BE._redArg =>
    if h : argVRegs.size ≥ 2 then
      let sw ← emitUn .bswap32 argVRegs[1]
      pushInstr (.store .w32 argVRegs[0] 0 sw)
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.rawStoreU64BE | `MutByteSlice.rawStoreU64BE._redArg =>
    if h : argVRegs.size ≥ 2 then
      let sw ← emitUn .bswap64 argVRegs[1]
      pushInstr (.store .w64 argVRegs[0] 0 sw)
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | `MutByteSlice.zeroLoop | `MutByteSlice.zeroLoop._redArg =>
    if h : argVRegs.size ≥ 2 then
      let initAddr := argVRegs[0]
      let initRem  ← emitUn (.zext .w32) argVRegs[1]
      let z        ← emitConst 0
      let one      ← emitConst 1
      let eight    ← emitConst 8
      let wLoopBid ← freshBlockId
      let wBodyBid ← freshBlockId
      let bLoopBid ← freshBlockId
      let bBodyBid ← freshBlockId
      let doneBid  ← freshBlockId
      let pAddr1   ← freshVReg
      let pRem1    ← freshVReg
      let pAddr2   ← freshVReg
      let pRem2    ← freshVReg
      finishBlock (.jmp wLoopBid #[initAddr, initRem])
      startBlock wLoopBid #[pAddr1, pRem1]
      let ge8 ← emitBin .ule eight pRem1
      finishBlock (.br ge8 wBodyBid #[] bLoopBid #[pAddr1, pRem1] true)
      startBlock wBodyBid
      pushInstr (.store .w64 pAddr1 0 z)
      let nAddr1 ← emitBin .add pAddr1 eight
      let nRem1  ← emitBin .sub pRem1 eight
      finishBlock (.jmp wLoopBid #[nAddr1, nRem1])
      startBlock bLoopBid #[pAddr2, pRem2]
      let gt0 ← emitBin .ult z pRem2
      finishBlock (.br gt0 bBodyBid #[] doneBid #[] true)
      startBlock bBodyBid
      pushInstr (.store .w8 pAddr2 0 z)
      let nAddr2 ← emitBin .add pAddr2 one
      let nRem2  ← emitBin .sub pRem2 one
      finishBlock (.jmp bLoopBid #[nAddr2, nRem2])
      startBlock doneBid
      pushInstr (.const dst 1)
      return some true
    else throw s!"{fn} expects >= 2 args"
  | _ => return none

private def closedTermOnceColdFn (ty : Expr) : String :=
  if ty == ImpureType.uint8 then "lean_uint8_once_cold"
  else if ty == ImpureType.uint16 then "lean_uint16_once_cold"
  else if ty == ImpureType.uint32 then "lean_uint32_once_cold"
  else if ty == ImpureType.uint64 then "lean_uint64_once_cold"
  else if ty == ImpureType.usize then "lean_usize_once_cold"
  else if ty == ImpureType.float then "lean_float_once_cold"
  else if ty == ImpureType.float32 then "lean_float32_once_cold"
  else "lean_obj_once_cold"

private def argConstStr? (a : Arg .impure) : LowerM (Option String) :=
  match a with
  | .fvar fv => lookupConstStr? fv
  | _ => pure none

private def argConstU64? (a : Arg .impure) : LowerM (Option UInt64) :=
  match a with
  | .fvar fv => lookupConstU64? fv
  | _ => pure none

/-- Lower generic `lean-silicon` low-level FFI / memory / ObjC / HFA intrinsics (`__ls_*`).
    Inspects raw `Arg .impure`s before `argToVReg` so constant string/u64 arguments never
    materialize unneeded `SimpleGroundExpr` loads or `lean_mk_string_unchecked` calls. -/
private def lowerLsIntrinsic? (dst : VReg) (cfn : String)
    (rawArgs : Array (Arg .impure)) (sig? : Option (Signature .impure)) : LowerM (Option Bool) := do
  if !cfn.startsWith "__ls_" then
    return none
  let mut fargs : Array (Arg .impure) := #[]
  match sig? with
  | some sig =>
    for (p, a) in sig.params.zip rawArgs do
      if !(p.type.isVoid || p.type.isErased) then
        fargs := fargs.push a
  | none =>
    fargs := rawArgs
  let emitAddrOff (ptrA offA : Arg .impure) : LowerM (VReg × Int32) := do
    let ptr ← argToVReg ptrA
    match ← argConstU64? offA with
    | some offU =>
      if offU.toNat < 0x7FFFFFFF then
        return (ptr, Int32.ofNat offU.toNat)
      else
        let offV ← argToVReg offA
        return (← emitBin .add ptr offV, 0)
    | none =>
      let offV ← argToVReg offA
      return (← emitBin .add ptr offV, 0)
  let lowerLoad (w : Width) : LowerM (Option Bool) := do
    if h : fargs.size ≥ 2 then
      let (addr, off) ← emitAddrOff fargs[0] fargs[1]
      pushInstr (.load dst w addr off)
      return some true
    else throw s!"{cfn} expects 2 args"
  let lowerStore (w : Width) : LowerM (Option Bool) := do
    if h : fargs.size ≥ 3 then
      let (addr, off) ← emitAddrOff fargs[0] fargs[1]
      let v ← argToVReg fargs[2]
      pushInstr (.store w addr off v)
      pushInstr (.const dst 1)
      return some true
    else throw s!"{cfn} expects 3 args"
  let lowerVLoad (w : Width) : LowerM (Option Bool) := do
    if h : fargs.size ≥ 2 then
      let (addr, off) ← emitAddrOff fargs[0] fargs[1]
      pushInstr (.volatileLoad dst w addr off)
      return some true
    else throw s!"{cfn} expects 2 args"
  let lowerVStore (w : Width) : LowerM (Option Bool) := do
    if h : fargs.size ≥ 3 then
      let (addr, off) ← emitAddrOff fargs[0] fargs[1]
      let v ← argToVReg fargs[2]
      pushInstr (.volatileStore w addr off v)
      pushInstr (.const dst 1)
      return some true
    else throw s!"{cfn} expects 3 args"
  match cfn with
  | "__ls_cstr" =>
    if h : fargs.size ≥ 1 then
      match ← argConstStr? fargs[0] with
      | some s =>
        pushInstr (.strAddr dst s)
        return some true
      | none =>
        let sObj ← argToVReg fargs[0]
        let off ← emitConst 32
        pushInstr (.bin dst .add sObj off)
        return some true
    else throw "__ls_cstr expects 1 arg"
  | "__ls_sym_addr" =>
    if h : fargs.size ≥ 1 then
      let some sym ← argConstStr? fargs[0]
        | throw "__ls_sym_addr requires a compile-time constant string literal"
      pushInstr (.globalAddr dst sym)
      return some true
    else throw "__ls_sym_addr expects 1 arg"
  | "__ls_alloca" =>
    if h : fargs.size ≥ 1 then
      let some sz ← argConstU64? fargs[0]
        | throw "__ls_alloca requires a compile-time constant byte size"
      let slotId ← allocStackSlot sz.toNat 8 false
      pushInstr (.stackAddr dst slotId)
      return some true
    else throw "__ls_alloca expects 1 arg"
  | "__ls_mem_zero" =>
    if h : fargs.size ≥ 2 then
      let ptr ← argToVReg fargs[0]
      let some sz ← argConstU64? fargs[1]
        | throw "__ls_mem_zero requires a compile-time constant byte size"
      pushInstr (.memZero ptr sz.toNat)
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_mem_zero expects 2 args"
  | "__ls_load_u8"  => lowerLoad .w8
  | "__ls_load_u16" => lowerLoad .w16
  | "__ls_load_u32" => lowerLoad .w32
  | "__ls_load_u64" => lowerLoad .w64
  | "__ls_load_f64" => lowerLoad .f64
  | "__ls_store_u8"  => lowerStore .w8
  | "__ls_store_u16" => lowerStore .w16
  | "__ls_store_u32" => lowerStore .w32
  | "__ls_store_u64" => lowerStore .w64
  | "__ls_store_f64" => lowerStore .f64
  | "__ls_vload_u8"  => lowerVLoad .w8
  | "__ls_vload_u16" => lowerVLoad .w16
  | "__ls_vload_u32" => lowerVLoad .w32
  | "__ls_vload_u64" => lowerVLoad .w64
  | "__ls_vstore_u8"  => lowerVStore .w8
  | "__ls_vstore_u16" => lowerVStore .w16
  | "__ls_vstore_u32" => lowerVStore .w32
  | "__ls_vstore_u64" => lowerVStore .w64
  | "__ls_dmb" =>
    pushInstr (.memBarrier .full)
    pushInstr (.const dst 1)
    return some true
  | "__ls_dsb" =>
    pushInstr (.memBarrier .dsb)
    pushInstr (.const dst 1)
    return some true
  | "__ls_isb" =>
    pushInstr (.memBarrier .isb)
    pushInstr (.const dst 1)
    return some true
  | "__ls_wfe" =>
    pushInstr .hwWfe
    pushInstr (.const dst 1)
    return some true
  | "__ls_sev" =>
    pushInstr .hwSev
    pushInstr (.const dst 1)
    return some true
  | "__ls_mrs" =>
    if h : fargs.size ≥ 1 then
      let some sys ← argConstU64? fargs[0]
        | throw "__ls_mrs requires a compile-time constant 15-bit sysreg encoding"
      pushInstr (.armSysRegRead dst (UInt16.ofNat sys.toNat))
      return some true
    else throw "__ls_mrs expects 1 arg"
  | "__ls_msr" =>
    if h : fargs.size ≥ 2 then
      let some sys ← argConstU64? fargs[0]
        | throw "__ls_msr requires a compile-time constant 15-bit sysreg encoding"
      let v ← argToVReg fargs[1]
      pushInstr (.armSysRegWrite (UInt16.ofNat sys.toNat) v)
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_msr expects 2 args"
  | "__ls_f64_bits" =>
    if h : fargs.size ≥ 1 then
      match ← argConstU64? fargs[0] with
      | some bits =>
        pushInstr (.fconst dst bits false)
        return some true
      | none =>
        let b ← argToVReg fargs[0]
        pushInstr (.un dst .bitsToF64 b)
        return some true
    else throw "__ls_f64_bits expects 1 arg"
  | "__ls_f64_to_i64" =>
    if h : fargs.size ≥ 1 then
      let x ← argToVReg fargs[0]
      pushInstr (.un dst .f64ToI64 x)
      return some true
    else throw "__ls_f64_to_i64 expects 1 arg"
  | "__ls_sext32" =>
    if h : fargs.size ≥ 1 then
      let x ← argToVReg fargs[0]
      pushInstr (.un dst (.sext .w32) x)
      return some true
    else throw "__ls_sext32 expects 1 arg"
  | "__ls_slt" =>
    if h : fargs.size ≥ 2 then
      let a ← argToVReg fargs[0]; let b ← argToVReg fargs[1]
      pushInstr (.bin dst .slt a b)
      return some true
    else throw "__ls_slt expects 2 args"
  | "__ls_sgt" =>
    if h : fargs.size ≥ 2 then
      let a ← argToVReg fargs[0]; let b ← argToVReg fargs[1]
      pushInstr (.bin dst .sgt a b)
      return some true
    else throw "__ls_sgt expects 2 args"
  | "__ls_trap" =>
    pushInstr (.trap "ls_trap")
    pushInstr (.const dst 1)
    return some true
  | "__ls_call_ind0" | "__ls_call_ind1" | "__ls_call_ind2" | "__ls_call_ind3" | "__ls_call_ind4" | "__ls_call_ind5" =>
    if h : fargs.size ≥ 1 then
      let fnPtr ← argToVReg fargs[0]
      let mut callArgs : Array VReg := #[]
      for i in [1 : fargs.size] do
        callArgs := callArgs.push (← argToVReg fargs[i]!)
      pushInstr (.callIndirect (some dst) fnPtr callArgs)
      return some true
    else throw s!"{cfn} expects >= 1 arg"
  | "__ls_call_ind1_v" | "__ls_call_ind2_v" | "__ls_call_ind3_v" =>
    if h : fargs.size ≥ 1 then
      let fnPtr ← argToVReg fargs[0]
      let mut callArgs : Array VReg := #[]
      for i in [1 : fargs.size] do
        callArgs := callArgs.push (← argToVReg fargs[i]!)
      pushInstr (.callIndirect none fnPtr callArgs)
      pushInstr (.const dst 1)
      return some true
    else throw s!"{cfn} expects >= 1 arg"
  | "__ls_lean_inc" =>
    if h : fargs.size ≥ 1 then
      let o ← argToVReg fargs[0]
      emitInc o 1 true
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_lean_inc expects 1 arg"
  | "__ls_lean_dec" =>
    if h : fargs.size ≥ 1 then
      let o ← argToVReg fargs[0]
      emitDec o true
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_lean_dec expects 1 arg"
  | "__ls_lean_dec_ref" =>
    if h : fargs.size ≥ 1 then
      let o ← argToVReg fargs[0]
      emitDec o false
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_lean_dec_ref expects 1 arg"
  | "__ls_atomic_fetch_add32" =>
    if h : fargs.size ≥ 2 then
      let addr ← argToVReg fargs[0]
      let delta ← argToVReg fargs[1]
      pushInstr (.atomicFetchAdd32 dst addr delta)
      return some true
    else throw "__ls_atomic_fetch_add32 expects 2 args"
  | "__ls_atomic_xchg32" =>
    if h : fargs.size ≥ 2 then
      let addr ← argToVReg fargs[0]
      let val ← argToVReg fargs[1]
      pushInstr (.atomicXchg32 dst addr val)
      return some true
    else throw "__ls_atomic_xchg32 expects 2 args"
  | "__ls_objc_send_hfa2_v" =>
    if h : fargs.size ≥ 3 then
      let r ← argToVReg fargs[0]; let s ← argToVReg fargs[1]; let p ← argToVReg fargs[2]
      pushInstr (.call none "objc_msgSend" #[r, s, p] #[.int, .int, .hfaF64 2] .int)
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_objc_send_hfa2_v expects 3 args"
  | "__ls_objc_send_hfa4_v" =>
    if h : fargs.size ≥ 3 then
      let r ← argToVReg fargs[0]; let s ← argToVReg fargs[1]; let p ← argToVReg fargs[2]
      pushInstr (.call none "objc_msgSend" #[r, s, p] #[.int, .int, .hfaF64 4] .int)
      pushInstr (.const dst 1)
      return some true
    else throw "__ls_objc_send_hfa4_v expects 3 args"
  | "__ls_objc_send_ret_hfa2" =>
    if h : fargs.size ≥ 2 then
      let r ← argToVReg fargs[0]; let s ← argToVReg fargs[1]
      pushInstr (.call (some dst) "objc_msgSend" #[r, s] #[.int, .int] (.hfaF64 2))
      return some true
    else throw "__ls_objc_send_ret_hfa2 expects 2 args"
  | "__ls_objc_send_ret_hfa4" =>
    if h : fargs.size ≥ 2 then
      let r ← argToVReg fargs[0]; let s ← argToVReg fargs[1]
      pushInstr (.call (some dst) "objc_msgSend" #[r, s] #[.int, .int] (.hfaF64 4))
      return some true
    else throw "__ls_objc_send_ret_hfa4 expects 2 args"
  | "__ls_objc_send_hfa2_ret_hfa4" =>
    if h : fargs.size ≥ 3 then
      let r ← argToVReg fargs[0]; let s ← argToVReg fargs[1]; let p ← argToVReg fargs[2]
      pushInstr (.call (some dst) "objc_msgSend" #[r, s, p] #[.int, .int, .hfaF64 2] (.hfaF64 4))
      return some true
    else throw "__ls_objc_send_hfa2_ret_hfa4 expects 3 args"
  | "__ls_objc_send_hfa4_ret_f64" =>
    if h : fargs.size ≥ 3 then
      let r ← argToVReg fargs[0]; let s ← argToVReg fargs[1]; let p ← argToVReg fargs[2]
      pushInstr (.call (some dst) "objc_msgSend" #[r, s, p] #[.int, .int, .hfaF64 4] .f64)
      return some true
    else throw "__ls_objc_send_hfa4_ret_f64 expects 3 args"
  | _ => return none

/-- Strip balanced outer parentheses (e.g. `"(#1)"` -> `"#1"` for `DmaBuf.{fromPa, pa, intoPa}`)
    without stripping ungrouped expressions like `"(a) + (b)"`. -/
private partial def stripBalancedOuterParens (raw : String) : String :=
  let s := raw.trimAscii.toString
  if s.length >= 2 && s.startsWith "(" && s.endsWith ")" then
    let rec check : List Char → Nat → Bool
      | [], _ => false
      | [')'], 1 => true
      | [_], _ => false
      | '(' :: rest, d => check rest (d + 1)
      | ')' :: rest, d => if d > 1 then check rest (d - 1) else false
      | _ :: rest, d => if d >= 1 then check rest d else false
    if check s.toList 0 then
      stripBalancedOuterParens ((s.drop 1).dropEnd 1).toString
    else
      s
  else
    s

/-- Parse a single inline `@[extern c inline "..."]` argument token:
    - `#<k>` or `(#<k>)` (1-indexed argument in `rawRegs`)
    - `lean_box(<n>)` (tagged scalar literal `((n <<< 1) ||| 1)`)
    - decimal integer literal `<n>` -/
private def evalInlineCArg? (tok : String) (rawRegs : Array VReg) : LowerM (Option VReg) := do
  let s := stripBalancedOuterParens tok
  if s.startsWith "#" then
    let idxStr := (s.drop 1).toString.trimAscii.toString
    match idxStr.toNat? with
    | some k =>
      if k >= 1 && k - 1 < rawRegs.size then
        return some rawRegs[k - 1]!
      else
        return none
    | none => return none
  else if s.startsWith "lean_box(" && s.endsWith ")" then
    let inner := ((s.drop "lean_box(".length).dropEnd 1).toString.trimAscii.toString
    match inner.toNat? with
    | some n =>
      if n < (1 <<< 63) then
        return some (← emitConst (UInt64.ofNat ((n <<< 1) ||| 1)))
      else
        return none
    | none => return none
  else
    match s.toNat? with
    | some n => return some (← emitConst (UInt64.ofNat n))
    | none => return none

/-- Lower supported inline `@[extern c inline "..."]` C patterns directly to LowIR:
    - `#<k>` / `(#<k>)` (argument copy, e.g. `DmaBuf.{fromPa, pa, intoPa}`)
    - `lean_box(<n>)` (e.g. `Lean.keepEffect`: `lean_box(0)`)
    - `lean_apply_<m>(<a0>, ..., <am>)` (e.g. `Lean.effectThen`: `lean_apply_1(#4, lean_box(0))`) -/
private def lowerInlineCPattern? (dst : VReg) (pat : String) (rawRegs : Array VReg) :
    LowerM (Option Unit) := do
  let p := stripBalancedOuterParens pat
  if let some reg ← evalInlineCArg? p rawRegs then
    pushInstr (.copy dst reg)
    return some ()
  if p.startsWith "lean_apply_" && p.endsWith ")" then
    let afterPrefix := (p.drop "lean_apply_".length).toString
    match afterPrefix.splitOn "(" with
    | arityStr :: firstRest :: moreRest =>
      let rest := "(".intercalate (firstRest :: moreRest)
      match arityStr.toNat? with
      | some arity =>
        if arity >= 1 && arity <= 16 && rest.endsWith ")" then
          let inner := (rest.dropEnd 1).toString.trimAscii.toString
          let parts := (inner.splitOn ",").map (fun s => s.trimAscii.toString)
          if parts.length == arity + 1 then
            let mut argRegs : Array VReg := #[]
            let mut ok := true
            for part in parts do
              match ← evalInlineCArg? part rawRegs with
              | some r => argRegs := argRegs.push r
              | none => ok := false; break
            if ok then
              pushInstr (.call (some dst) s!"lean_apply_{arity}" argRegs)
              return some ()
      | none => pure ()
    | _ => pure ()
  return none

private def lowerLetValue (decl : LetDecl .impure) (needsMat : Bool := true) : LowerM Unit := do
  let st0 ← get
  if st0.unboxKnownShared.contains decl.fvarId then
    let one ← emitConst 1
    bindFVar decl.fvarId one decl.type
    return
  if st0.unboxCalleePlan?.any (·.elidedLets.contains decl.fvarId) then
    return
  if st0.unboxVirtVars.contains decl.fvarId && !st0.unboxByCallId.contains decl.fvarId then
    return
  if let some (cid, leafIdx) := st0.unboxLeafReads[decl.fvarId]? then
    let some uc := st0.unboxByCallId[cid]?
      | throw s!"missing unboxByCallId for leaf read {decl.fvarId.name}"
    let uLayout := computeUnboxStructLayout uc.shape
    let callPtr ← lookupFVar cid
    let dst ← freshVReg
    bindFVar decl.fvarId dst decl.type
    pushInstr (.load dst uLayout.widths[leafIdx]! callPtr uLayout.offsets[leafIdx]!)
    return
  let env := st0.env
  -- Fast-path lazy string literals / SimpleGroundExpr strings so `__ls_cstr`/`__ls_sym_addr`
  -- never emit dead `SimpleGroundExpr` loads or `lean_mk_string_unchecked` calls.
  match decl.value with
  | .lit (.str s) =>
    if !needsMat then
      modify fun st => {
        st with
        fvarTypeMap := st.fvarTypeMap.push (decl.fvarId, decl.type)
        constStrMap := st.constStrMap.push (decl.fvarId, s)
        lazyLitStrMap := st.lazyLitStrMap.push (decl.fvarId, s)
      }
      return
    else
      modify fun st => { st with constStrMap := st.constStrMap.push (decl.fvarId, s) }
  | .fap fn #[] _ =>
    if isSimpleGroundDecl env fn then
      if let some (.string s) := getSimpleGroundExpr env fn then
        if !needsMat then
          modify fun st => {
            st with
            fvarTypeMap := st.fvarTypeMap.push (decl.fvarId, decl.type)
            constStrMap := st.constStrMap.push (decl.fvarId, s)
            lazyGroundStrMap := st.lazyGroundStrMap.push (decl.fvarId, fn)
          }
          return
        else
          modify fun st => { st with constStrMap := st.constStrMap.push (decl.fvarId, s) }
  | .fvar fv #[] =>
    let st ← get
    if let some (_, gfn) := st.lazyGroundStrMap.reverse.find? (·.1 == fv) then
      let cs? := (st.constStrMap.reverse.find? (·.1 == fv)).map (·.2)
      modify fun s => {
        s with
        fvarTypeMap := s.fvarTypeMap.push (decl.fvarId, decl.type)
        constStrMap := match cs? with | some cs => s.constStrMap.push (decl.fvarId, cs) | none => s.constStrMap
        lazyGroundStrMap := s.lazyGroundStrMap.push (decl.fvarId, gfn)
      }
      return
    if let some (_, ls) := st.lazyLitStrMap.reverse.find? (·.1 == fv) then
      modify fun s => {
        s with
        fvarTypeMap := s.fvarTypeMap.push (decl.fvarId, decl.type)
        constStrMap := s.constStrMap.push (decl.fvarId, ls)
        lazyLitStrMap := s.lazyLitStrMap.push (decl.fvarId, ls)
      }
      return
  | _ => pure ()

  let dst ← freshVReg
  bindFVar decl.fvarId dst decl.type
  if LeanCompat.isUniqueLet decl then
    modify fun st =>
      if st.trackUnique && !st.nonUniqueFVars.contains decl.fvarId then
        { st with uniqueFVars := st.uniqueFVars.push decl.fvarId }
      else st
  match decl.value with
  | .lit lv =>
    match LeanCompat.toLitValueCompat lv with
    | .uint8 v  =>
      modify fun st => { st with constU64Map := st.constU64Map.push (decl.fvarId, v.toUInt64) }
      pushInstr (.const dst v.toUInt64)
    | .uint16 v =>
      modify fun st => { st with constU64Map := st.constU64Map.push (decl.fvarId, v.toUInt64) }
      pushInstr (.const dst v.toUInt64)
    | .uint32 v =>
      modify fun st => { st with constU64Map := st.constU64Map.push (decl.fvarId, v.toUInt64) }
      pushInstr (.const dst v.toUInt64)
    | .uint64 v =>
      modify fun st => { st with constU64Map := st.constU64Map.push (decl.fvarId, v) }
      pushInstr (.const dst v)
    | .usize v  =>
      modify fun st => { st with constU64Map := st.constU64Map.push (decl.fvarId, v) }
      pushInstr (.const dst v)
    | .nat v    =>
      if v < (1 <<< 63) then
        pushInstr (.const dst (UInt64.ofNat ((v <<< 1) ||| 1)))
      else if v < (1 <<< 64) then
        let raw ← emitConst (UInt64.ofNat v)
        pushInstr (.call (some dst) "lean_big_uint64_to_nat" #[raw])
      else
        let sPtr ← freshVReg
        pushInstr (.strAddr sPtr (toString v))
        pushInstr (.call (some dst) "lean_cstr_to_nat" #[sPtr])
    | .str s =>
      let sPtr ← freshVReg
      pushInstr (.strAddr sPtr s)
      let byteLen ← emitConst (UInt64.ofNat s.utf8ByteSize)
      let charLen ← emitConst (UInt64.ofNat s.length)
      pushInstr (.call (some dst) "lean_mk_string_unchecked" #[sPtr, byteLen, charLen])
    | .byteArray bs =>
      let totalBytes ← emitConst (UInt64.ofNat (24 + bs.size))
      let arr ← emitCall "lean_alloc_object" #[totalBytes]
      let one ← emitConst 1
      let tag ← emitConst 248
      let szV ← emitConst (UInt64.ofNat bs.size)
      pushInstr (.store .w32 arr 0 one)
      pushInstr (.store .w8 arr 6 one) -- elem_size = 1
      pushInstr (.store .w8 arr 7 tag) -- LeanScalarArray
      pushInstr (.store .w64 arr 8 szV)
      pushInstr (.store .w64 arr 16 szV)
      let mut off := 0
      while off + 8 ≤ bs.size do
        let mut w : UInt64 := 0
        for k in [0:8] do
          w := w ||| ((bs.get! (off + k)).toUInt64 <<< UInt64.ofNat (k * 8))
        let wv ← emitConst w
        pushInstr (.store .w64 arr (Int32.ofNat (24 + off)) wv)
        off := off + 8
      while off < bs.size do
        let bv ← emitConst (bs.get! off).toUInt64
        pushInstr (.store .w8 arr (Int32.ofNat (24 + off)) bv)
        off := off + 1
      pushInstr (.copy dst arr)
  | .erased =>
    pushInstr (.const dst 1)
  | .fvar fv args =>
    let src ← lookupFVar fv
    if args.isEmpty then
      if let some u ← lookupConstU64? fv then
        modify fun st => { st with constU64Map := st.constU64Map.push (decl.fvarId, u) }
      if let some s ← lookupConstStr? fv then
        modify fun st => { st with constStrMap := st.constStrMap.push (decl.fvarId, s) }
      pushInstr (.copy dst src)
    else
      let mut aRegs : Array VReg := #[]
      for a in args do
        aRegs := aRegs.push (← argToVReg a)
      if aRegs.size <= 16 then
        pushInstr (.call (some dst) s!"lean_apply_{aRegs.size}" (#[src] ++ aRegs))
      else
        let slotId ← allocStackSlot (8 * aRegs.size) 8 false
        let arrPtr ← freshVReg
        pushInstr (.stackAddr arrPtr slotId)
        for h : i in 0...aRegs.size do
          pushInstr (.store .w64 arrPtr (Int32.ofInt (Int.ofNat (8 * i))) aRegs[i])
        let nReg ← emitConst (UInt64.ofNat aRegs.size)
        pushInstr (.call (some dst) "lean_apply_m" #[src, nReg, arrPtr])
  | .fap fn args _ =>
    let sig? ← (LeanCompat.lookupImpureSig? fn : CoreM _)
    let stNow ← get
    if let some plan := stNow.unboxCalleePlan? then
      if let some fwdCallee := plan.forwardedCalls[decl.fvarId]? then
        let fwdSig? ← (LeanCompat.lookupImpureSig? fwdCallee : CoreM _)
        let mut filtered : Array VReg := #[]
        let mut filteredTys : Array ValTy := #[]
        match fwdSig? with
        | some sig =>
          for (p, a) in sig.params.zip args do
            if !p.type.isVoid then
              filtered := filtered.push (← argToVReg a)
              filteredTys := filteredTys.push (valTyOfImpureType p.type)
        | none =>
          for a in args do
            filtered := filtered.push (← argToVReg a)
            filteredTys := filteredTys.push .int
        let argTysArg := if filteredTys.any ValTy.isFloat then filteredTys else #[]
        let uLayout := computeUnboxStructLayout plan.shape
        let unboxSym := LeanCompat.symbolNameOf env fwdCallee ++ "___unbox"
        pushInstr (.call (some dst) unboxSym filtered argTysArg uLayout.retValTy)
        return
    if let some ucall := stNow.unboxByCallId[decl.fvarId]? then
      let uSig? ← (LeanCompat.lookupImpureSig? ucall.calleeName : CoreM _)
      let mut filtered : Array VReg := #[]
      let mut filteredTys : Array ValTy := #[]
      match uSig? with
      | some sig =>
        for (p, a) in sig.params.zip args do
          if !p.type.isVoid then
            filtered := filtered.push (← argToVReg a)
            filteredTys := filteredTys.push (valTyOfImpureType p.type)
      | none =>
        for a in args do
          filtered := filtered.push (← argToVReg a)
          filteredTys := filteredTys.push .int
      let argTysArg := if filteredTys.any ValTy.isFloat then filteredTys else #[]
      let uLayout := computeUnboxStructLayout ucall.shape
      let unboxSym := LeanCompat.symbolNameOf env ucall.calleeName ++ "___unbox"
      pushInstr (.call (some dst) unboxSym filtered argTysArg uLayout.retValTy)
      return
    -- First check builtin scalar / CT ops (keeps `ctEq4` & scalar ops fast & unchanged)
    let extEntry? := LeanCompat.getExternCEntry? env fn
    let isStdExtern := match extEntry? with | some (.standard ..) => true | _ => false
    if !isStdExtern then
      let mut rawRegs : Array VReg := #[]
      for a in args do
        rawRegs := rawRegs.push (← argToVReg a)
      let arg0Uniq ← match args[0]? with | some a => argIsUnique a | none => pure false
      if (← lowerBuiltinFap? dst fn rawRegs arg0Uniq).isSome then
        return
    match extEntry? with
    | some (.standard _ cfn) =>
      if (← lowerLsIntrinsic? dst cfn args sig?).isSome then
        return
      -- Filter out `void` and `erased` parameters per `EmitC.lean` line 1127
      let mut filtered : Array VReg := #[]
      let mut filteredTys : Array ValTy := #[]
      let mut firstFilteredArg? : Option (Arg .impure) := none
      match sig? with
      | some sig =>
        for (p, a) in sig.params.zip args do
          if !(p.type.isVoid || p.type.isErased) then
            if firstFilteredArg?.isNone then firstFilteredArg? := some a
            filtered := filtered.push (← argToVReg a)
            filteredTys := filteredTys.push (valTyOfImpureType p.type)
      | none =>
        for a in args do
          if firstFilteredArg?.isNone then firstFilteredArg? := some a
          filtered := filtered.push (← argToVReg a)
          filteredTys := filteredTys.push .int
      let arg0Uniq ← match firstFilteredArg? with | some a => argIsUnique a | none => pure false
      if (← lowerLeanCInline? dst cfn filtered arg0Uniq).isSome then
        return
      let retW := widthOfImpureType decl.type
      let retTy := valTyOfImpureType decl.type
      let argTysArg := if filteredTys.any ValTy.isFloat then filteredTys else #[]
      if retW == .w64 || retW.isFloat then
        pushInstr (.call (some dst) cfn filtered argTysArg retTy)
      else
        let raw ← emitCallTyped cfn filtered argTysArg .int
        pushInstr (.un dst (.zext retW) raw)
    | some (.inline _ pat) =>
      -- Handle common inline patterns from `Init` (e.g. `lean_uint*_`, `#k`, `lean_box(0)`, `lean_apply_1(#4, lean_box(0))`)
      let mut rawRegs : Array VReg := #[]
      for a in args do
        rawRegs := rawRegs.push (← argToVReg a)
      let arg0Uniq ← match args[0]? with | some a => argIsUnique a | none => pure false
      if (← lowerBuiltinFap? dst fn rawRegs arg0Uniq).isSome then
        return
      if (← lowerInlineCPattern? dst pat rawRegs).isSome then
        return
      throw s!"unsupported inline @[extern] C pattern for {fn}: {pat}"
    | _ =>
      let sym := LeanCompat.symbolNameOf env fn
      if args.isEmpty then
        -- 0-arg declaration: simple ground object, closed term (`lean_*_once`), or global constant
        if isSimpleGroundDecl env fn then
          let ptrAddr ← freshVReg
          pushInstr (.globalAddr ptrAddr sym)
          pushInstr (.load dst .w64 ptrAddr 0)
        else if isClosedTermName env fn then
          let locAddr ← freshVReg
          pushInstr (.globalAddr locAddr sym)
          let tokAddr ← freshVReg
          pushInstr (.globalAddr tokAddr (LeanCompat.onceTokenNameOf sym))
          let state8 ← emitLoad .w8 tokAddr 0
          let one ← emitConst 1
          let ready ← emitBin .eq state8 one
          let w := widthOfImpureType decl.type
          let res ← emitIfThenElse ready true
            (emitLoad w locAddr 0)
            (do
              let initFnPtr ← freshVReg
              pushInstr (.globalAddr initFnPtr (LeanCompat.initSymbolNameOf env fn))
              emitCallNarrow (closedTermOnceColdFn decl.type) #[locAddr, tokAddr, initFnPtr] w)
          pushInstr (.copy dst res)
        else
          let locAddr ← freshVReg
          pushInstr (.globalAddr locAddr sym)
          pushInstr (.load dst (widthOfImpureType decl.type) locAddr 0)
      else
        -- Filter out `void` parameters per `EmitC.lean` line 1141
        let mut filtered : Array VReg := #[]
        let mut filteredTys : Array ValTy := #[]
        match sig? with
        | some sig =>
          for (p, a) in sig.params.zip args do
            if !p.type.isVoid then
              filtered := filtered.push (← argToVReg a)
              filteredTys := filteredTys.push (valTyOfImpureType p.type)
        | none =>
          for a in args do
            filtered := filtered.push (← argToVReg a)
            filteredTys := filteredTys.push .int
        let retW := widthOfImpureType decl.type
        let retTy := valTyOfImpureType decl.type
        let argTysArg := if filteredTys.any ValTy.isFloat then filteredTys else #[]
        if filtered.size > 16 && isBoxedName fn then
          let slotId ← allocStackSlot (8 * filtered.size) 8 false
          let arrPtr ← freshVReg
          pushInstr (.stackAddr arrPtr slotId)
          for h : i in 0...filtered.size do
            pushInstr (.store .w64 arrPtr (Int32.ofInt (Int.ofNat (8 * i))) filtered[i])
          if retW == .w64 || retW.isFloat then
            pushInstr (.call (some dst) sym #[arrPtr] #[] retTy)
          else
            let raw ← emitCall sym #[arrPtr]
            pushInstr (.un dst (.zext retW) raw)
        else
          if retW == .w64 || retW.isFloat then
            pushInstr (.call (some dst) sym filtered argTysArg retTy)
          else
            let raw ← emitCallTyped sym filtered argTysArg .int
            pushInstr (.un dst (.zext retW) raw)
  | .pap fn args _ =>
    let some sig ← (LeanCompat.lookupImpureSig? fn : CoreM _)
      | throw s!"pap: missing impure signature for {fn}"
    let arity := (sig.params.filter (!·.type.isVoid)).size
    let numFixed := args.size
    let totalBytes := 24 + 8 * numFixed
    let szReg ← emitConst (UInt64.ofNat totalBytes)
    pushInstr (.call (some dst) "lean_alloc_object" #[szReg])
    -- Header: m_rc = 1, m_other = 0, m_tag = LeanClosure (245)
    let one ← emitConst 1
    let zeroV ← emitConst 0
    let tag ← emitConst 245
    pushInstr (.store .w32 dst 0 one)
    pushInstr (.store .w8 dst 6 zeroV)
    pushInstr (.store .w8 dst 7 tag)
    -- m_fun (+8), m_arity (+16), m_num_fixed (+18)
    let fnPtr ← freshVReg
    pushInstr (.globalAddr fnPtr (LeanCompat.symbolNameOf env fn))
    pushInstr (.store .w64 dst 8 fnPtr)
    let arReg ← emitConst (UInt64.ofNat arity)
    pushInstr (.store .w16 dst 16 arReg)
    let nfReg ← emitConst (UInt64.ofNat numFixed)
    pushInstr (.store .w16 dst 18 nfReg)
    -- m_objs[0..numFixed-1] at +24 + 8*i
    for h : i in 0...args.size do
      let av ← argToVReg args[i]
      pushInstr (.store .w64 dst (Int32.ofInt (Int.ofNat (24 + 8 * i))) av)
  | .ctor info args _ =>
    if info.size == 0 && info.usize == 0 && info.ssize == 0 then
      if decl.type.isObj then
        pushInstr (.const dst (UInt64.ofNat ((info.cidx <<< 1) ||| 1)))
      else
        pushInstr (.const dst (UInt64.ofNat info.cidx))
    else
      let st ← get
      let scalarBytes := 8 * info.usize + info.ssize
      if LeanCompat.isStackLocalLet decl || (!LeanCompat.hasStackLocalSupport && st.fnSecret && info.size == 0) then
        -- Match `EmitC.lean` (`LEAN_STACK_CTOR_WORDS`): round stack storage to 8-byte words
        -- and zero trailing padding word when `info.ssize % 8 != 0`.
        let totalWords := 1 + info.size + info.usize + (info.ssize + 7) / 8
        let totalBytes := 8 * totalWords
        let isSec := st.fnSecret || LeanCompat.isSecretCtor env info.name
        let slotId ← allocStackSlot totalBytes 8 isSec
        modify fun s => {
          s with
          stackCtorMap := s.stackCtorMap.push (decl.fvarId, slotId, info, totalBytes, isSec)
        }
        pushInstr (.stackAddr dst slotId)
        -- Non-heap header: m_rc = 0 (+0), m_cs_sz = totalBytes (+4), m_other = size (+6), m_tag = cidx (+7)
        let zeroV ← emitConst 0
        if info.ssize % 8 != 0 then
          pushInstr (.store .w64 dst (Int32.ofInt (Int.ofNat (totalBytes - 8))) zeroV)
        pushInstr (.store .w32 dst 0 zeroV)
        let csz ← emitConst (UInt64.ofNat totalBytes)
        pushInstr (.store .w16 dst 4 csz)
        let oth ← emitConst (UInt64.ofNat info.size)
        pushInstr (.store .w8 dst 6 oth)
        let tag ← emitConst (UInt64.ofNat info.cidx)
        pushInstr (.store .w8 dst 7 tag)
        for h : i in 0...args.size do
          let av ← argToVReg args[i]
          pushInstr (.store .w64 dst (Int32.ofInt (Int.ofNat (8 + 8 * i))) av)
      else
        let obj ← emitAllocHeapCtor info.cidx info.size scalarBytes
        pushInstr (.copy dst obj)
        for h : i in 0...args.size do
          let av ← argToVReg args[i]
          pushInstr (.store .w64 dst (Int32.ofInt (Int.ofNat (8 + 8 * i))) av)
  | .reset n fv _ =>
    let src ← lookupFVar fv
    let rc32 ← emitLoad .w32 src 0
    let one ← emitConst 1
    let isExcl ← emitBin .eq rc32 one
    let res ← emitIfThenElse isExcl true
      (do
        for i in [0 : n] do
          let off : Int32 := Int32.ofInt (Int.ofNat (8 + 8 * i))
          let child ← emitLoad .w64 src off
          emitDec child true
          let boxZero ← emitConst 1
          pushInstr (.store .w64 src off boxZero)
        return src)
      (do
        emitDec src false
        emitConst 1)
    pushInstr (.copy dst res)
  | .reuse fv info update args _ =>
    let src ← lookupFVar fv
    let isScal ← emitIsScalar src
    let scalarBytes := 8 * info.usize + info.ssize
    let obj ← emitIfThenElse isScal true
      (emitAllocHeapCtor info.cidx info.size scalarBytes)
      (do
        if update then
          let tag ← emitConst (UInt64.ofNat info.cidx)
          pushInstr (.store .w8 src 7 tag)
        return src)
    pushInstr (.copy dst obj)
    for h : i in 0...args.size do
      let av ← argToVReg args[i]
      pushInstr (.store .w64 dst (Int32.ofInt (Int.ofNat (8 + 8 * i))) av)
  | .oproj i fv _ =>
    let base ← lookupFVar fv
    pushInstr (.load dst .w64 base (Int32.ofInt (Int.ofNat (8 + 8 * i))))
  | .uproj i fv _ =>
    let base ← lookupFVar fv
    pushInstr (.load dst .w64 base (Int32.ofInt (Int.ofNat (8 + 8 * i))))
  | .sproj n offset fv _ =>
    let base ← lookupFVar fv
    let w := widthOfImpureType decl.type
    pushInstr (.load dst w base (Int32.ofInt (Int.ofNat (8 + 8 * n + offset))))
  | .box ty fv _ =>
    let src ← lookupFVar fv
    if isHeapBoxedScalarType ty then
      let w := widthOfImpureType ty
      let scalarSz := if w == .f32 then 4 else 8
      let obj ← emitAllocHeapCtor 0 0 scalarSz
      pushInstr (.store w obj 8 src)
      pushInstr (.copy dst obj)
    else
      let boxed ← emitBoxTagged src
      pushInstr (.copy dst boxed)
  | .unbox fv _ =>
    let src ← lookupFVar fv
    if isHeapBoxedScalarType decl.type then
      pushInstr (.load dst (widthOfImpureType decl.type) src 8)
    else
      let unboxed ← emitUnboxTagged src
      let w := widthOfImpureType decl.type
      if w == .w64 then
        pushInstr (.copy dst unboxed)
      else
        pushInstr (.un dst (.trunc w) unboxed)
  | .isShared fv _ =>
    let src ← lookupFVar fv
    let rc32 ← emitLoad .w32 src 0
    let one ← emitConst 1
    pushInstr (.bin dst .ne rc32 one)

private partial def hasSelfTailCall (selfName : Name) (c : Code .impure) : Bool :=
  match c with
  | .let decl (.return rv) =>
    match decl.value with
    | .fap fn _ => fn == selfName && decl.fvarId == rv
    | _ => false
  | .let _ k => hasSelfTailCall selfName k
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    hasSelfTailCall selfName k
  | .jp decl k => hasSelfTailCall selfName decl.value || hasSelfTailCall selfName k
  | .cases cs =>
    cs.alts.any fun alt =>
      match alt with
      | .ctorAlt _ body _ | .default body | .alt _ _ body _ => hasSelfTailCall selfName body
  | _ => false

private def argUsesFVar (targets : Array FVarId) : Arg .impure → Bool
  | .fvar fv => targets.contains fv
  | _ => false

private def letValNeedsMaterialization (env : Environment) (targets : Array FVarId)
    (v : LetValue .impure) : Bool :=
  match v with
  | .fap fn args _ =>
    match LeanCompat.getExternCEntry? env fn with
    | some (.standard _ "__ls_cstr") | some (.standard _ "__ls_sym_addr") =>
      (args.toList.drop 1).any (argUsesFVar targets)
    | _ =>
      args.any (argUsesFVar targets)
  | .pap _ args _ | .ctor _ args _ => args.any (argUsesFVar targets)
  | .fvar fv args =>
    if args.isEmpty then false
    else targets.contains fv || args.any (argUsesFVar targets)
  | .oproj _ fv _ | .uproj _ fv _ | .sproj _ _ fv _ | .box _ fv _ | .unbox fv _
  | .reset _ fv _ | .isShared fv _ => targets.contains fv
  | .reuse fv _ _ args _ => targets.contains fv || args.any (argUsesFVar targets)
  | .lit _ | .erased => false

private partial def codeNeedsMaterialization (env : Environment) (targets : Array FVarId)
    (c : Code .impure) : Bool :=
  match c with
  | .let decl k =>
    match decl.value with
    | .fvar fv #[] =>
      let targets' := if targets.contains fv then targets.push decl.fvarId else targets
      codeNeedsMaterialization env targets' k
    | v =>
      letValNeedsMaterialization env targets v || codeNeedsMaterialization env targets k
  | .sset fv _ _ y _ k _ =>
    targets.contains fv || targets.contains y || codeNeedsMaterialization env targets k
  | .uset fv _ y k _ =>
    targets.contains fv || targets.contains y || codeNeedsMaterialization env targets k
  | .oset fv _ y k _ =>
    targets.contains fv || argUsesFVar targets y || codeNeedsMaterialization env targets k
  | .setTag fv _ k _ =>
    targets.contains fv || codeNeedsMaterialization env targets k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    codeNeedsMaterialization env targets k
  | .jp decl k =>
    codeNeedsMaterialization env targets decl.value || codeNeedsMaterialization env targets k
  | .jmp _ args =>
    args.any (argUsesFVar targets)
  | .return fv =>
    targets.contains fv
  | .unreach _ => false
  | .cases cs =>
    targets.contains cs.discr ||
    cs.alts.any fun alt =>
      match alt with
      | .ctorAlt _ body _ | .default body | .alt _ _ body _ =>
        codeNeedsMaterialization env targets body

private partial def lowerCode (c : Code .impure) : LowerM Unit := do
  match c with
  | .let decl (.return rv) =>
    let st ← get
    match st.selfLoopBlock?, decl.value with
    | some loopBid, .fap fn args =>
      if fn == st.selfName && decl.fvarId == rv then
        let sig? ← (LeanCompat.lookupImpureSig? fn : CoreM _)
        let mut aRegs : Array VReg := #[]
        match sig? with
        | some sig =>
          for (p, a) in sig.params.zip args do
            if !p.type.isVoid then
              aRegs := aRegs.push (← argToVReg a)
        | none =>
          for a in args do
            aRegs := aRegs.push (← argToVReg a)
        finishBlock (.jmp loopBid aRegs)
        return
    | _, _ => pure ()
    lowerLetValue decl (decl.fvarId == rv)
    recordPubLetIfPure decl
    if let some plan := (← get).unboxCalleePlan? then
      let ptr ← materializeUnboxRetExpr plan rv
      emitScopeExitSecretWipes
      finishBlock (.ret (some ptr))
    else
      let r ← lookupFVar rv
      emitScopeExitSecretWipes
      finishBlock (.ret (some r))
  | .let decl k =>
    let env := (← get).env
    let needsMat :=
      match decl.value with
      | .lit (.str _) | .fap _ #[] _ =>
        codeNeedsMaterialization env #[decl.fvarId] k
      | _ => true
    lowerLetValue decl needsMat
    recordPubLetIfPure decl
    lowerCode k
  | .sset fv i offset y ty k _ =>
    if !(← get).unboxCalleePlan?.any (·.elidedScalarWrites.contains fv) then
      let base ← lookupFVar fv
      let val ← lookupFVar y
      let w := widthOfImpureType ty
      pushInstr (.store w base (Int32.ofInt (Int.ofNat (8 + 8 * i + offset))) val)
    lowerCode k
  | .uset fv i y k _ =>
    if !(← get).unboxCalleePlan?.any (·.elidedScalarWrites.contains fv) then
      let base ← lookupFVar fv
      let val ← lookupFVar y
      pushInstr (.store .w64 base (Int32.ofInt (Int.ofNat (8 + 8 * i))) val)
    lowerCode k
  | .oset fv i y k _ =>
    let base ← lookupFVar fv
    let val ← argToVReg y
    pushInstr (.store .w64 base (Int32.ofInt (Int.ofNat (8 + 8 * i))) val)
    lowerCode k
  | .setTag fv cidx k _ =>
    let base ← lookupFVar fv
    let tagReg ← emitConst (UInt64.ofNat cidx)
    pushInstr (.store .w8 base 7 tagReg)
    lowerCode k
  | .inc fv n check persistent k _ =>
    if !persistent && !(← get).unboxVirtVars.contains fv then
      if (← lookupStackCtor? fv).isNone && !(← isUnmaterializedLazyStr fv) then
        let v ← lookupFVar fv
        emitInc v n check
    lowerCode k
  | .dec fv _ check persistent _ k _ =>
    if !persistent && !(← get).unboxVirtVars.contains fv then
      if let some (_, info, totalBytes, isSec) ← lookupStackCtor? fv then
        let base ← lookupFVar fv
        let wipeInfo? := (← get).secretWipeMap[fv]?
        let secretKids : Array (Nat × Name × Option CtorInfo) :=
          match wipeInfo? with
          | some (.single cw) => cw.secretChildren
          | some (.multi _ _ refCtors) | some (.container _ refCtors) =>
            (refCtors.find? (·.info.name == info.name)).map (·.secretChildren) |>.getD #[]
          | some (.array ..) | none => #[]
        if !secretKids.isEmpty then
          emitReleaseSecretCtorObjs base info secretKids
        else
          for i in [0 : info.size] do
            let child ← emitLoad .w64 base (Int32.ofInt (Int.ofNat (8 + 8 * i)))
            emitDec child true
        if isSec || wipeInfo?.isSome then
          emitSecretStackWipe fv base totalBytes
      else if let some wipeInfo := (← get).secretWipeMap[fv]? then
        let v ← lookupFVar fv
        emitHeapSecretWipe v wipeInfo (alreadyReleasedObjs := false)
      else if !(← isUnmaterializedLazyStr fv) then
        let v ← lookupFVar fv
        emitDec v check
    lowerCode k
  | .del fv k _ =>
    let stDel ← get
    if !stDel.unboxVirtVars.contains fv && !stDel.unboxKnownErased.contains fv then
      if let some (_, _, totalBytes, isSec) ← lookupStackCtor? fv then
        if isSec then
          let base ← lookupFVar fv
          emitSecretStackWipe fv base totalBytes
      else if let some wipeInfo := (← get).secretWipeMap[fv]? then
        let v ← lookupFVar fv
        emitHeapSecretWipe v wipeInfo (alreadyReleasedObjs := true)
      else if !(← isUnmaterializedLazyStr fv) then
        let v ← lookupFVar fv
        emitDel v
    lowerCode k
  | .jp decl k =>
    let jpBid ← freshBlockId
    let mut jpParams : Array VReg := #[]
    for p in decl.params do
      let pv ← freshVReg
      bindFVar p.fvarId pv p.type
      if LeanCompat.isUniqueParam p then
        modify fun st =>
          if st.trackUnique && !st.nonUniqueFVars.contains p.fvarId then
            { st with uniqueFVars := st.uniqueFVars.push p.fvarId }
          else st
      jpParams := jpParams.push pv
    modify fun st => { st with jpMap := st.jpMap.push (decl.fvarId, jpBid, decl.params, jpParams) }
    -- Save current active block cursor while lowering the join point body
    let savedBlk := (← get).curBlock
    let savedParams := (← get).curParams
    let savedInstrs := (← get).curInstrs
    startBlock jpBid jpParams
    lowerCode decl.value
    -- Restore cursor and continue lowering `k`
    modify fun st => { st with curBlock := savedBlk, curParams := savedParams, curInstrs := savedInstrs }
    lowerCode k
  | .jmp fv args =>
    let (bid, jpDeclParams, _) ← lookupJp fv
    let stJmp ← get
    let mut aRegs : Array VReg := #[]
    for h : i in 0...args.size do
      let a := args[i]
      let p? := jpDeclParams[i]?
      let isKnownShared := p?.any fun p => stJmp.unboxKnownShared.contains p.fvarId
      let isUnboxedJp := match stJmp.unboxCalleePlan?, p? with
        | some plan, some p => plan.unboxedJpParams.contains p.fvarId
        | _, _ => false
      if isKnownShared then
        aRegs := aRegs.push (← emitConst 1)
      else if isUnboxedJp then
        let some plan := stJmp.unboxCalleePlan? | throw "missing unboxCalleePlan in jmp"
        match a with
        | .fvar argFv =>
          aRegs := aRegs.push (← materializeUnboxRetExpr plan argFv)
        | _ => throw s!"expected fvar argument for unboxedJpParam in jmp {fv.name}"
      else
        aRegs := aRegs.push (← argToVReg a)
    finishBlock (.jmp bid aRegs)
  | .return fv =>
    if let some plan := (← get).unboxCalleePlan? then
      let ptr ← materializeUnboxRetExpr plan fv
      emitScopeExitSecretWipes
      finishBlock (.ret (some ptr))
    else
      let rv ← lookupFVar fv
      emitScopeExitSecretWipes
      finishBlock (.ret (some rv))
  | .unreach _ =>
    pushInstr (.call none "lean_internal_panic_unreachable" #[])
    pushInstr (.trap "unreach")
    finishBlock (.ret none)
  | .cases cs =>
    if (← get).unboxKnownShared.contains cs.discr then
      if let some (_, trueBr) := splitBoolCasesImpure cs then
        lowerCode trueBr
        return
    let discr ←
      if let some (cid, tagIdx) := (← get).unboxOptionTags[cs.discr]? then
        let some uc := (← get).unboxByCallId[cid]?
          | throw s!"missing unboxByCallId for optionTag {cs.discr.name}"
        let uLayout := computeUnboxStructLayout uc.shape
        let callPtr ← lookupFVar cid
        emitLoad .w8 callPtr uLayout.offsets[tagIdx]!
      else do
        let discrRaw ← lookupFVar cs.discr
        let discrTy ← lookupFVarType cs.discr
        if discrTy.isObj then
          emitObjTag discrRaw discrTy
        else
          pure discrRaw
    -- Save current block cursor before lowering alternative bodies
    let savedBlk := (← get).curBlock
    let savedParams := (← get).curParams
    let savedInstrs := (← get).curInstrs
    let mut defaultBid? : Option BlockId := none
    let mut ctorAlts : Array (Nat × BlockId) := #[]
    for alt in cs.alts do
      match alt with
      | .ctorAlt info body _ =>
        let bid ← freshBlockId
        startBlock bid
        lowerCode body
        ctorAlts := ctorAlts.push (info.cidx, bid)
      | .default body =>
        let bid ← freshBlockId
        startBlock bid
        lowerCode body
        defaultBid? := some bid
      | .alt _ _ _ _ => throw "pure alt encountered in impure LCNF"
    let (testAlts, fallbackBid) ←
      match defaultBid? with
      | some b => pure (ctorAlts, b)
      | none =>
        if ctorAlts.size > 0 then
          let lastBid := ctorAlts[ctorAlts.size - 1]!.2
          pure (ctorAlts.pop, lastBid)
        else
          let b ← freshBlockId
          startBlock b
          pushInstr (.trap "cases_exhausted")
          finishBlock (.ret none)
          pure (#[], b)
    -- Restore dispatch block cursor and emit branch cascade
    modify fun st => { st with curBlock := savedBlk, curParams := savedParams, curInstrs := savedInstrs }
    let isPubBranch := (← get).fnSecret && (← get).pubFVars.contains cs.discr
    if testAlts.isEmpty then
      finishBlock (.jmp fallbackBid #[])
    else
      for h : idx in 0...testAlts.size do
        let (cidx, tgtBid) := testAlts[idx]
        let isLast := idx + 1 == testAlts.size
        let nextElse ← if isLast then pure fallbackBid else freshBlockId
        let kReg ← emitConst (UInt64.ofNat cidx)
        let cmpReg ← emitBin .eq discr kReg
        finishBlock (.br cmpReg tgtBid #[] nextElse #[] isPubBranch)
        if !isLast then
          startBlock nextElse
where
  recordPubLetIfPure (decl : LetDecl .impure) : LowerM Unit := do
    let st ← get
    if !st.fnSecret then return
    let isPubFVar (x : FVarId) : Bool := st.pubFVars.contains x
    let isPubArg : Arg .impure → Bool
      | .fvar x => isPubFVar x
      | .erased | .type .. => true
    let isPub := match decl.value with
      | .lit .. | .erased => true
      | .fvar x _ | .box _ x _ | .unbox x _ | .isShared x _ => isPubFVar x
      | .oproj _ x _ | .uproj _ x _ | .sproj _ _ x _ =>
        isPubFVar x && !st.secretWipeMap.contains x
      | .ctor info args _ =>
        !LeanCompat.isSecretCtor st.env info.name && args.all isPubArg
      | .fap fn args _ =>
        !LeanCompat.isSecretDecl st.env fn && args.all isPubArg
      | _ => false
    if isPub then
      modify fun (s : LowerState) => { s with pubFVars := s.pubFVars.push decl.fvarId }
  emitReleaseSecretCtorObjs (v : VReg) (info : CtorInfo)
      (secretChildren : Array (Nat × Name × Option CtorInfo)) : LowerM Unit := do
    let mut handledSlots : Array Nat := #[]
    for (slotIdx, _, leafChildInfo?) in secretChildren do
      handledSlots := handledSlots.push slotIdx
      let off : Int32 := Int32.ofInt (Int.ofNat (8 + 8 * slotIdx))
      let child ← emitLoad .w64 v off
      match leafChildInfo? with
      | some childInfo =>
        let rc32 ← emitLoad .w32 child 0
        let one ← emitConst 1
        let isExcl ← emitBin .eq rc32 one
        let thenBid ← freshBlockId
        let elseBid ← freshBlockId
        let joinBid ← freshBlockId
        finishBlock (.br isExcl thenBid #[] elseBid #[] true)
        startBlock thenBid
        for ci in [0 : childInfo.size] do
          let cObj ← emitLoad .w64 child (Int32.ofInt (Int.ofNat (8 + 8 * ci)))
          emitDec cObj true
        let childPayload := 8 * (childInfo.size + childInfo.usize) + childInfo.ssize
        if childPayload > 0 then
          pushInstr (.memZero child childPayload 8)
        pushInstr (.call none "lean_free_object" #[child])
        finishBlock (.jmp joinBid #[])
        startBlock elseBid
        emitDec child false
        finishBlock (.jmp joinBid #[])
        startBlock joinBid
      | none =>
        emitDec child true
      let boxZero ← emitConst 1
      pushInstr (.store .w64 v off boxZero)
    for i in [0 : info.size] do
      if !handledSlots.contains i then
        let child ← emitLoad .w64 v (Int32.ofInt (Int.ofNat (8 + 8 * i)))
        emitDec child true
  emitHeapSecretCtorWipe (v : VReg) (cw : LeanCompat.SecretCtorWipeCompat)
      (alreadyReleasedObjs : Bool) : LowerM Unit := do
    let info := cw.info
    if !alreadyReleasedObjs && info.size > 0 then
      emitReleaseSecretCtorObjs v info cw.secretChildren
    let payloadBytes := 8 * (info.size + info.usize) + info.ssize
    if payloadBytes > 0 then
      -- Explicit zero-stores directly at `[v + 8 .. v + 8 + payloadBytes)` before `lean_free_object`,
      -- matching `lean_wipe_free_ctor` so `lean-bincheck` tracks every wiped byte via `objPtr`.
      pushInstr (.memZero v payloadBytes 8)
    pushInstr (.call none "lean_free_object" #[v])
  emitHeapSecretWipe (v : VReg) (wipeInfo : LeanCompat.SecretWipeInfoCompat)
      (alreadyReleasedObjs : Bool) : LowerM Unit := do
    match wipeInfo with
    | .single cw =>
      emitHeapSecretCtorWipe v cw alreadyReleasedObjs
    | .multi _ hasScalar refCtors =>
      if refCtors.isEmpty then return
      let emitSwitch : LowerM Unit := do
        let tag ← emitLoad .w8 v 7
        let joinBid ← freshBlockId
        for h : idx in 0...refCtors.size do
          let cw := refCtors[idx]
          let cidxV ← emitConst (UInt64.ofNat cw.info.cidx)
          let cmp ← emitBin .eq tag cidxV
          let matchBid ← freshBlockId
          let nextBid ← if idx + 1 == refCtors.size then pure joinBid else freshBlockId
          finishBlock (.br cmp matchBid #[] nextBid #[] true)
          startBlock matchBid
          emitHeapSecretCtorWipe v cw alreadyReleasedObjs
          finishBlock (.jmp joinBid #[])
          if idx + 1 < refCtors.size then
            startBlock nextBid
        startBlock joinBid
      if hasScalar then
        let isScal ← emitIsScalar v
        let zeroV ← emitConst 0
        let isRef ← emitBin .eq isScal zeroV
        emitIfDo isRef true emitSwitch
      else
        emitSwitch
    | .container hasScalar refCtors =>
      if alreadyReleasedObjs then
        pushInstr (.call none "lean_free_object" #[v])
      else
        let emitBody : LowerM Unit := do
          let rc32 ← emitLoad .w32 v 0
          let one ← emitConst 1
          let isExcl ← emitBin .eq rc32 one
          let exclBid ← freshBlockId
          let sharedBid ← freshBlockId
          let doneBid ← freshBlockId
          finishBlock (.br isExcl exclBid #[] sharedBid #[] true)
          startBlock exclBid
          if refCtors.isEmpty then
            emitDec v false
            finishBlock (.jmp doneBid #[])
          else
            let tag ← emitLoad .w8 v 7
            let defaultBid ← freshBlockId
            for h : idx in 0...refCtors.size do
              let cw := refCtors[idx]
              let cidxV ← emitConst (UInt64.ofNat cw.info.cidx)
              let cmp ← emitBin .eq tag cidxV
              let matchBid ← freshBlockId
              let nextBid ← if idx + 1 == refCtors.size then pure defaultBid else freshBlockId
              finishBlock (.br cmp matchBid #[] nextBid #[] true)
              startBlock matchBid
              emitReleaseSecretCtorObjs v cw.info cw.secretChildren
              pushInstr (.call none "lean_free_object" #[v])
              finishBlock (.jmp doneBid #[])
              if idx + 1 < refCtors.size then
                startBlock nextBid
            startBlock defaultBid
            emitDec v false
            finishBlock (.jmp doneBid #[])
          startBlock sharedBid
          emitDec v false
          finishBlock (.jmp doneBid #[])
          startBlock doneBid
        if hasScalar then
          let isScal ← emitIsScalar v
          let zeroV ← emitConst 0
          let isRef ← emitBin .eq isScal zeroV
          emitIfDo isRef true emitBody
        else
          emitBody
    | .array _ leafElemInfo? =>
      if alreadyReleasedObjs then
        pushInstr (.call none "lean_free_object" #[v])
      else
        let rc32 ← emitLoad .w32 v 0
        let one ← emitConst 1
        let isExcl ← emitBin .eq rc32 one
        let exclBid ← freshBlockId
        let sharedBid ← freshBlockId
        let doneBid ← freshBlockId
        finishBlock (.br isExcl exclBid #[] sharedBid #[] true)
        startBlock exclBid
        match leafElemInfo? with
        | some childInfo =>
          let n ← emitLoad .w64 v 8
          let zero ← emitConst 0
          let hdrBid ← freshBlockId
          let bodyBid ← freshBlockId
          let afterBid ← freshBlockId
          let idxReg ← freshVReg
          finishBlock (.jmp hdrBid #[zero])
          startBlock hdrBid #[idxReg]
          let cond ← emitBin .ult idxReg n
          finishBlock (.br cond bodyBid #[] afterBid #[] true)
          startBlock bodyBid
          let three ← emitConst 3
          let byteOff ← emitBin .shl idxReg three
          let elemPtr ← emitBin .add v byteOff
          let child ← emitLoad .w64 elemPtr 24
          let crc32 ← emitLoad .w32 child 0
          let cExcl ← emitBin .eq crc32 one
          let cWipeBid ← freshBlockId
          let cDecBid ← freshBlockId
          let cJoinBid ← freshBlockId
          finishBlock (.br cExcl cWipeBid #[] cDecBid #[] true)
          startBlock cWipeBid
          for ci in [0 : childInfo.size] do
            let cObj ← emitLoad .w64 child (Int32.ofInt (Int.ofNat (8 + 8 * ci)))
            emitDec cObj true
          let childPayload := 8 * (childInfo.size + childInfo.usize) + childInfo.ssize
          if childPayload > 0 then
            pushInstr (.memZero child childPayload 8)
          pushInstr (.call none "lean_free_object" #[child])
          finishBlock (.jmp cJoinBid #[])
          startBlock cDecBid
          emitDec child false
          finishBlock (.jmp cJoinBid #[])
          startBlock cJoinBid
          let boxZero ← emitConst 1
          pushInstr (.store .w64 elemPtr 24 boxZero)
          let nextIdx ← emitBin .add idxReg one
          finishBlock (.jmp hdrBid #[nextIdx])
          startBlock afterBid
          emitDec v false
          finishBlock (.jmp doneBid #[])
        | none =>
          emitDec v false
          finishBlock (.jmp doneBid #[])
        startBlock sharedBid
        emitDec v false
        finishBlock (.jmp doneBid #[])
        startBlock doneBid
  emitSecretStackWipe (fv : FVarId) (base : VReg) (totalBytes : Nat) : LowerM Unit := do
    pushInstr (.memZero base totalBytes)
    let st ← get
    if !st.wipedStackFVars.contains fv then
      modify fun s => { s with wipedStackFVars := s.wipedStackFVars.push fv }
      if let some hook := st.wipeHook? then
        let payloadBytes := if totalBytes >= 8 then totalBytes - 8 else totalBytes
        if payloadBytes > 0 then
          let szV ← emitConst (UInt64.ofNat payloadBytes)
          pushInstr (.call none hook #[szV])
  emitScopeExitSecretWipes : LowerM Unit := do
    let st ← get
    for (fv, slotId, _, totalBytes, isSec) in st.stackCtorMap do
      if isSec then
        let ptr ← freshVReg
        pushInstr (.stackAddr ptr slotId)
        emitSecretStackWipe fv ptr totalBytes

/-- Order basic blocks in Reverse Post-Order (RPO) from entry block `0`, keeping `block 0` at index 0. -/
private partial def orderBlocksRPO (blocks : Array Block) : Array Block := Id.run do
  if blocks.size <= 1 then return blocks
  let findBlock (bid : BlockId) : Option Block := blocks.find? (·.id == bid)
  let rec dfs (bid : BlockId) (visited : Array BlockId) (post : Array Block) :
      Array BlockId × Array Block :=
    if visited.contains bid then (visited, post)
    else
      let visited := visited.push bid
      match findBlock bid with
      | none => (visited, post)
      | some blk =>
        let (visited, post) := blk.term.succs.foldl (init := (visited, post)) fun (v, p) s =>
          dfs s v p
        (visited, post.push blk)
  let (_, post) := dfs 0 #[] #[]
  return post.reverse

/-- Collect `FVarId`s that appear in `.inc` or aliasing/sharing operations so uniqueness fast paths
    only fire on variables guaranteed exclusive (`m_rc == 1`). -/
private partial def collectNonUniqueFVars (c : Code .impure) (acc : FVarIdSet := {}) : FVarIdSet :=
  match c with
  | .inc fv _ _ _ k _ => collectNonUniqueFVars k (acc.insert fv)
  | .let decl k =>
    let acc := match decl.value with
      | .fvar fv _ => acc.insert fv
      | .isShared fv _ => acc.insert fv
      | .ctor _ args _ | .pap _ args _ =>
        args.foldl (fun s a => match a with | .fvar x => s.insert x | _ => s) acc
      | .reuse fv _ _ args _ =>
        args.foldl (fun s a => match a with | .fvar x => s.insert x | _ => s) (acc.insert fv)
      | _ => acc
    collectNonUniqueFVars k acc
  | .jp decl k =>
    collectNonUniqueFVars k (collectNonUniqueFVars decl.value acc)
  | .cases cs =>
    cs.alts.foldl (init := acc) fun s alt =>
      match alt with
      | .ctorAlt _ body _ | .default body | .alt _ _ body _ => collectNonUniqueFVars body s
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ | .setTag _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ =>
    collectNonUniqueFVars k acc
  | .jmp _ _ | .return _ | .unreach _ => acc

private def packCallerUnboxMaps (ucalls : Array LeanCompat.CallerUnboxCallCompat) :
    Std.HashMap FVarId LeanCompat.CallerUnboxCallCompat ×
    FVarIdSet ×
    Std.HashMap FVarId (FVarId × Nat) ×
    FVarIdSet ×
    FVarIdSet ×
    Std.HashMap FVarId (FVarId × Nat) := Id.run do
  let mut byCallId : Std.HashMap FVarId LeanCompat.CallerUnboxCallCompat := {}
  let mut virtVars : FVarIdSet := {}
  let mut leafReads : Std.HashMap FVarId (FVarId × Nat) := {}
  let mut knownShared : FVarIdSet := {}
  let mut knownErased : FVarIdSet := {}
  let mut optionTags : Std.HashMap FVarId (FVarId × Nat) := {}
  for uc in ucalls do
    byCallId := byCallId.insert uc.callLetId uc
    for fv in uc.virtVars do
      virtVars := virtVars.insert fv
    for (fv, leafIdx) in uc.leafReads do
      leafReads := leafReads.insert fv (uc.callLetId, leafIdx)
    for fv in uc.knownShared do
      knownShared := knownShared.insert fv
    for fv in uc.knownErased do
      knownErased := knownErased.insert fv
    for (fv, tagIdx) in uc.optionTagLeaves do
      optionTags := optionTags.insert fv (uc.callLetId, tagIdx)
  return (byCallId, virtVars, leafReads, knownShared, knownErased, optionTags)

/-- Lower a single `LCNF.Decl .impure` into a `LowIR.Func`. -/
def lowerImpureDecl (decl : Decl .impure) (overrideSymbol? : Option String := none)
    (overrideExported? : Option Bool := none) (wipeHook? : Option String := none)
    (unboxCalleePlan? : Option LeanCompat.CalleeUnboxPlanCompat := none) :
    CoreM (Except String LowIR.Func) := do
  let env ← getEnv
  let opts ← getOptions
  let code ←
    match decl.value with
    | .code c => pure c
    | .extern _ => return .error s!"{decl.name} is an extern declaration (no LCNF body)"
  let isSec := LeanCompat.isSecretDecl env decl.name
  let pubFlags? ← if isSec then LeanCompat.getSecretParamPub? decl.name else pure none
  let secretWipeMap ←
    if isSec || !isBoxedName decl.name then
      LeanCompat.collectSecretWipeMapCompat decl code
    else
      pure {}
  let mut initPubFVars : Array FVarId := #[]
  if isSec then
    for h : i in 0...decl.params.size do
      let p := decl.params[i]
      if p.type.isErased || (pubFlags?.bind (·[i]?)).getD false then
        initPubFVars := initPubFVars.push p.fvarId
  let trackUnique := !isBoxedName decl.name && !LeanCompat.isUniquenessFailed env decl.name
  let nonUniqueFVars := if trackUnique then collectNonUniqueFVars code else {}
  let mut initUniqueFVars : Array FVarId := #[]
  if trackUnique then
    for p in decl.params do
      if LeanCompat.isUniqueParam p && !nonUniqueFVars.contains p.fvarId then
        initUniqueFVars := initUniqueFVars.push p.fvarId
  let psNoVoid := decl.params.filter (!·.type.isVoid)
  let useBoxedArrayAbi := psNoVoid.size > 16 && isBoxedName decl.name
  let allowUnbox := !useBoxedArrayAbi && canDeclUseUnboxScalars env opts decl
  let activeCalleePlan? := if allowUnbox then unboxCalleePlan? else none
  let activeCallerCalls : Array LeanCompat.CallerUnboxCallCompat :=
    if !allowUnbox then
      #[]
    else
      match activeCalleePlan? with
      | some p => p.callerCalls.filter (fun uc => isSafeUnboxCallee env uc.calleeName)
      | none => (LeanCompat.analyzeCallerUnboxCallsCompat env decl).filter (fun uc => isSafeUnboxCallee env uc.calleeName)
  let (unboxByCallId, unboxVirtVars, unboxLeafReads, unboxKnownShared, unboxKnownErased, unboxOptionTags) :=
    packCallerUnboxMaps activeCallerCalls
  let useTco := !useBoxedArrayAbi && !psNoVoid.isEmpty && hasSelfTailCall decl.name code
  let initSt : LowerState := {
    env
    selfName := decl.name
    selfLoopBlock? := if useTco then some 1 else none
    fnSecret := isSec
    wipeHook? := wipeHook?
    secretWipeMap
    pubFVars := initPubFVars
    trackUnique
    nonUniqueFVars
    uniqueFVars := initUniqueFVars
    unboxCalleePlan? := activeCalleePlan?
    unboxByCallId
    unboxVirtVars
    unboxLeafReads
    unboxKnownShared
    unboxKnownErased
    unboxOptionTags
    nextBlock := if useTco then 2 else 1
  }
  let (res, st) ← ((do
    if useBoxedArrayAbi then
      let argsPtr ← freshVReg
      startBlock 0 #[]
      for h : i in 0...psNoVoid.size do
        let p := psNoVoid[i]
        let pv ← emitLoad .w64 argsPtr (Int32.ofInt (Int.ofNat (8 * i)))
        bindFVar p.fvarId pv p.type
      lowerCode code
      return #[argsPtr]
    else
      let mut ps : Array VReg := #[]
      for _ in psNoVoid do
        ps := ps.push (← freshVReg)
      -- Also bind any erased `void` params to dummy 1 so FVar lookups never fail
      for p in decl.params do
        if p.type.isVoid then
          let dummy ← emitConst 1
          bindFVar p.fvarId dummy p.type
      -- Zero-extend incoming narrow scalar parameters (`uint8_t`/`uint16_t`/`uint32_t`) at entry
      -- because SysV AMD64 and AAPCS64 leave upper register bits undefined when called from C/Clang.
      let mut cleanPs : Array VReg := #[]
      for (p, vr) in psNoVoid.zip ps do
        let pw : Width := widthOfImpureType p.type
        if pw == Width.w64 || pw.isFloat then
          cleanPs := cleanPs.push vr
        else
          let zv ← emitUn (.zext pw) vr
          cleanPs := cleanPs.push zv
      if useTco then
        let mut loopPs : Array VReg := #[]
        for p in psNoVoid do
          let lv ← freshVReg
          bindFVar p.fvarId lv p.type
          loopPs := loopPs.push lv
        finishBlock (.jmp 1 cleanPs)
        startBlock 1 loopPs
        lowerCode code
      else
        for (p, vr) in psNoVoid.zip cleanPs do
          bindFVar p.fvarId vr p.type
        lowerCode code
      return ps
  ).run).run initSt
  match res with
  | .error e => return .error e
  | .ok params =>
    let ordered := orderBlocksRPO st.blocks
    let defaultSym :=
      let base := LeanCompat.symbolNameOf env decl.name
      if activeCalleePlan?.isSome then base ++ "___unbox" else base
    let sym := overrideSymbol?.getD defaultSym
    let exp := overrideExported?.getD true
    let rawParamTys := if useBoxedArrayAbi then #[ValTy.int] else psNoVoid.map (fun p => valTyOfImpureType p.type)
    let paramTys := if rawParamTys.any ValTy.isFloat then rawParamTys else #[]
    let retTy := match activeCalleePlan? with
      | some p => (computeUnboxStructLayout p.shape).retValTy
      | none   => valTyOfImpureType decl.type
    let fnName := if activeCalleePlan?.isSome then decl.name.toString ++ "___unbox" else decl.name.toString
    let mut secretParams : Array VReg := #[]
    let mut secretPtrParams : Array VReg := #[]
    if isSec && !useBoxedArrayAbi then
      let mut nonVoidIdx := 0
      for h : origIdx in 0...decl.params.size do
        let p := decl.params[origIdx]
        if p.type.isVoid then continue
        if let some vr := params[nonVoidIdx]? then
          let isPub := p.type.isErased || (pubFlags?.bind (·[origIdx]?)).getD false
          if !isPub then
            if p.type.isObj then
              secretPtrParams := secretPtrParams.push vr
            else
              secretParams := secretParams.push vr
        nonVoidIdx := nonVoidIdx + 1
    return .ok {
      name := fnName
      symbol := sym
      exported := exp
      params
      paramTys
      retTy
      stackSlots := st.stackSlots
      blocks := ordered
      secret := isSec
      secretParams
      secretPtrParams
      noAlloc := isSec
    }

/-- Synthesize the thin exported `<sym>` ABI wrapper around `<sym>___unbox`, packing the returned
    C struct into a boxed `lean_object*`. -/
private def buildUnboxBoxedWrapperFunc (decl : Decl .impure) (baseSym : String)
    (unboxFn : LowIR.Func) (shape : LeanCompat.UnboxReturnShapeCompat) :
    CoreM (Except String LowIR.Func) := do
  let env ← getEnv
  let psNoVoid := decl.params.filter (!·.type.isVoid)
  let uLayout := computeUnboxStructLayout shape
  let initSt : LowerState := {
    env
    selfName := decl.name
    fnSecret := false
    nextBlock := 1
  }
  let (res, st) ← ((do
    let mut ps : Array VReg := #[]
    for _ in psNoVoid do
      ps := ps.push (← freshVReg)
    let mut cleanPs : Array VReg := #[]
    for (p, vr) in psNoVoid.zip ps do
      let pw := widthOfImpureType p.type
      if pw == Width.w64 || pw.isFloat then
        cleanPs := cleanPs.push vr
      else
        cleanPs := cleanPs.push (← emitUn (.zext pw) vr)
    let structPtr ← emitCallTyped unboxFn.symbol cleanPs unboxFn.paramTys uLayout.retValTy
    let (boxedObj, _) ← emitUnboxPackAlloc uLayout shape structPtr 0
    finishBlock (.ret (some boxedObj))
    return ps
  ).run).run initSt
  match res with
  | .error e => return .error e
  | .ok params =>
    return .ok {
      name := decl.name.toString
      symbol := baseSym
      exported := true
      params
      paramTys := unboxFn.paramTys
      retTy := valTyOfImpureType decl.type
      stackSlots := st.stackSlots
      blocks := orderBlocksRPO st.blocks
      secret := false
      noAlloc := false
    }

/-- Check whether `decl` is eligible for `unboxReturnExt` `<sym>___unbox` emission, enforcing
    strict `@[secret]` / `@*` cell preservation. -/
def getSafeCalleeUnboxPlan? (decl : Decl .impure) :
    CoreM (Option LeanCompat.CalleeUnboxPlanCompat) := do
  let env ← getEnv
  let opts ← getOptions
  let .code _ := decl.value | return none
  if !canDeclUseUnboxScalars env opts decl then
    return none
  let some uplan := LeanCompat.buildCalleeUnboxPlanCompat? env decl | return none
  for (_, fwdFn) in uplan.forwardedCalls do
    if !isSafeUnboxCallee env fwdFn then return none
  for uc in uplan.callerCalls do
    if !isSafeUnboxCallee env uc.calleeName then return none
  return some uplan

/-- Lower `decl` into `[<sym>___unbox, <sym>]` (or `[<sym>___unbox]` when `skipBoxed = true`)
    when registered in `unboxReturnExt`, or `[<sym>]` otherwise. -/
def lowerImpureDeclWithUnbox (decl : Decl .impure) (wipeHook? : Option String := none)
    (skipBoxed : Bool := false) : CoreM (Except String (Array LowIR.Func)) := do
  let env ← getEnv
  let sym := LeanCompat.symbolNameOf env decl.name
  match ← getSafeCalleeUnboxPlan? decl with
  | some uplan =>
    let unboxSym := sym ++ "___unbox"
    match ← lowerImpureDecl decl (overrideSymbol? := some unboxSym)
        (overrideExported? := some true) (wipeHook? := wipeHook?)
        (unboxCalleePlan? := some uplan) with
    | .error e => return .error e
    | .ok unboxFn =>
      if skipBoxed then
        return .ok #[unboxFn]
      else
        match ← buildUnboxBoxedWrapperFunc decl sym unboxFn uplan.shape with
        | .ok wrapFn => return .ok #[unboxFn, wrapFn]
        | .error e => return .error e
  | none =>
    match ← lowerImpureDecl decl (wipeHook? := wipeHook?) with
    | .ok fn => return .ok #[fn]
    | .error e => return .error e

/-- Compile a single Lean declaration in the current `Environment` directly to `LowIR.Func`. -/
def compileEnvDeclToLowIR (declName : Name) : CoreM (Except String LowIR.Func) := do
  let some d ← LeanCompat.getOrCompileImpureDecl declName
    | return .error s!"no LCNF.Decl .impure found for {declName}"
  lowerImpureDecl d

/-! ## Whole-Module Compilation (`SimpleGroundExpr`, Closed Terms, & `initialize_<Mod>`) -/

private def pushU8LE (a : Array UInt8) (v : Nat) : Array UInt8 :=
  a.push (UInt8.ofNat (v &&& 0xFF))

private def pushU16LE (a : Array UInt8) (v : Nat) : Array UInt8 :=
  pushU8LE (pushU8LE a v) (v >>> 8)

private def pushU32LE (a : Array UInt8) (v : Nat) : Array UInt8 :=
  pushU16LE (pushU16LE a v) (v >>> 16)

private def pushU64LE (a : Array UInt8) (v : UInt64) : Array UInt8 :=
  let n := v.toNat
  pushU32LE (pushU32LE a n) (n >>> 32)

/-- Build the 8-byte persistent non-heap `lean_object` header (`m_rc = 0`, `m_cs_sz`, `m_other`, `m_tag`). -/
private def mkStaticHeader (csSz other tag : Nat) : Array UInt8 :=
  let a := pushU32LE #[] 0
  let a := pushU16LE a csSz
  let a := pushU8LE a other
  pushU8LE a tag

private def resolveGroundValueSym (env : Environment) (decl : Name) : String := Id.run do
  let mut cur := decl
  for _ in [0:32] do
    if let some (.reference r) := getSimpleGroundExpr env cur then
      cur := r
    else
      break
  return LeanCompat.symbolNameOf env cur ++ "_value"

private def appendGroundArg (env : Environment) (buf : Array UInt8) (relocs : Array DataReloc)
    (arg : SimpleGroundArg) : Array UInt8 × Array DataReloc :=
  match arg with
  | .tagged val =>
    (pushU64LE buf (UInt64.ofNat ((val <<< 1) ||| 1)), relocs)
  | .reference refDecl =>
    let off := buf.size
    (pushU64LE buf 0, relocs.push { offset := off, symbol := resolveGroundValueSym env refDecl })
  | .rawReference sym =>
    let off := buf.size
    (pushU64LE buf 0, relocs.push { offset := off, symbol := sym })

/-- Lower a `SimpleGroundExpr` declaration into static persistent `GlobalDef`s matching `EmitC.lean`. -/
private partial def lowerSimpleGroundDecl (env : Environment) (declName : Name)
    (ground : SimpleGroundExpr) : CoreM (Array GlobalDef) := do
  let baseSym := LeanCompat.symbolNameOf env declName
  let valSym := baseSym ++ "_value"
  let isClosed := isClosedTermName env declName
  let mut out : Array GlobalDef := #[]

  let buildCtor (cidx : Nat) (objArgs : Array SimpleGroundArg) (usizeArgs : Array UInt64)
      (scalarArgs : Array UInt8) : ByteArray × Array DataReloc := Id.run do
    let totalSz := 8 + 8 * objArgs.size + 8 * usizeArgs.size + scalarArgs.size
    let mut b := mkStaticHeader totalSz objArgs.size cidx
    let mut rs : Array DataReloc := #[]
    for oa in objArgs do
      let (b', rs') := appendGroundArg env b rs oa
      b := b'; rs := rs'
    for u in usizeArgs do
      b := pushU64LE b u
    b := b ++ scalarArgs
    return (ByteArray.mk b, rs)

  let emitNameAux (args : Array (Name × UInt64)) : Array GlobalDef × ByteArray × Array DataReloc := Id.run do
    let mut auxGlobals : Array GlobalDef := #[]
    let mut prevSym? : Option String := none
    let mut lastBytes := ByteArray.empty
    let mut lastRelocs : Array DataReloc := #[]
    for h : i in 0...args.size do
      let (ref, hash) := args[i]
      let hashBytes := pushU64LE #[] hash
      let parentArg : SimpleGroundArg :=
        match prevSym? with
        | none => .tagged 0
        | some ps => .rawReference ps
      let (bs, rs) := buildCtor 1 #[parentArg, .reference ref] #[] hashBytes
      if i + 1 == args.size then
        lastBytes := bs; lastRelocs := rs
      else
        let auxSym := s!"{valSym}_aux_{i}"
        auxGlobals := auxGlobals.push {
          name := auxSym, sizeBytes := bs.size, exported := false,
          init := bs, readOnly := rs.isEmpty, align := 8, relocs := rs
        }
        prevSym? := some auxSym
    return (auxGlobals, lastBytes, lastRelocs)

  let targetValSym ← match ground with
    | .reference refDecl =>
      pure (resolveGroundValueSym env refDecl)
    | .ctor cidx objArgs usizeArgs scalarArgs =>
      let (bs, rs) := buildCtor cidx objArgs usizeArgs scalarArgs
      out := out.push {
        name := valSym, sizeBytes := bs.size, exported := false,
        init := bs, readOnly := rs.isEmpty, align := 8, relocs := rs
      }
      pure valSym
    | .string data =>
      let utf8 := data.toUTF8.data
      let sz := utf8.size + 1
      let mut b := mkStaticHeader 0 0 249
      b := pushU64LE b (UInt64.ofNat sz)
      b := pushU64LE b (UInt64.ofNat sz)
      b := pushU64LE b (UInt64.ofNat data.length)
      b := (b ++ utf8).push 0
      out := out.push {
        name := valSym, sizeBytes := b.size, exported := false,
        init := ByteArray.mk b, readOnly := true, align := 8
      }
      pure valSym
    | .pap fn args =>
      let some sig ← LeanCompat.lookupImpureSig? fn
        | throwError s!"ground pap: missing impure signature for {fn}"
      let arity := (sig.params.filter (!·.type.isVoid)).size
      let numFixed := args.size
      let totalSz := 24 + 8 * numFixed
      let mut b := mkStaticHeader totalSz 0 245
      let mut rs : Array DataReloc := #[]
      rs := rs.push { offset := b.size, symbol := LeanCompat.symbolNameOf env fn }
      b := pushU64LE b 0 -- m_fun
      b := pushU16LE b arity
      b := pushU16LE b numFixed
      b := pushU32LE b 0 -- struct padding
      for a in args do
        let (b', rs') := appendGroundArg env b rs a
        b := b'; rs := rs'
      out := out.push {
        name := valSym, sizeBytes := b.size, exported := false,
        init := ByteArray.mk b, readOnly := false, align := 8, relocs := rs
      }
      pure valSym
    | .array elems =>
      let totalSz := 24 + 8 * elems.size
      let mut b := mkStaticHeader totalSz 0 246
      let mut rs : Array DataReloc := #[]
      b := pushU64LE b (UInt64.ofNat elems.size)
      b := pushU64LE b (UInt64.ofNat elems.size)
      for a in elems do
        let (b', rs') := appendGroundArg env b rs a
        b := b'; rs := rs'
      out := out.push {
        name := valSym, sizeBytes := b.size, exported := false,
        init := ByteArray.mk b, readOnly := rs.isEmpty, align := 8, relocs := rs
      }
      pure valSym
    | .byteArray data =>
      let totalSz := 24 + data.size
      let mut b := mkStaticHeader totalSz 1 248
      b := pushU64LE b (UInt64.ofNat data.size)
      b := pushU64LE b (UInt64.ofNat data.size)
      b := b ++ data
      out := out.push {
        name := valSym, sizeBytes := b.size, exported := false,
        init := ByteArray.mk b, readOnly := true, align := 8
      }
      pure valSym
    | .nameMkStr args =>
      let (auxGs, bs, rs) := emitNameAux args
      out := out ++ auxGs
      out := out.push {
        name := valSym, sizeBytes := bs.size, exported := false,
        init := bs, readOnly := rs.isEmpty, align := 8, relocs := rs
      }
      pure valSym

  -- Emit the pointer variable `const lean_object* <baseSym> = &<targetValSym>;`
  out := out.push {
    name := baseSym
    sizeBytes := 8
    exported := !isClosed
    init := ByteArray.mk (pushU64LE #[] 0)
    readOnly := false
    align := 8
    relocs := #[{ offset := 0, symbol := targetValSym }]
  }
  return out

/-- One initialization step executed inside `initialize_<Mod>` matching `EmitC.lean`. -/
private inductive ModInitStep where
  /-- Call an imported module's `initialize_<Imp>(builtin)` and propagate errors. -/
  | importInit (fnSym : String)
  /-- Call an `@[init]` / `@[builtin_init]` `IO Unit` hook and propagate errors. -/
  | ioUnitHook (fnSym : String)
  /-- Call an `@[init fn]` initializer, unbox/persist the IO value into `dstSym`, and propagate errors. -/
  | ioValInit (dstSym : String) (initFnSym : String) (ty : Expr)
  /-- Call `_init_<sym>()` for a 0-arg constant, store into `dstSym`, and persist if boxed. -/
  | pureConst (dstSym : String) (initFnSym : String) (ty : Expr)

/-- Build `initialize_<Mod>(uint8_t builtin)` matching `EmitC.lean`:
    1. Guard check (`if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));`).
    2. Set `_G_initialized = 1` and call `lean_initialize_runtime_module()` (or `lean_initialize()`).
    3. Call each direct imported module's `initialize_<Imp>(builtin)` with error propagation + `lean_dec_ref`.
    4. Run `@[init]` hooks and 0-arg module constant initializers (`lean_mark_persistent` on objects).
    5. Return `lean_io_result_mk_ok(lean_box(0))`. -/
private def buildModuleInitFunc (modName : Name) (initSym : String) (guardSym : String)
    (leanInitFn? : Option String) (steps : Array ModInitStep) : LowIR.Func := Id.run do
  let mut nextV : VReg := 1 -- v0 = builtin (uint8_t)
  let mut nextB : BlockId := 3 -- 0 = entry, 1 = return ok(unit), 2 = init body start
  let mut blocks : Array Block := #[]

  let freshV (n : VReg) : VReg × VReg := (n, n + 1)
  let freshB (n : BlockId) : BlockId × BlockId := (n, n + 1)

  -- Entry block 0: check guard
  let (gAddr, nv) := freshV nextV; nextV := nv
  let (gVal, nv) := freshV nextV; nextV := nv
  blocks := blocks.push {
    id := 0, params := #[]
    instrs := #[.globalAddr gAddr guardSym, .load gVal .w8 gAddr 0]
    term := .br gVal 1 #[] 2 #[] true
  }

  -- Emit inline `lean_dec_ref(res)` + error check blocks for each step
  let mut curBid : BlockId := 2
  let (oneGuard, nv) := freshV nextV; nextV := nv
  let mut curInstrs : Array Instr := #[
    .const oneGuard 1,
    .store .w8 gAddr 0 oneGuard
  ]
  if let some leanInitFn := leanInitFn? then
    curInstrs := curInstrs.push (.call none leanInitFn #[])

  -- Helper: emit error check (`m_tag != 0 => return res`) then `lean_dec_ref(res)` (ST/MT safe)
  for step in steps do
    match step with
    | .importInit fnSym | .ioUnitHook fnSym =>
      let (resV, nv) := freshV nextV; nextV := nv
      let (tagV, nv) := freshV nextV; nextV := nv
      let (errBid, nb) := freshB nextB; nextB := nb
      let (okBid, nb) := freshB nextB; nextB := nb
      let (rcV, nv) := freshV nextV; nextV := nv
      let (rcSext, nv) := freshV nextV; nextV := nv
      let (oneV, nv) := freshV nextV; nextV := nv
      let (gt1V, nv) := freshV nextV; nextV := nv
      let (fastBid, nb) := freshB nextB; nextB := nb
      let (slowChkBid, nb) := freshB nextB; nextB := nb
      let (coldBid, nb) := freshB nextB; nextB := nb
      let (nextBid, nb) := freshB nextB; nextB := nb
      let (rcSub, nv) := freshV nextV; nextV := nv
      let (zeroV, nv) := freshV nextV; nextV := nv
      let (nzV, nv) := freshV nextV; nextV := nv
      let callArgs := match step with | .importInit _ => #[0] | _ => #[]
      curInstrs := curInstrs.push (.call (some resV) fnSym callArgs)
      curInstrs := curInstrs.push (.load tagV .w8 resV 7)
      blocks := blocks.push {
        id := curBid, params := #[], instrs := curInstrs
        term := .br tagV errBid #[] okBid #[] true
      }
      blocks := blocks.push { id := errBid, params := #[], instrs := #[], term := .ret (some resV) }
      blocks := blocks.push {
        id := okBid, params := #[]
        instrs := #[
          .load rcV .w32 resV 0,
          .un rcSext (.sext .w32) rcV,
          .const oneV 1,
          .bin gt1V .sgt rcSext oneV
        ]
        term := .br gt1V fastBid #[] slowChkBid #[] true
      }
      blocks := blocks.push {
        id := fastBid, params := #[]
        instrs := #[.bin rcSub .sub rcV oneV, .store .w32 resV 0 rcSub]
        term := .jmp nextBid #[]
      }
      blocks := blocks.push {
        id := slowChkBid, params := #[]
        instrs := #[.const zeroV 0, .bin nzV .ne rcV zeroV]
        term := .br nzV coldBid #[] nextBid #[] true
      }
      blocks := blocks.push {
        id := coldBid, params := #[]
        instrs := #[.call none "lean_dec_ref_cold" #[resV]]
        term := .jmp nextBid #[]
      }
      curBid := nextBid
      curInstrs := #[]
    | .ioValInit dstSym initFnSym ty =>
      let (resV, nv) := freshV nextV; nextV := nv
      let (tagV, nv) := freshV nextV; nextV := nv
      let (errBid, nb) := freshB nextB; nextB := nb
      let (okBid, nb) := freshB nextB; nextB := nb
      let (valObj, nv) := freshV nextV; nextV := nv
      let (dstAddr, nv) := freshV nextV; nextV := nv
      curInstrs := curInstrs.push (.call (some resV) initFnSym #[])
      curInstrs := curInstrs.push (.load tagV .w8 resV 7)
      blocks := blocks.push {
        id := curBid, params := #[], instrs := curInstrs
        term := .br tagV errBid #[] okBid #[] true
      }
      blocks := blocks.push { id := errBid, params := #[], instrs := #[], term := .ret (some resV) }
      let mut okIns : Array Instr := #[
        .load valObj .w64 resV 8,
        .globalAddr dstAddr dstSym
      ]
      if ty.isScalar then
        if isHeapBoxedScalarType ty then
          let (unb, nv) := freshV nextV; nextV := nv
          let w := widthOfImpureType ty
          okIns := okIns.push (.load unb w valObj 8)
          okIns := okIns.push (.store w dstAddr 0 unb)
        else
          let (oneV, nv) := freshV nextV; nextV := nv
          let (unb, nv) := freshV nextV; nextV := nv
          okIns := okIns.push (.const oneV 1)
          okIns := okIns.push (.bin unb .lshr valObj oneV)
          okIns := okIns.push (.store (widthOfImpureType ty) dstAddr 0 unb)
      else
        okIns := okIns.push (.store .w64 dstAddr 0 valObj)
        okIns := okIns.push (.call none "lean_mark_persistent" #[valObj])
      -- `lean_dec_ref(res)`
      let (rcV, nv) := freshV nextV; nextV := nv
      let (rcSext, nv) := freshV nextV; nextV := nv
      let (oneV, nv) := freshV nextV; nextV := nv
      let (gt1V, nv) := freshV nextV; nextV := nv
      let (fastBid, nb) := freshB nextB; nextB := nb
      let (slowChkBid, nb) := freshB nextB; nextB := nb
      let (coldBid, nb) := freshB nextB; nextB := nb
      let (nextBid, nb) := freshB nextB; nextB := nb
      let (rcSub, nv) := freshV nextV; nextV := nv
      let (zeroV, nv) := freshV nextV; nextV := nv
      let (nzV, nv) := freshV nextV; nextV := nv
      okIns := okIns ++ #[
        .load rcV .w32 resV 0,
        .un rcSext (.sext .w32) rcV,
        .const oneV 1,
        .bin gt1V .sgt rcSext oneV
      ]
      blocks := blocks.push { id := okBid, params := #[], instrs := okIns, term := .br gt1V fastBid #[] slowChkBid #[] true }
      blocks := blocks.push {
        id := fastBid, params := #[]
        instrs := #[.bin rcSub .sub rcV oneV, .store .w32 resV 0 rcSub]
        term := .jmp nextBid #[]
      }
      blocks := blocks.push {
        id := slowChkBid, params := #[]
        instrs := #[.const zeroV 0, .bin nzV .ne rcV zeroV]
        term := .br nzV coldBid #[] nextBid #[] true
      }
      blocks := blocks.push {
        id := coldBid, params := #[]
        instrs := #[.call none "lean_dec_ref_cold" #[resV]]
        term := .jmp nextBid #[]
      }
      curBid := nextBid
      curInstrs := #[]
    | .pureConst dstSym initFnSym ty =>
      let (vVal, nv) := freshV nextV; nextV := nv
      let (vAddr, nv) := freshV nextV; nextV := nv
      curInstrs := curInstrs.push (.call (some vVal) initFnSym #[] #[] (valTyOfImpureType ty))
      curInstrs := curInstrs.push (.globalAddr vAddr dstSym)
      curInstrs := curInstrs.push (.store (widthOfImpureType ty) vAddr 0 vVal)
      if ty.isObj then
        curInstrs := curInstrs.push (.call none "lean_mark_persistent" #[vVal])

  blocks := blocks.push { id := curBid, params := #[], instrs := curInstrs, term := .jmp 1 #[] }

  -- Return block 1: `lean_io_result_mk_ok(lean_box(0))`
  let (allocSz1, nv) := freshV nextV; nextV := nv
  let (okObj1, nv) := freshV nextV; nextV := nv
  let (zero1, nv) := freshV nextV; nextV := nv
  let (boxUnit1, nv) := freshV nextV; nextV := nv
  blocks := blocks.push {
    id := 1, params := #[]
    instrs := #[
      .const allocSz1 16,
      .call (some okObj1) "lean_alloc_object" #[allocSz1],
      .const zero1 0,
      .const boxUnit1 1,
      .store .w32 okObj1 0 boxUnit1, -- m_rc = 1
      .store .w8 okObj1 6 boxUnit1,  -- m_other = 1 obj field
      .store .w8 okObj1 7 zero1,     -- m_tag = 0 (ok)
      .store .w64 okObj1 8 boxUnit1  -- m_objs[0] = lean_box(0)
    ]
    term := .ret (some okObj1)
  }

  return {
    name := s!"{modName}.initialize"
    symbol := initSym
    exported := true
    params := #[0]
    blocks := orderBlocksRPO blocks
  }

/-- Build `run_main` and `main(argc, argv)` matching `EmitC.lean` when a module defines `main`. -/
private def buildMainFuncs (modInitSym : String) (takesArgs : Bool) (returnsUInt32 : Bool) :
    Array LowIR.Func := Id.run do
  let runMainSym := "run_main"
  let runMainFn : LowIR.Func :=
    if !takesArgs then
      { name := "run_main", symbol := runMainSym, exported := false, params := #[0, 1]
        blocks := #[{ id := 0, params := #[], instrs := #[.call (some 2) "_lean_main" #[]], term := .ret (some 2) }] }
    else
      -- Build `List String` from `argv[argc-1 .. 1]`:
      -- v0 = argc, v1 = argv; loop block 1(i=v2, acc=v3)
      { name := "run_main", symbol := runMainSym, exported := false, params := #[0, 1]
        blocks := #[
          { id := 0, params := #[]
            instrs := #[.const 4 1, .un 5 (.sext .w32) 0]
            term := .jmp 1 #[5, 4] },
          { id := 1, params := #[2, 3]
            instrs := #[.const 6 1, .bin 7 .sgt 2 6]
            term := .br 7 2 #[] 3 #[] true },
          { id := 2, params := #[]
            instrs := #[
              .const 8 1, .bin 9 .sub 2 8,
              .const 10 3, .bin 11 .shl 9 10,
              .bin 12 .add 1 11,
              .load 13 .w64 12 0,
              .call (some 14) "lean_mk_string" #[13],
              .const 15 24,
              .call (some 16) "lean_alloc_object" #[15],
              .const 17 1, .const 18 2,
              .store .w32 16 0 17, -- m_rc = 1
              .store .w8 16 6 18,  -- m_other = 2
              .store .w8 16 7 17,  -- m_tag = 1 (List.cons)
              .store .w64 16 8 14,
              .store .w64 16 16 3
            ]
            term := .jmp 1 #[9, 16] },
          { id := 3, params := #[]
            instrs := #[.call (some 19) "_lean_main" #[3]]
            term := .ret (some 19) }
        ] }

  -- `int main(int argc, char ** argv)`: v0 = argc, v1 = argv
  let mainBlocks : Array Block := #[
    { id := 0, params := #[]
      instrs := #[
        .call (some 2) "lean_setup_args" #[0, 1],
        .const 3 1,
        .call (some 4) modInitSym #[3],
        .call none "lean_io_mark_end_initialization" #[],
        .load 5 .w8 4 7 -- tag == 0 means ok
      ]
      term := .br 5 2 #[4] 1 #[] true },
    -- block 1: init ok -> dec_ref(res), init task manager, run_main
    { id := 1, params := #[]
      instrs := #[
        .call none "lean_dec_ref_cold" #[4], -- Note: ok result from initialize has rc=1; let's check rc properly? Wait: better check rc > 1!
        .call none "lean_init_task_manager" #[],
        .globalAddr 6 runMainSym,
        .call (some 7) "lean_run_main" #[6, 0, 2]
      ]
      term := .jmp 2 #[7] },
    -- block 2(res=v8): finalize task manager, check tag
    { id := 2, params := #[8]
      instrs := #[
        .call none "lean_finalize_task_manager" #[],
        .load 9 .w8 8 7
      ]
      term := .br 9 4 #[] 3 #[] true },
    -- block 3: final ok -> return exit code
    { id := 3, params := #[]
      instrs :=
        if returnsUInt32 then
          #[.load 10 .w64 8 8, .const 11 1, .bin 12 .lshr 10 11, .un 13 (.trunc .w32) 12,
            .call none "lean_dec_ref_cold" #[8]]
        else
          #[.const 13 0, .call none "lean_dec_ref_cold" #[8]]
      term := .ret (some 13) },
    -- block 4: error -> show error, return 1
    { id := 4, params := #[]
      instrs := #[
        .call none "lean_io_result_show_error" #[8],
        .call none "lean_dec_ref_cold" #[8],
        .const 14 1
      ]
      term := .ret (some 14) }
  ]
  -- Wait: in block 1, 3, 4 `res` could theoretically have `rc > 1` or `rc == 0` (persistent);
  -- use a safe `lean_dec_ref` pattern for `res`? For `main`, `initialize` returns a fresh `rc=1`
  -- object, and `_lean_main` returns a fresh `IO` result, EXCEPT if `main` returns a persistent
  -- static ok object (`rc == 0`)! Let's guard `lean_dec_ref_cold` with `rc != 0` and fast `rc > 1`!
  let _ := mainBlocks
  let safeDec (resV : VReg) (fromBid : BlockId) (afterBid : BlockId) (baseV : VReg) (baseB : BlockId)
      (preInstrs : Array Instr) : Array Block :=
    let rcV := baseV; let rcSext := baseV + 1; let oneV := baseV + 2
    let gt1V := baseV + 3; let rcSub := baseV + 4; let zeroV := baseV + 5; let nzV := baseV + 6
    let fastB := baseB; let slowB := baseB + 1; let coldB := baseB + 2
    #[
      { id := fromBid, params := #[]
        instrs := preInstrs ++ #[.load rcV .w32 resV 0, .un rcSext (.sext .w32) rcV,
                                 .const oneV 1, .bin gt1V .sgt rcSext oneV]
        term := .br gt1V fastB #[] slowB #[] true },
      { id := fastB, params := #[]
        instrs := #[.bin rcSub .sub rcV oneV, .store .w32 resV 0 rcSub]
        term := .jmp afterBid #[] },
      { id := slowB, params := #[]
        instrs := #[.const zeroV 0, .bin nzV .ne rcV zeroV]
        term := .br nzV coldB #[] afterBid #[] true },
      { id := coldB, params := #[]
        instrs := #[.call none "lean_dec_ref_cold" #[resV]]
        term := .jmp afterBid #[] }
    ]

  let mut mbs : Array Block := #[
    { id := 0, params := #[]
      instrs := #[
        .call (some 2) "lean_setup_args" #[0, 1],
        .const 3 1,
        .call (some 4) modInitSym #[3],
        .call none "lean_io_mark_end_initialization" #[],
        .load 5 .w8 4 7
      ]
      term := .br 5 2 #[4] 1 #[] true }
  ]
  -- block 1 -> dec(4) -> block 5 (run_main) -> block 2(8)
  mbs := mbs ++ safeDec 4 1 5 20 10 #[]
  mbs := mbs.push {
    id := 5, params := #[]
    instrs := #[
      .call none "lean_init_task_manager" #[],
      .globalAddr 6 runMainSym,
      .call (some 7) "lean_run_main" #[6, 0, 2]
    ]
    term := .jmp 2 #[7]
  }
  mbs := mbs.push {
    id := 2, params := #[8]
    instrs := #[
      .call none "lean_finalize_task_manager" #[],
      .load 9 .w8 8 7
    ]
    term := .br 9 4 #[] 3 #[] true
  }
  -- block 3 (ok) -> extract ret -> dec(8) -> block 6 (ret)
  let okPre : Array Instr :=
    if returnsUInt32 then
      #[.load 10 .w64 8 8, .const 11 1, .bin 12 .lshr 10 11, .un 13 (.trunc .w32) 12]
    else
      #[.const 13 0]
  mbs := mbs ++ safeDec 8 3 6 30 20 okPre
  mbs := mbs.push { id := 6, params := #[], instrs := #[], term := .ret (some 13) }
  -- block 4 (err) -> show_error -> dec(8) -> block 7 (ret 1)
  mbs := mbs ++ safeDec 8 4 7 40 30 #[.call none "lean_io_result_show_error" #[8]]
  mbs := mbs.push { id := 7, params := #[], instrs := #[.const 14 1], term := .ret (some 14) }

  let mainFn : LowIR.Func := {
    name := "main", symbol := "main", exported := true, params := #[0, 1]
    blocks := orderBlocksRPO mbs
  }
  return #[runMainFn, mainFn]

/-! ## Generic Module Metadata Extractor (`__ls_*` Declarative Mach-O / ObjC / HFA Metadata) -/

private partial def decMetaBool (e : Expr) : MetaM Bool := do
  let e ← Meta.whnf e
  if e.isConstOf ``Bool.true then return true
  if e.isConstOf ``Bool.false then return false
  throwError "expected Bool literal in __ls_* metadata, got {e}"

private partial def decMetaNat (e : Expr) : MetaM Nat := do
  let e ← Meta.whnf e
  match e with
  | .lit (.natVal n) => return n
  | _ =>
    if e.isConstOf ``Nat.zero then return 0
    if e.isAppOfArity ``Nat.succ 1 then return (← decMetaNat (e.getArg! 0)) + 1
    if e.isAppOfArity ``OfNat.ofNat 3 then return ← decMetaNat (e.getArg! 1)
    throwError "expected Nat literal in __ls_* metadata, got {e}"

private partial def decMetaUInt8 (e : Expr) : MetaM UInt8 := do
  let e ← Meta.whnf e
  if e.isAppOf ``UInt8.ofNat then
    return UInt8.ofNat (← decMetaNat e.appArg!)
  if e.isAppOf ``UInt8.ofBitVec || e.isAppOf `UInt8.mk then
    let bv ← Meta.whnf e.appArg!
    if bv.isAppOf ``BitVec.ofFin || bv.isAppOf `BitVec.mk then
      let fin ← Meta.whnf bv.appArg!
      let args := fin.getAppArgs
      if args.size >= 2 then
        return UInt8.ofNat (← decMetaNat args[args.size - 2]!)
    if bv.isAppOf ``BitVec.ofNat then
      return UInt8.ofNat (← decMetaNat bv.appArg!)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return UInt8.ofNat (← decMetaNat (e.getArg! 1))
  throwError "expected UInt8 literal in __ls_* metadata, got {e}"

private partial def decMetaString (e : Expr) : MetaM String := do
  let e ← Meta.whnf e
  match e with
  | .lit (.strVal s) => return s
  | _ => throwError "expected String literal in __ls_* metadata, got {e}"

private partial def decMetaProd (da : Expr → MetaM α) (db : Expr → MetaM β) (e : Expr) : MetaM (α × β) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``Prod.mk 4 then
    return (← da (e.getArg! 2), ← db (e.getArg! 3))
  throwError "expected Prod.mk in __ls_* metadata, got {e}"

private partial def decMetaList (dec : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let mut acc : Array α := #[]
  let mut cur := e
  for _ in [0 : 4096] do
    let w ← Meta.whnf cur
    if w.isAppOf ``List.nil then
      return acc
    else if w.isAppOfArity ``List.cons 3 then
      acc := acc.push (← dec (w.getArg! 1))
      cur := w.getArg! 2
    else
      throwError "expected List literal in __ls_* metadata, got {w}"
  throwError "__ls_* metadata list exceeded maximum length"

private partial def decMetaArray (dec : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``Array.mk 2 || e.isAppOfArity ``List.toArray 2 then
    decMetaList dec (e.getArg! 1)
  else
    throwError "expected Array literal in __ls_* metadata, got {e}"

private def sanitizeMetaSym (s : String) : String :=
  String.ofList <| s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_'

/-- Extract declarative `__ls_*` metadata (static globals, `__mod_init_func`, ObjC ABI v2 classes,
    GlobalBlocks, StackBlock descriptors, `__objc_imageinfo`, and HFA function overrides) from the
    current or imported module in `CoreM`. -/
private def extractLsModuleMetadata (modName : Name) (isCurrentModule : Bool) :
    CoreM (Array GlobalDef × Array LowIR.Func × Array (String × Array Nat × Nat) × Array String) := do
  let env ← getEnv
  let mut metaDecls : Array (String × Expr) := #[]
  if isCurrentModule then
    for (cname, cinfo) in env.constants.map₂.toList do
      if LeanCompat.isLsMetaDeclName cname then
        if let .defnInfo d := cinfo then
          if let .str _ tag := cname then
            metaDecls := metaDecls.push (tag, d.value)
  else
    if let some modIdx := env.getModuleIdx? modName then
      if h : modIdx.toNat < env.header.moduleData.size then
        for cname in env.header.moduleData[modIdx.toNat].constNames do
          if LeanCompat.isLsMetaDeclName cname then
            if let some (.defnInfo d) := env.find? cname then
              if let .str _ tag := cname then
                metaDecls := metaDecls.push (tag, d.value)
  if metaDecls.isEmpty then
    return (#[], #[], #[], #[])
  let modTag := sanitizeMetaSym modName.toString
  (Meta.MetaM.run' do
    let mut globals : Array GlobalDef := #[]
    let mut funcs : Array LowIR.Func := #[]
    let mut hfaSpecs : Array (String × Array Nat × Nat) := #[]
    let mut weakSyms : Array String := #[]
    let mut needImageInfo := false
    for (tag, val) in metaDecls do
      match tag with
      | "__ls_globals" =>
        let rows ← decMetaArray
          (decMetaProd decMetaString
            (decMetaProd decMetaNat
              (decMetaProd decMetaBool (decMetaArray decMetaUInt8)))) val
        for (sym, (sz, (exp, initArr))) in rows do
          globals := globals.push {
            name := sym, sizeBytes := sz, exported := exp,
            init := ByteArray.mk initArr, readOnly := false, align := 8
          }
      | "__ls_aligned_globals" =>
        let rows ← decMetaArray
          (decMetaProd decMetaString
            (decMetaProd decMetaNat
              (decMetaProd decMetaNat
                (decMetaProd decMetaBool (decMetaArray decMetaUInt8))))) val
        for (sym, (sz, (al, (exp, initArr)))) in rows do
          globals := globals.push {
            name := sym, sizeBytes := sz, exported := exp,
            init := ByteArray.mk initArr, readOnly := false, align := max al 1
          }
      | "__ls_weak_syms" =>
        let syms ← decMetaArray decMetaString val
        weakSyms := weakSyms ++ syms
      | "__ls_mod_inits" =>
        let syms ← decMetaArray decMetaString val
        for h : i in 0...syms.size do
          let fnSym := syms[i]
          globals := globals.push (LeanSilicon.ObjC.Metadata.mkModInitEntry
            s!"ls_mod_init_{modTag}_{i}" fnSym)
      | "__ls_objc_imageinfo" =>
        if ← decMetaBool val then
          needImageInfo := true
      | "__ls_objc_classes" =>
        let classes ← decMetaArray
          (decMetaProd decMetaString
            (decMetaProd decMetaString
              (decMetaArray
                (decMetaProd decMetaString
                  (decMetaProd decMetaString
                    (decMetaProd decMetaString decMetaBool)))))) val
        for (clsName, (superName, mRows)) in classes do
          let ms := mRows.map fun (sel, (tys, (imp, isCls))) =>
            ({ selector := sel, types := tys, impSym := imp, isClassMethod := isCls } :
              LeanSilicon.ObjC.Metadata.ObjCMethodEntry)
          globals := globals ++ LeanSilicon.ObjC.Metadata.emitStaticClassGlobals clsName superName ms
          needImageInfo := true
      | "__ls_objc_global_blocks" =>
        let blks ← decMetaArray
          (decMetaProd decMetaString (decMetaProd decMetaString decMetaString)) val
        for (blkSym, (invSym, sigEnc)) in blks do
          globals := globals ++ LeanSilicon.ObjC.Metadata.mkGlobalBlockGlobals blkSym invSym sigEnc
      | "__ls_objc_stack_blocks" =>
        let blks ← decMetaArray
          (decMetaProd decMetaString (decMetaProd decMetaString (decMetaArray decMetaUInt8))) val
        for (descSym, (sigEnc, capBytes)) in blks do
          let caps := capBytes.map LeanSilicon.ObjC.Metadata.BlockCaptureKind.ofUInt8
          let (gs, fs) := LeanSilicon.ObjC.Metadata.mkStackBlockDescAndHelpers descSym sigEnc caps
          globals := globals ++ gs
          funcs := funcs ++ fs
      | "__ls_hfa_funcs" =>
        let specs ← decMetaArray
          (decMetaProd decMetaString (decMetaProd (decMetaArray decMetaNat) decMetaNat)) val
        for (fnSym, (pCounts, rCount)) in specs do
          hfaSpecs := hfaSpecs.push (fnSym, pCounts, rCount)
      | _ => pure ()
    if needImageInfo then
      globals := globals.push (LeanSilicon.ObjC.Metadata.objcImageInfoGlobal s!"ls_objc_imageinfo_{modTag}")
    return (globals, funcs, hfaSpecs, weakSyms)
  )

private def applyWeakSyms (funcs : Array LowIR.Func) (weakSyms : Array String) : Array LowIR.Func :=
  if weakSyms.isEmpty then funcs
  else funcs.map fun fn =>
    if weakSyms.contains fn.symbol then { fn with weak := true } else fn

private def applyHfaOverrides (funcs : Array LowIR.Func)
    (hfaSpecs : Array (String × Array Nat × Nat)) : Array LowIR.Func :=
  if hfaSpecs.isEmpty then funcs
  else funcs.map fun fn =>
    match hfaSpecs.find? (·.1 == fn.symbol) with
    | none => fn
    | some (_, pCounts, rCount) =>
      let baseTys := if fn.paramTys.isEmpty then Array.replicate fn.params.size ValTy.int else fn.paramTys
      let newParamTys := baseTys.mapIdx fun i ty =>
        let c := pCounts[i]?.getD 0
        if c > 0 then .hfaF64 c else ty
      let newRetTy := if rCount > 0 then .hfaF64 rCount else fn.retTy
      { fn with paramTys := newParamTys, retTy := newRetTy }

private partial def collectSecretCalleeSymsInCode (env : Environment) (c : Code .impure)
    (acc : Array String) : Array String :=
  let addSym (a : Array String) (s : String) : Array String :=
    if a.contains s then a else a.push s
  match c with
  | .let decl k =>
    let acc := match decl.value with
      | .fap fn _ _ =>
        if LeanCompat.isSecretDecl env fn then
          let acc := addSym acc (LeanCompat.symbolNameOf env fn)
          match LeanCompat.getExternCEntry? env fn with
          | some (.standard _ cfn) => addSym acc cfn
          | _ => acc
        else
          acc
      | _ => acc
    collectSecretCalleeSymsInCode env k acc
  | .jp decl k =>
    let acc := collectSecretCalleeSymsInCode env decl.value acc
    collectSecretCalleeSymsInCode env k acc
  | .cases cs =>
    cs.alts.foldl (init := acc) fun s alt =>
      match alt with
      | .ctorAlt _ body _ | .default body | .alt _ _ body _ =>
        collectSecretCalleeSymsInCode env body s
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    collectSecretCalleeSymsInCode env k acc
  | .jmp _ _ | .return _ | .unreach _ => acc

private def collectImportedSecretCallees (env : Environment) (localDecls : Array (Decl .impure)) :
    Array String := Id.run do
  let mut acc : Array String := #[]
  for decl in localDecls do
    if let .code c := decl.value then
      acc := collectSecretCalleeSymsInCode env c acc
  return acc

private def lowerDeclsToLowIRModule (modName : Name) (localDecls : Array (Decl .impure))
    (emitInit : Bool := true) (wipeHook? : Option String := none) (emitMain : Bool := true)
    (isCurrentModule : Bool := false) (skipBoxed : Bool := false) :
    CoreM (Except String LowIR.Module) := do
  let env ← getEnv
  let (metaGlobals, metaFuncs, hfaSpecs, weakSyms) ← extractLsModuleMetadata modName isCurrentModule
  let isMod := LeanCompat.isModuleEnv env modName isCurrentModule
  let mut globals : Array GlobalDef := metaGlobals
  let mut funcs : Array LowIR.Func := metaFuncs
  let mut runtimeDeclSteps : Array ModInitStep := #[]
  let mut metaDeclSteps : Array ModInitStep := #[]
  let mut mainDecl? : Option (Decl .impure) := none
  let mut deferredBoxedWrappers : Array (String × LowIR.Func) := #[]
  let localDeclNames : NameSet := localDecls.foldl (init := {}) fun s d => s.insert d.name
  let hasScalarTwin (n : Name) : Bool :=
    localDeclNames.contains (n ++ `_scalar) ||
    match n with
    | .str p "_redArg" =>
      localDeclNames.contains (p ++ `_scalar ++ `_redArg) || localDeclNames.contains (p ++ `_scalar)
    | _ => false

  for decl in localDecls do
    if LeanCompat.isLsMetaRelatedName decl.name then
      continue
    if skipBoxed && isBoxedName decl.name then
      continue
    if decl.name == `main then
      mainDecl? := some decl
    let sym := LeanCompat.symbolNameOf env decl.name
    if isSimpleGroundDecl env decl.name then
      if let some ground := getSimpleGroundExpr env decl.name then
        let gs ← lowerSimpleGroundDecl env decl.name ground
        globals := globals ++ gs
      continue
    let isMeta := isMod && LeanCompat.isMarkedMetaDecl env decl.name
    let isBuiltin := !isMeta
    let anyUnitHook := LeanCompat.isIOUnitInit env decl.name true
    let phaseUnitHook := LeanCompat.isIOUnitInit env decl.name isBuiltin
    let anyInitFn? := LeanCompat.getInitFnFor? env decl.name true
    let phaseInitFn? := LeanCompat.getInitFnFor? env decl.name isBuiltin
    let pushStep (s : ModInitStep) : Array ModInitStep × Array ModInitStep :=
      if isMeta then (runtimeDeclSteps, metaDeclSteps.push s)
      else (runtimeDeclSteps.push s, metaDeclSteps)
    match decl.value with
    | .extern _ =>
      if decl.params.isEmpty then
        if anyInitFn?.isSome then
          globals := globals.push { name := sym, sizeBytes := 8, exported := true, align := 8 }
        if let some initFn := phaseInitFn? then
          let (r, m) := pushStep (.ioValInit sym (LeanCompat.symbolNameOf env initFn) decl.type)
          runtimeDeclSteps := r; metaDeclSteps := m
      continue
    | .code _ =>
      if anyUnitHook then
        match ← lowerImpureDecl decl (wipeHook? := wipeHook?) with
        | .ok fn => funcs := funcs.push fn
        | .error e => return .error s!"while lowering {decl.name}: {e}"
        if phaseUnitHook then
          let (r, m) := pushStep (.ioUnitHook sym)
          runtimeDeclSteps := r; metaDeclSteps := m
      else if decl.params.isEmpty then
        let isClosed := isClosedTermName env decl.name
        if anyInitFn?.isSome then
          globals := globals.push {
            name := sym, sizeBytes := 8, exported := !isClosed, align := 8
          }
          if let some initFn := phaseInitFn? then
            let (r, m) := pushStep (.ioValInit sym (LeanCompat.symbolNameOf env initFn) decl.type)
            runtimeDeclSteps := r; metaDeclSteps := m
        else
          let initSym := LeanCompat.initSymbolNameOf env decl.name
          globals := globals.push {
            name := sym, sizeBytes := 8, exported := !isClosed, align := 8
          }
          if isClosed then
            globals := globals.push {
              name := LeanCompat.onceTokenNameOf sym, sizeBytes := 8, exported := false, align := 8
            }
          else
            let (r, m) := pushStep (.pureConst sym initSym decl.type)
            runtimeDeclSteps := r; metaDeclSteps := m
          match ← lowerImpureDecl decl (overrideSymbol? := some initSym)
              (overrideExported? := some false) (wipeHook? := wipeHook?) with
          | .ok fn => funcs := funcs.push fn
          | .error e => return .error s!"while lowering {decl.name}: {e}"
      else
        let scrubBytes? :=
          if !isBoxedName decl.name then
            LeanCompat.getSecretScrubBytes? env decl.name
          else
            none
        match scrubBytes? with
        | some scrubBytes =>
          let bodySym := sym ++ "___secret_body"
          match ← lowerImpureDecl decl (overrideSymbol? := some bodySym)
              (overrideExported? := some false) (wipeHook? := wipeHook?) with
          | .ok bodyFn =>
            funcs := funcs.push bodyFn
            let n := bodyFn.params.size
            let wrapParams := Array.range n
            let remapVReg (v : VReg) : Option VReg := bodyFn.params.idxOf? v
            let wrapSecretParams := bodyFn.secretParams.filterMap remapVReg
            let wrapSecretPtrParams := bodyFn.secretPtrParams.filterMap remapVReg
            let resReg : VReg := n
            let scrubSzReg : VReg := n + 1
            let wrapInstrs : Array Instr := #[
              .call (some resReg) bodySym wrapParams bodyFn.paramTys bodyFn.retTy,
              .const scrubSzReg (UInt64.ofNat scrubBytes),
              .call none "lean_scrub_stack" #[scrubSzReg] #[] .int
            ]
            let wrapFn : LowIR.Func := {
              name := decl.name.toString
              symbol := sym
              exported := true
              params := wrapParams
              paramTys := bodyFn.paramTys
              retTy := bodyFn.retTy
              stackSlots := #[]
              blocks := #[{ id := 0, params := #[], instrs := wrapInstrs, term := .ret (some resReg) }]
              secret := true
              secretParams := wrapSecretParams
              secretPtrParams := wrapSecretPtrParams
              noAlloc := true
            }
            funcs := funcs.push wrapFn
          | .error e => return .error s!"while lowering {decl.name}: {e}"
        | none =>
          match ← getSafeCalleeUnboxPlan? decl with
          | some uplan =>
            let unboxSym := sym ++ "___unbox"
            match ← lowerImpureDecl decl (overrideSymbol? := some unboxSym)
                (overrideExported? := some true) (wipeHook? := wipeHook?)
                (unboxCalleePlan? := some uplan) with
            | .error e => return .error s!"while lowering {decl.name}___unbox: {e}"
            | .ok unboxFn =>
              funcs := funcs.push unboxFn
              match ← buildUnboxBoxedWrapperFunc decl sym unboxFn uplan.shape with
              | .error e => return .error s!"while building unbox wrapper {decl.name}: {e}"
              | .ok wrapFn =>
                if skipBoxed then
                  deferredBoxedWrappers := deferredBoxedWrappers.push (sym, wrapFn)
                else
                  funcs := funcs.push wrapFn
          | none =>
            match ← lowerImpureDecl decl (wipeHook? := wipeHook?) with
            | .ok fn =>
              if skipBoxed && hasScalarTwin decl.name && (getExportNameFor? env decl.name).isNone then
                deferredBoxedWrappers := deferredBoxedWrappers.push (sym, fn)
              else
                funcs := funcs.push fn
            | .error e => return .error s!"while lowering {decl.name}: {e}"

  if !deferredBoxedWrappers.isEmpty then
    let mut refSyms : Std.HashSet String := {}
    for g in globals do
      for rel in g.relocs do
        refSyms := refSyms.insert rel.symbol
    for fn in funcs do
      for b in fn.blocks do
        for ins in b.instrs do
          match ins with
          | .call _ s _ _ _ | .globalAddr _ s => refSyms := refSyms.insert s
          | _ => pure ()
    for (wSym, wFn) in deferredBoxedWrappers do
      if refSyms.contains wSym then
        funcs := funcs.push wFn

  funcs := applyWeakSyms (applyHfaOverrides funcs hfaSpecs) weakSyms

  let allInitSym := LeanCompat.moduleInitFnName env modName .all
  let runtimeInitSym := LeanCompat.moduleInitFnName env modName .runtime
  let metaInitSym := LeanCompat.moduleInitFnName env modName .comptime
  if emitInit then
    let leanInitFn := LeanCompat.leanRuntimeInitFn env modName
    if isMod then
      let rtGuardSym := s!"_G_{runtimeInitSym}_initialized"
      let metaGuardSym := s!"_G_{metaInitSym}_initialized"
      let allGuardSym := s!"_G_{allInitSym}_initialized"
      let rtSteps := (LeanCompat.importInitFnNames env modName .runtime).map .importInit ++ runtimeDeclSteps
      let metaSteps := (LeanCompat.importInitFnNames env modName .comptime).map .importInit ++ metaDeclSteps
      let legacySteps :=
        (LeanCompat.importInitFnNames env modName .all).map .importInit ++
        #[.importInit runtimeInitSym, .importInit metaInitSym]
      globals := globals.push { name := rtGuardSym, sizeBytes := 8, exported := false, align := 8 }
      globals := globals.push { name := metaGuardSym, sizeBytes := 8, exported := false, align := 8 }
      globals := globals.push { name := allGuardSym, sizeBytes := 8, exported := false, align := 8 }
      funcs := funcs.push (buildModuleInitFunc modName runtimeInitSym rtGuardSym (some leanInitFn) rtSteps)
      funcs := funcs.push (buildModuleInitFunc modName metaInitSym metaGuardSym none metaSteps)
      funcs := funcs.push (buildModuleInitFunc modName allInitSym allGuardSym none legacySteps)
    else
      let guardSym := s!"_G_{allInitSym}_initialized"
      let steps := (LeanCompat.importInitFnNames env modName .all).map .importInit ++ runtimeDeclSteps
      globals := globals.push { name := guardSym, sizeBytes := 8, exported := false, align := 8 }
      funcs := funcs.push (buildModuleInitFunc modName allInitSym guardSym (some leanInitFn) steps)
  else
    let omittedSteps := runtimeDeclSteps ++ metaDeclSteps
    if !omittedSteps.isEmpty then
      let sampleSyms := (omittedSteps.extract 0 (min omittedSteps.size 5)).map fun
        | .pureConst sym _ _ => sym
        | .ioValInit sym _ _ => sym
        | .ioUnitHook sym => sym
        | .importInit sym => sym
      let sampleList := ", ".intercalate sampleSyms.toList
      let moreStr := if omittedSteps.size > 5 then s!", ... (+{omittedSteps.size - 5} more)" else ""
      let expectedInit := if isMod then runtimeInitSym else allInitSym
      IO.eprintln s!"warning: --no-init used on {modName}, which has {omittedSteps.size} non-trivial module initializer step(s) ({sampleList}{moreStr}); boxed constants and @[init] globals will remain NULL/uninitialized at runtime and dereferencing them will crash. Omit --no-init and call {expectedInit} at startup."
  if emitMain then
    if let some md := mainDecl? then
      let takesArgs := md.params.size == 2
      let returnsU32 := LeanCompat.mainReturnsUInt32 env
      let mainInitSym := if isMod then runtimeInitSym else allInitSym
      funcs := funcs ++ buildMainFuncs mainInitSym takesArgs returnsU32
  let importedSecretCallees := collectImportedSecretCallees env localDecls
  return .ok { name := modName.toString, globals, funcs, importedSecretCallees }

/-- Compile an imported module's declarations (and ALL transitive local helpers, `_boxed` wrappers,
    `_closed_*` terms, `SimpleGroundExpr`s, and module initializer) into a `LowIR.Module`, also
    returning the collected `Decl .impure` array for `.secret.json` manifest generation. -/
def compileModuleToLowIRWithDecls (modName : Name) (targetDecls : Array Name)
    (emitInit : Bool := true) (wipeHook? : Option String := none) (emitMain : Bool := false)
    (skipBoxed : Bool := false) : CoreM (Except String (LowIR.Module × Array (Decl .impure))) := do
  let localDecls ← LeanCompat.compileAndCollectLocalDecls modName targetDecls skipBoxed
  match ← lowerDeclsToLowIRModule modName localDecls emitInit wipeHook? emitMain false skipBoxed with
  | .ok m => return .ok (m, localDecls)
  | .error e => return .error e

/-- Compile an imported module's declarations (and ALL transitive local helpers, `_boxed` wrappers,
    `_closed_*` terms, `SimpleGroundExpr`s, and module initializer) into a `LowIR.Module`. -/
def compileModuleToLowIR (modName : Name) (targetDecls : Array Name)
    (emitInit : Bool := true) (wipeHook? : Option String := none) (emitMain : Bool := false)
    (skipBoxed : Bool := false) : CoreM (Except String LowIR.Module) := do
  match ← compileModuleToLowIRWithDecls modName targetDecls emitInit wipeHook? emitMain skipBoxed with
  | .ok (m, _) => return .ok m
  | .error e => return .error e

/-- Compile the already-elaborated current module (e.g. after `Elab.runFrontend` on a `.lean`
    source file) into a `LowIR.Module`, also returning the collected `Decl .impure` array. -/
def compileCurrentModuleToLowIRWithDecls (modName : Name) (targetDecls : Array Name)
    (emitInit : Bool := true) (wipeHook? : Option String := none) (emitMain : Bool := true)
    (skipBoxed : Bool := false) : CoreM (Except String (LowIR.Module × Array (Decl .impure))) := do
  let localDecls ← LeanCompat.collectCurrentModuleLocalDecls targetDecls skipBoxed
  match ← lowerDeclsToLowIRModule modName localDecls emitInit wipeHook? emitMain true skipBoxed with
  | .ok m => return .ok (m, localDecls)
  | .error e => return .error e

/-- Compile the already-elaborated current module (e.g. after `Elab.runFrontend` on a `.lean`
    source file) into a `LowIR.Module`, without re-running `LCNF.main`. -/
def compileCurrentModuleToLowIR (modName : Name) (targetDecls : Array Name)
    (emitInit : Bool := true) (wipeHook? : Option String := none) (emitMain : Bool := true)
    (skipBoxed : Bool := false) : CoreM (Except String LowIR.Module) := do
  match ← compileCurrentModuleToLowIRWithDecls modName targetDecls emitInit wipeHook? emitMain skipBoxed with
  | .ok (m, _) => return .ok m
  | .error e => return .error e

end LeanSilicon.Frontend.ImpureBridge
