/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import Lean.Compiler.LCNF.EmitUtil
import Lean.Compiler.LCNF.SimpleGroundExpr

/-!
  Thin compatibility layer isolating `lean4-stack-v4`-specific compiler metadata
  (`@[secret]`, `@*`, `stackLocal`) and Lean 4 `LCNF` environment lookups from the
  rest of `lean-silicon`. Compiles cleanly on BOTH `lean4-stack-v4` (4.38-pre) and
  upstream `leanprover/lean4:v4.35.0`.
-/

namespace LeanSilicon.Frontend.LeanCompat

open Lean
open Lean.Compiler
open Lean.Compiler.LCNF

private partial def hasSecretFnPrefixWith (isSec : Name → Bool) : Name → Bool
  | .anonymous => false
  | n => isSec n || match n with
    | .str p _ | .num p _ => hasSecretFnPrefixWith isSec p
    | .anonymous => false

private def hasSecretFnAfterAtWith (isSec : Name → Bool) (n : Name) : Bool :=
  let rec check (acc : Name) : List Name → Bool
    | [] => false
    | c :: cs =>
      let next := match c with
        | .str .anonymous s => .str acc s
        | .num .anonymous k => .num acc k
        | _ => acc ++ c
      isSec next || check next cs
  let rec go : List Name → Bool
    | [] => false
    | `_at_ :: rest => check .anonymous rest || go rest
    | _ :: rest => go rest
  go n.components

private def isSecretDeclWith (isSec : Name → Bool) (dn : Name) : Bool :=
  !isBoxedName dn && ((`CT).isPrefixOf dn || hasSecretFnPrefixWith isSec dn || hasSecretFnAfterAtWith isSec dn)

/-- Version-adaptive elaboration for `lean4-stack-v4` `@[secret]` function detection
    (including synthesized auxiliaries with a `@[secret]` prefix or `_at_<secretFn>` segment,
    matching `EmitC.isSecretFnForCodegen`). -/
local elab "compat_is_secret_fn " env:term:max declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.isSecretFn then
    Elab.Term.elabTerm
      (← `(isSecretDeclWith (Lean.Compiler.LCNF.Secret.isSecretFn $env) $declName))
      none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `@[secret]` constructor detection. -/
local elab "compat_is_secret_ctor " env:term:max ctorName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.isSecretCtor then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.Secret.isSecretCtor $env $ctorName)) none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Param.own == .stackLocal`. -/
local elab "compat_is_stack_local_param " p:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Ownership.stackLocal then
    Elab.Term.elabTerm (← `(($p).own == Lean.Compiler.LCNF.Ownership.stackLocal)) none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `LetDecl.isStackLocal`. -/
local elab "compat_is_stack_local_let " d:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.LetDecl.isStackLocal then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.LetDecl.isStackLocal $d)) none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Param.isUnique` (`@*`). -/
local elab "compat_is_unique_param " p:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Param.isUnique then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.Param.isUnique $p)) none
  else
    Elab.Term.elabTerm (← `(let _ := $p; false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `LetDecl.isUnique` (`@*`). -/
local elab "compat_is_unique_let " d:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.LetDecl.isUnique then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.LetDecl.isUnique $d)) none
  else
    Elab.Term.elabTerm (← `(let _ := $d; false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Uniqueness.isFailedDecl`. -/
local elab "compat_is_uniqueness_failed " env:term:max declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Uniqueness.isFailedDecl then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.Uniqueness.isFailedDecl $env $declName)) none
  else
    Elab.Term.elabTerm (← `(let _ := ($env, $declName); false)) none

/-- Version-adaptive check whether `Decl .impure` returns an `@*` unique object cell (`resultOwn == .unique`). -/
local elab "compat_decl_has_unique_obj_result " d:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Ownership.unique then
    Elab.Term.elabTerm
      (← `((($d).type == Lean.Compiler.LCNF.ImpureType.object ||
            ($d).type == Lean.Compiler.LCNF.ImpureType.tobject) &&
           ($d).resultOwn == Lean.Compiler.LCNF.Ownership.unique))
      none
  else
    Elab.Term.elabTerm (← `(let _ := $d; false)) none

/-! ## Portable `UnboxScalars` Metadata (`v4.38.0-lnpp.4+` & Backward-Compatible No-Op on `v4.35.0`) -/

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy`. -/
inductive UnboxScalarTyCompat where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | float
  | float32
  deriving Inhabited, BEq, DecidableEq, Hashable, Repr

namespace UnboxScalarTyCompat

def isFloat : UnboxScalarTyCompat → Bool
  | .float | .float32 => true
  | _ => false

def byteSize : UnboxScalarTyCompat → Nat
  | .uint8   => 1
  | .uint16  => 2
  | .uint32  => 4
  | .uint64  => 8
  | .usize   => 8
  | .float   => 8
  | .float32 => 4

end UnboxScalarTyCompat

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.ScalarFieldSlot`. -/
structure ScalarFieldSlotCompat where
  isUsize : Bool
  wordIdx : Nat
  byteOffset : Nat
  ty : UnboxScalarTyCompat
  deriving Inhabited, BEq, Hashable, Repr

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape`. -/
inductive UnboxReturnShapeCompat where
  | unitVal
  | boxedScalar (ty : UnboxScalarTyCompat)
  | scalarCtor (cidx : Nat) (numUsize : Nat) (ssize : Nat) (fields : Array ScalarFieldSlotCompat)
  | objCtor (cidx : Nat) (fields : Array UnboxReturnShapeCompat)
  | mixedCtor (cidx : Nat) (objFields : Array UnboxReturnShapeCompat) (numUsize : Nat) (ssize : Nat)
      (scalarFields : Array ScalarFieldSlotCompat)
  | optionShape (inner : UnboxReturnShapeCompat)
  deriving Inhabited, BEq, Hashable, Repr

namespace UnboxReturnShapeCompat

partial def flatten : UnboxReturnShapeCompat → Array UnboxScalarTyCompat
  | .unitVal => #[]
  | .boxedScalar ty => #[ty]
  | .scalarCtor _ _ _ fields => fields.map (·.ty)
  | .objCtor _ fields => fields.foldl (init := #[]) fun acc f => acc ++ f.flatten
  | .mixedCtor _ objFields _ _ sFields =>
    objFields.foldl (init := #[]) (fun acc f => acc ++ f.flatten) ++ sFields.map (·.ty)
  | .optionShape inner => #[.uint8] ++ inner.flatten

partial def leafCount : UnboxReturnShapeCompat → Nat
  | .unitVal => 0
  | .boxedScalar _ => 1
  | .scalarCtor _ _ _ fields => fields.size
  | .objCtor _ fields => fields.foldl (init := 0) fun acc f => acc + f.leafCount
  | .mixedCtor _ objFields _ _ sFields =>
    objFields.foldl (init := 0) (fun acc f => acc + f.leafCount) + sFields.size
  | .optionShape inner => 1 + inner.leafCount

end UnboxReturnShapeCompat

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.UnboxLeafExpr`. -/
inductive UnboxLeafExprCompat where
  | fvar (x : FVarId)
  | lit (bits : UInt64) (ty : UnboxScalarTyCompat)
  | callLeaf (callId : FVarId) (leafIdx : Nat)
  | unpackObj (x : FVarId) (sub : UnboxReturnShapeCompat)
  deriving Inhabited, BEq

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.UnboxRetExpr`. -/
inductive UnboxRetExprCompat where
  | structVar (x : FVarId)
  | leaves (vals : Array UnboxLeafExprCompat)
  deriving Inhabited

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.CallerUnboxCall`. -/
structure CallerUnboxCallCompat where
  callLetId : FVarId
  calleeName : Name
  shape : UnboxReturnShapeCompat
  virtVars : FVarIdSet
  leafReads : Std.HashMap FVarId Nat
  knownShared : FVarIdSet := {}
  knownErased : FVarIdSet := {}
  optionTagLeaves : Std.HashMap FVarId Nat := {}
  virtSubtreeMap : Std.HashMap FVarId (UnboxReturnShapeCompat × Nat) := {}
  ctorConsumers : FVarIdSet := {}
  deriving Inhabited

/-- Portable mirror of `Lean.Compiler.LCNF.UnboxScalars.CalleeUnboxPlan`. -/
structure CalleeUnboxPlanCompat where
  shape : UnboxReturnShapeCompat
  elidedLets : FVarIdSet
  elidedScalarWrites : FVarIdSet
  forwardedCalls : Std.HashMap FVarId Name
  unboxedJpParams : FVarIdSet
  retExprs : Std.HashMap FVarId UnboxRetExprCompat
  callerCalls : Array CallerUnboxCallCompat := #[]
  deriving Inhabited

local elab "compat_has_unbox_scalars" : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.getUnboxReturnShape? then
    Elab.Term.elabTerm (← `(true)) none
  else
    Elab.Term.elabTerm (← `(false)) none

local elab "compat_is_unbox_scalars_enabled " opts:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.compiler.unboxScalars then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.compiler.unboxScalars.get $opts)) none
  else
    Elab.Term.elabTerm (← `(let _ := $opts; false)) none

local elab "compat_get_unbox_return_shape " env:term:max declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape.mixedCtor then
    Elab.Term.elabTerm
      (← `(let convTy : Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy → UnboxScalarTyCompat
            | .uint8 => .uint8 | .uint16 => .uint16 | .uint32 => .uint32
            | .uint64 => .uint64 | .usize => .usize | .float => .float | .float32 => .float32
          let rec convShape : Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape → UnboxReturnShapeCompat
            | .unitVal => .unitVal
            | .boxedScalar t => .boxedScalar (convTy t)
            | .scalarCtor c u s fs =>
              .scalarCtor c u s (fs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .objCtor c fs => .objCtor c (fs.map convShape)
            | .mixedCtor c ofs u s sfs =>
              .mixedCtor c (ofs.map convShape) u s (sfs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .optionShape inner => .optionShape (convShape inner)
          (Lean.Compiler.LCNF.UnboxScalars.getUnboxReturnShape? $env $declName).map convShape))
      none
  else if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.getUnboxReturnShape? then
    Elab.Term.elabTerm
      (← `(let convTy : Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy → UnboxScalarTyCompat
            | .uint8 => .uint8 | .uint16 => .uint16 | .uint32 => .uint32
            | .uint64 => .uint64 | .usize => .usize | .float => .float | .float32 => .float32
          let rec convShape : Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape → UnboxReturnShapeCompat
            | .unitVal => .unitVal
            | .boxedScalar t => .boxedScalar (convTy t)
            | .scalarCtor c u s fs =>
              .scalarCtor c u s (fs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .objCtor c fs => .objCtor c (fs.map convShape)
            | .optionShape inner => .optionShape (convShape inner)
          (Lean.Compiler.LCNF.UnboxScalars.getUnboxReturnShape? $env $declName).map convShape))
      none
  else
    Elab.Term.elabTerm (← `(let _ := ($env, $declName); (none : Option UnboxReturnShapeCompat))) none

local elab "compat_analyze_caller_unbox_calls " env:term:max decl:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape.mixedCtor then
    Elab.Term.elabTerm
      (← `(let convTy : Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy → UnboxScalarTyCompat
            | .uint8 => .uint8 | .uint16 => .uint16 | .uint32 => .uint32
            | .uint64 => .uint64 | .usize => .usize | .float => .float | .float32 => .float32
          let rec convShape : Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape → UnboxReturnShapeCompat
            | .unitVal => .unitVal
            | .boxedScalar t => .boxedScalar (convTy t)
            | .scalarCtor c u s fs =>
              .scalarCtor c u s (fs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .objCtor c fs => .objCtor c (fs.map convShape)
            | .mixedCtor c ofs u s sfs =>
              .mixedCtor c (ofs.map convShape) u s (sfs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .optionShape inner => .optionShape (convShape inner)
          let convCall (uc : Lean.Compiler.LCNF.UnboxScalars.CallerUnboxCall) : CallerUnboxCallCompat :=
            let subMap := uc.virtSubtreeMap.fold (init := ({} : Std.HashMap FVarId (UnboxReturnShapeCompat × Nat)))
              fun acc fv (sh, bIdx) => acc.insert fv (convShape sh, bIdx)
            { callLetId := uc.callLetId
              calleeName := uc.calleeName
              shape := convShape uc.shape
              virtVars := uc.virtVars
              leafReads := uc.leafReads
              knownShared := uc.knownShared
              knownErased := uc.knownErased
              optionTagLeaves := uc.optionTagLeaves
              virtSubtreeMap := subMap
              ctorConsumers := uc.ctorConsumers }
          (Lean.Compiler.LCNF.UnboxScalars.analyzeCallerUnboxCalls $env $decl).map convCall))
      none
  else if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.analyzeCallerUnboxCalls then
    Elab.Term.elabTerm
      (← `(let convTy : Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy → UnboxScalarTyCompat
            | .uint8 => .uint8 | .uint16 => .uint16 | .uint32 => .uint32
            | .uint64 => .uint64 | .usize => .usize | .float => .float | .float32 => .float32
          let rec convShape : Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape → UnboxReturnShapeCompat
            | .unitVal => .unitVal
            | .boxedScalar t => .boxedScalar (convTy t)
            | .scalarCtor c u s fs =>
              .scalarCtor c u s (fs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .objCtor c fs => .objCtor c (fs.map convShape)
            | .optionShape inner => .optionShape (convShape inner)
          let convCall (uc : Lean.Compiler.LCNF.UnboxScalars.CallerUnboxCall) : CallerUnboxCallCompat :=
            let subMap := uc.virtSubtreeMap.fold (init := ({} : Std.HashMap FVarId (UnboxReturnShapeCompat × Nat)))
              fun acc fv (sh, bIdx) => acc.insert fv (convShape sh, bIdx)
            { callLetId := uc.callLetId
              calleeName := uc.calleeName
              shape := convShape uc.shape
              virtVars := uc.virtVars
              leafReads := uc.leafReads
              knownShared := uc.knownShared
              knownErased := uc.knownErased
              optionTagLeaves := uc.optionTagLeaves
              virtSubtreeMap := subMap
              ctorConsumers := uc.ctorConsumers }
          (Lean.Compiler.LCNF.UnboxScalars.analyzeCallerUnboxCalls $env $decl).map convCall))
      none
  else
    Elab.Term.elabTerm (← `(let _ := ($env, $decl); (#[] : Array CallerUnboxCallCompat))) none

local elab "compat_build_callee_unbox_plan " env:term:max decl:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape.mixedCtor then
    Elab.Term.elabTerm
      (← `(let convTy : Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy → UnboxScalarTyCompat
            | .uint8 => .uint8 | .uint16 => .uint16 | .uint32 => .uint32
            | .uint64 => .uint64 | .usize => .usize | .float => .float | .float32 => .float32
          let rec convShape : Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape → UnboxReturnShapeCompat
            | .unitVal => .unitVal
            | .boxedScalar t => .boxedScalar (convTy t)
            | .scalarCtor c u s fs =>
              .scalarCtor c u s (fs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .objCtor c fs => .objCtor c (fs.map convShape)
            | .mixedCtor c ofs u s sfs =>
              .mixedCtor c (ofs.map convShape) u s (sfs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .optionShape inner => .optionShape (convShape inner)
          let convLeaf : Lean.Compiler.LCNF.UnboxScalars.UnboxLeafExpr → UnboxLeafExprCompat
            | .fvar x => .fvar x
            | .lit b t => .lit b (convTy t)
            | .callLeaf cid idx => .callLeaf cid idx
            | .unpackObj x sub => .unpackObj x (convShape sub)
          let convRet : Lean.Compiler.LCNF.UnboxScalars.UnboxRetExpr → UnboxRetExprCompat
            | .structVar x => .structVar x
            | .leaves vs => .leaves (vs.map convLeaf)
          let convCall (uc : Lean.Compiler.LCNF.UnboxScalars.CallerUnboxCall) : CallerUnboxCallCompat :=
            let subMap := uc.virtSubtreeMap.fold (init := ({} : Std.HashMap FVarId (UnboxReturnShapeCompat × Nat)))
              fun acc fv (sh, bIdx) => acc.insert fv (convShape sh, bIdx)
            { callLetId := uc.callLetId
              calleeName := uc.calleeName
              shape := convShape uc.shape
              virtVars := uc.virtVars
              leafReads := uc.leafReads
              knownShared := uc.knownShared
              knownErased := uc.knownErased
              optionTagLeaves := uc.optionTagLeaves
              virtSubtreeMap := subMap
              ctorConsumers := uc.ctorConsumers }
          match Lean.Compiler.LCNF.UnboxScalars.getUnboxReturnShape? $env ($decl).name with
          | none => (none : Option CalleeUnboxPlanCompat)
          | some rawShape =>
            (Lean.Compiler.LCNF.UnboxScalars.buildCalleePlan $env $decl rawShape).map fun p =>
              let re := p.retExprs.fold (init := ({} : Std.HashMap FVarId UnboxRetExprCompat))
                fun acc fv r => acc.insert fv (convRet r)
              { shape := convShape p.shape
                elidedLets := p.elidedLets
                elidedScalarWrites := p.elidedScalarWrites
                forwardedCalls := p.forwardedCalls
                unboxedJpParams := p.unboxedJpParams
                retExprs := re
                callerCalls := p.callerCalls.map convCall }))
      none
  else if curEnv.contains `Lean.Compiler.LCNF.UnboxScalars.buildCalleePlan then
    Elab.Term.elabTerm
      (← `(let convTy : Lean.Compiler.LCNF.UnboxScalars.UnboxScalarTy → UnboxScalarTyCompat
            | .uint8 => .uint8 | .uint16 => .uint16 | .uint32 => .uint32
            | .uint64 => .uint64 | .usize => .usize | .float => .float | .float32 => .float32
          let rec convShape : Lean.Compiler.LCNF.UnboxScalars.UnboxReturnShape → UnboxReturnShapeCompat
            | .unitVal => .unitVal
            | .boxedScalar t => .boxedScalar (convTy t)
            | .scalarCtor c u s fs =>
              .scalarCtor c u s (fs.map fun f =>
                { isUsize := f.isUsize, wordIdx := f.wordIdx, byteOffset := f.byteOffset, ty := convTy f.ty })
            | .objCtor c fs => .objCtor c (fs.map convShape)
            | .optionShape inner => .optionShape (convShape inner)
          let convLeaf : Lean.Compiler.LCNF.UnboxScalars.UnboxLeafExpr → UnboxLeafExprCompat
            | .fvar x => .fvar x
            | .lit b t => .lit b (convTy t)
            | .callLeaf cid idx => .callLeaf cid idx
            | .unpackObj x sub => .unpackObj x (convShape sub)
          let convRet : Lean.Compiler.LCNF.UnboxScalars.UnboxRetExpr → UnboxRetExprCompat
            | .structVar x => .structVar x
            | .leaves vs => .leaves (vs.map convLeaf)
          let convCall (uc : Lean.Compiler.LCNF.UnboxScalars.CallerUnboxCall) : CallerUnboxCallCompat :=
            let subMap := uc.virtSubtreeMap.fold (init := ({} : Std.HashMap FVarId (UnboxReturnShapeCompat × Nat)))
              fun acc fv (sh, bIdx) => acc.insert fv (convShape sh, bIdx)
            { callLetId := uc.callLetId
              calleeName := uc.calleeName
              shape := convShape uc.shape
              virtVars := uc.virtVars
              leafReads := uc.leafReads
              knownShared := uc.knownShared
              knownErased := uc.knownErased
              optionTagLeaves := uc.optionTagLeaves
              virtSubtreeMap := subMap
              ctorConsumers := uc.ctorConsumers }
          match Lean.Compiler.LCNF.UnboxScalars.getUnboxReturnShape? $env ($decl).name with
          | none => (none : Option CalleeUnboxPlanCompat)
          | some rawShape =>
            (Lean.Compiler.LCNF.UnboxScalars.buildCalleePlan $env $decl rawShape).map fun p =>
              let re := p.retExprs.fold (init := ({} : Std.HashMap FVarId UnboxRetExprCompat))
                fun acc fv r => acc.insert fv (convRet r)
              { shape := convShape p.shape
                elidedLets := p.elidedLets
                elidedScalarWrites := p.elidedScalarWrites
                forwardedCalls := p.forwardedCalls
                unboxedJpParams := p.unboxedJpParams
                retExprs := re
                callerCalls := p.callerCalls.map convCall }))
      none
  else
    Elab.Term.elabTerm (← `(let _ := ($env, $decl); (none : Option CalleeUnboxPlanCompat))) none

/-- Portable representation of `LCNF.LitValue` across Lean 4.35, `v4.38.0-lnpp.2`, and Lean 4.38+ (`LitValue.byteArray`). -/
inductive LitValueCompat where
  | nat (val : Nat)
  | str (val : String)
  | uint8 (val : UInt8)
  | uint16 (val : UInt16)
  | uint32 (val : UInt32)
  | uint64 (val : UInt64)
  | usize (val : UInt64)
  | byteArray (val : ByteArray)

/-- Version-adaptive conversion of `LitValue` (handling `LitValue.byteArray` on post-`nightly-2026-12-15` toolchains). -/
local elab "compat_to_lit_value " lv:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.LitValue.byteArray then
    Elab.Term.elabTerm
      (← `(match ($lv : LitValue) with
        | .nat v => LitValueCompat.nat v
        | .str v => LitValueCompat.str v
        | .uint8 v => LitValueCompat.uint8 v
        | .uint16 v => LitValueCompat.uint16 v
        | .uint32 v => LitValueCompat.uint32 v
        | .uint64 v => LitValueCompat.uint64 v
        | .usize v => LitValueCompat.usize v
        | .byteArray v => LitValueCompat.byteArray v))
      none
  else
    Elab.Term.elabTerm
      (← `(match ($lv : LitValue) with
        | .nat v => LitValueCompat.nat v
        | .str v => LitValueCompat.str v
        | .uint8 v => LitValueCompat.uint8 v
        | .uint16 v => LitValueCompat.uint16 v
        | .uint32 v => LitValueCompat.uint32 v
        | .uint64 v => LitValueCompat.uint64 v
        | .usize v => LitValueCompat.usize v))
      none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Secret.getSecretSig?` / `getSecretHelperParamPub?`. -/
local elab "compat_secret_param_pub " declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.getSecretSig? &&
     curEnv.contains `Lean.Compiler.LCNF.Secret.getSecretHelperParamPub? then
    Elab.Term.elabTerm
      (← `(do
        match ← Lean.Compiler.LCNF.Secret.getSecretSig? $declName with
        | some sig => return some sig.paramPub
        | none => return Lean.Compiler.LCNF.Secret.getSecretHelperParamPub? (← getEnv) $declName))
      none
  else if curEnv.contains `Lean.Compiler.LCNF.Secret.getSecretSig? then
    Elab.Term.elabTerm
      (← `(do
        match ← Lean.Compiler.LCNF.Secret.getSecretSig? $declName with
        | some sig => return some sig.paramPub
        | none => return none))
      none
  else
    Elab.Term.elabTerm (← `(pure (none : Option (Array Bool)))) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Secret.getSecretScrubBytes?`. -/
local elab "compat_secret_scrub_bytes " env:term:max declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.getSecretScrubBytes? then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.Secret.getSecretScrubBytes? $env $declName)) none
  else
    Elab.Term.elabTerm (← `((none : Option Nat))) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Secret.isEffectiveSecretFn`. -/
local elab "compat_is_secret_fn_for_manifest " env:term:max declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.isEffectiveSecretFn then
    Elab.Term.elabTerm
      (← `(!isBoxedName $declName && Lean.Compiler.LCNF.Secret.isEffectiveSecretFn $env $declName))
      none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Secret.isBuiltinSecretFn`. -/
local elab "compat_is_builtin_secret_fn " declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.isBuiltinSecretFn then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.Secret.isBuiltinSecretFn $declName)) none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Version-adaptive elaboration for `lean4-stack-v4` `Secret.isSecretTypeOrBuf`. -/
local elab "compat_is_secret_type_or_buf " env:term:max typeName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.isSecretTypeOrBuf then
    Elab.Term.elabTerm (← `(Lean.Compiler.LCNF.Secret.isSecretTypeOrBuf $env $typeName)) none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Portable version of `Lean.Compiler.LCNF.SecretCtorWipe` for both `lean4-stack-v4` and `v4.35.0`. -/
structure SecretCtorWipeCompat where
  info : CtorInfo
  secretChildren : Array (Nat × Name × Option CtorInfo) := #[]

/-- Portable version of `Lean.Compiler.LCNF.SecretWipeInfo` for both `lean4-stack-v4` and `v4.35.0`. -/
inductive SecretWipeInfoCompat where
  | single (ctor : SecretCtorWipeCompat)
  | multi (typeName : Name) (hasScalar : Bool) (ctors : Array SecretCtorWipeCompat)
  | container (hasScalar : Bool) (ctors : Array SecretCtorWipeCompat)
  | array (elemTypeName : Name) (leafElemInfo? : Option CtorInfo)

/-- Version-adaptive elaboration for `Lean.Compiler.LCNF.collectSecretWipeMap`. -/
local elab "compat_collect_secret_wipe_map " decl:term:max code:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.SecretWipeInfo.container then
    Elab.Term.elabTerm
      (← `(Lean.Compiler.LCNF.CompilerM.run (phase := .impure) do
        let raw ← Lean.Compiler.LCNF.collectSecretWipeMap $decl $code
        let convCtor (cw : Lean.Compiler.LCNF.SecretCtorWipe) : SecretCtorWipeCompat :=
          { info := cw.info, secretChildren := cw.secretChildren }
        let mut out : Std.HashMap FVarId SecretWipeInfoCompat := {}
        for (fv, wi) in raw do
          let wi' : SecretWipeInfoCompat := match wi with
            | .single cw => .single (convCtor cw)
            | .multi tn hs cs => .multi tn hs (cs.map convCtor)
            | .container hs cs => .container hs (cs.map convCtor)
            | .array en li => .array en li
          out := out.insert fv wi'
        return out))
      none
  else if curEnv.contains `Lean.Compiler.LCNF.collectSecretWipeMap then
    Elab.Term.elabTerm
      (← `(Lean.Compiler.LCNF.CompilerM.run (phase := .impure) do
        let raw ← Lean.Compiler.LCNF.collectSecretWipeMap $decl $code
        let convCtor (cw : Lean.Compiler.LCNF.SecretCtorWipe) : SecretCtorWipeCompat :=
          { info := cw.info, secretChildren := cw.secretChildren }
        let mut out : Std.HashMap FVarId SecretWipeInfoCompat := {}
        for (fv, wi) in raw do
          let wi' : SecretWipeInfoCompat := match wi with
            | .single cw => .single (convCtor cw)
            | .multi tn hs cs => .multi tn hs (cs.map convCtor)
          out := out.insert fv wi'
        return out))
      none
  else
    Elab.Term.elabTerm (← `(pure ({} : Std.HashMap FVarId SecretWipeInfoCompat))) none

/-- Whether the host Lean toolchain supports `LetDecl.isStackLocal` (`lean4-stack-v4`). -/
local elab "compat_has_stack_local_support" : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.LetDecl.isStackLocal then
    Elab.Term.elabTerm (← `(true)) none
  else
    Elab.Term.elabTerm (← `(false)) none

/-- Return `@pub` flags for a declaration's parameters when `lean4-stack-v4` metadata is available. -/
def getSecretParamPub? (declName : Name) : CoreM (Option (Array Bool)) :=
  compat_secret_param_pub declName

/-- Optional epilogue stack-scrub byte count on `@[secret scrub]` / `@[secret (scrub := N)]` decls. -/
def getSecretScrubBytes? (env : Environment) (declName : Name) : Option Nat :=
  compat_secret_scrub_bytes env declName

/-- Whether `declName` should be included in `.secret.json` audit manifests. -/
def isSecretFnForManifest (env : Environment) (declName : Name) : Bool :=
  compat_is_secret_fn_for_manifest env declName

/-- Whether `declName` is a built-in `CT.*` / `SecretBuffer.*` primitive. -/
def isBuiltinSecretFn (declName : Name) : Bool :=
  compat_is_builtin_secret_fn declName

/-- Whether `typeName` is a `@[secret]` type or `SecretBuffer`. -/
def isSecretTypeOrBuf (env : Environment) (typeName : Name) : Bool :=
  compat_is_secret_type_or_buf env typeName

/-- Collect per-`FVarId` heap `@[secret]` wipe metadata for `decl`/`code`. -/
def collectSecretWipeMapCompat (decl : Decl .impure) (code : Code .impure) :
    CoreM (Std.HashMap FVarId SecretWipeInfoCompat) :=
  compat_collect_secret_wipe_map decl code

/-- Whether the host Lean toolchain provides stack-local constructor escape metadata. -/
def hasStackLocalSupport : Bool :=
  compat_has_stack_local_support

/-- Whether `declName` is marked `@[secret]` (or a `CT.*` secret helper) in `lean4-stack-v4`. -/
def isSecretDecl (env : Environment) (declName : Name) : Bool :=
  compat_is_secret_fn env declName

/-- Whether a constructor belongs to a `@[secret]` inductive/structure type. -/
def isSecretCtor (env : Environment) (ctorName : Name) : Bool :=
  compat_is_secret_ctor env ctorName

/-- Whether an `LCNF.Param .impure` is marked `stackLocal`. -/
def isStackLocalParam (p : Param .impure) : Bool :=
  compat_is_stack_local_param p

/-- Whether an `LCNF.LetDecl .impure` is marked `stackLocal`. -/
def isStackLocalLet (d : LetDecl .impure) : Bool :=
  compat_is_stack_local_let d

/-- Whether an `LCNF.Param .impure` is statically proven unique (`@*`). -/
def isUniqueParam (p : Param .impure) : Bool :=
  compat_is_unique_param p

/-- Whether an `LCNF.LetDecl .impure` is statically proven unique (`@*`). -/
def isUniqueLet (d : LetDecl .impure) : Bool :=
  compat_is_unique_let d

/-- Whether uniqueness checking failed for `declName` (disabling uniqueness-based fast paths). -/
def isUniquenessFailed (env : Environment) (declName : Name) : Bool :=
  compat_is_uniqueness_failed env declName

/-- Whether `decl` returns an `@*` unique object cell (`decl.type.isObj && decl.resultOwn == .unique`). -/
def declHasUniqueObjResult (decl : Decl .impure) : Bool :=
  compat_decl_has_unique_obj_result decl

/-- Whether the host Lean toolchain provides `Lean.Compiler.LCNF.UnboxScalars` (`v4.38.0-lnpp.4+`). -/
def hasUnboxScalarsSupport : Bool :=
  compat_has_unbox_scalars

/-- Whether `compiler.unboxScalars` is enabled in `opts`. -/
def isUnboxScalarsEnabled (opts : Options) : Bool :=
  compat_is_unbox_scalars_enabled opts

/-- Query `unboxReturnExt` for `declName`'s unboxed scalar return shape, if any. -/
def getUnboxReturnShapeCompat? (env : Environment) (declName : Name) : Option UnboxReturnShapeCompat :=
  compat_get_unbox_return_shape env declName

/-- Analyze non-escaping calls to `___unbox` callees inside `decl`. -/
def analyzeCallerUnboxCallsCompat (env : Environment) (decl : Decl .impure) :
    Array CallerUnboxCallCompat :=
  compat_analyze_caller_unbox_calls env decl

/-- Build the `CalleeUnboxPlan` for `decl` if `decl.name` is registered in `unboxReturnExt`. -/
def buildCalleeUnboxPlanCompat? (env : Environment) (decl : Decl .impure) :
    Option CalleeUnboxPlanCompat :=
  compat_build_callee_unbox_plan env decl

/-- Convert an `LCNF.LitValue` to portable `LitValueCompat` across Lean 4.35..4.38+. -/
def toLitValueCompat (lv : LitValue) : LitValueCompat :=
  compat_to_lit_value lv

/-- Upstream Lean 4.35 exports `lean_string_push`; Lean 4.36+ (`lean4-stack-v4` 4.38-pre) inlines
    `lean_string_push` in `lean.h` and exports `lean_string_push_cold`. -/
def stringPushCfn : String :=
  if Lean.versionString.startsWith "4.35." then "lean_string_push" else "lean_string_push_cold"

/-- Compute Lean's exact C/ELF symbol name for a Lean declaration (`@[export]` override or `l_`/`lp_`). -/
def symbolNameOf (env : Environment) (n : Name) : String :=
  match getExportNameFor? env n with
  | some (.str .anonymous s) => s
  | _ => if n == `main then "_lean_main" else getSymbolStem env n

/-- Compute Lean's exact `_init_<sym>` helper name for a 0-arg declaration / closed term. -/
def initSymbolNameOf (env : Environment) (n : Name) : String :=
  "_init_" ++ symbolNameOf env n

/-- Compute Lean's exact `lean_once_cell_t` token symbol name for a closed term. -/
def onceTokenNameOf (sym : String) : String :=
  sym ++ "_once"

/-- Resolve the Lake package identifier for `modName` (imported or current module). -/
def modulePkgOf (env : Environment) (modName : Name) : Option PkgId :=
  match env.getModuleIdx? modName with
  | some idx => env.getModulePackageByIdx? idx
  | none => env.getModulePackage?

/-- Whether `modName` participates in Lean 4's module system (`runtime_initialize_*` / `meta_initialize_*`). -/
def isModuleEnv (env : Environment) (modName : Name) (isCurrentModule : Bool) : Bool :=
  if isCurrentModule then
    env.header.isModule
  else
    match env.getModuleIdx? modName with
    | some idx =>
      if h : idx.toNat < env.header.moduleData.size then
        env.header.moduleData[idx.toNat].isModule
      else false
    | none => env.header.isModule

/-- Whether `declName` is marked `meta` (compile-time phase under the module system). -/
def isMarkedMetaDecl (env : Environment) (declName : Name) : Bool :=
  isMarkedMeta env declName

/-- Compute Lean's exact module initializer function name (`[runtime_|meta_]initialize_[<pkg>_]<Mod>`). -/
def moduleInitFnName (env : Environment) (modName : Name) (phases : IRPhases := .all) : String :=
  mkModuleInitializationFunctionName (phases := phases) modName (modulePkgOf env modName)

/-- Compute the direct imported modules' initializer symbol names for `modName` and `phases`, matching `EmitC.lean`. -/
def importInitFnNames (env : Environment) (modName : Name) (phases : IRPhases := .all) : Array String := Id.run do
  let imps : Array Import :=
    match env.getModuleIdx? modName with
    | some modIdx =>
      if h : modIdx.toNat < env.header.moduleData.size then
        env.header.moduleData[modIdx.toNat].imports
      else #[]
    | none => env.imports
  let mut out : Array String := #[]
  for imp in imps do
    if phases != .all && imp.isMeta != (phases == .comptime) then
      continue
    if let some idx := env.getModuleIdx? imp.module then
      let pkg? := env.getModulePackageByIdx? idx
      let impPhases :=
        if phases == .all then .all
        else if imp.isMeta then .runtime
        else phases
      let fn := mkModuleInitializationFunctionName (phases := impPhases) imp.module pkg?
      out := out.push fn
  return out

/-- Runtime init function to call inside `initialize_<Mod>` (`lean_initialize` vs `lean_initialize_runtime_module`). -/
def leanRuntimeInitFn (env : Environment) (modName : Name) : String :=
  if usesModuleFrom env `Lean && !(`Lean).isPrefixOf modName then
    "lean_initialize"
  else
    "lean_initialize_runtime_module"

/-- Whether `declName` is an `@[init]` / `@[builtin_init]` `IO Unit` hook. -/
def isIOUnitInit (env : Environment) (declName : Name) (isBuiltin : Bool := true) : Bool :=
  (isBuiltin && isIOUnitBuiltinInitFn env declName) || isIOUnitInitFn env declName

/-- Lookup the `@[init fn]` / `@[builtin_init fn]` initializer function name for `declName`, if any. -/
def getInitFnFor? (env : Environment) (declName : Name) (isBuiltin : Bool := true) : Option Name :=
  (if isBuiltin then getBuiltinInitFnNameFor? env declName else none) <|> getInitFnNameFor? env declName

/-- Check if `main` returns `IO UInt32` (as opposed to `IO Unit` / `IO PUnit`). -/
def mainReturnsUInt32 (env : Environment) : Bool :=
  match env.find? `main with
  | some info =>
    let retTy := info.type.getForallBody
    match retTy with
    | .app _ arg => arg.isConstOf ``UInt32
    | _ => false
  | none => false

/-- Lookup the `@[extern]` C entry for `fn` (preferring `@[extern_inline]` / `c_inline` over `c`/`all`), if any. -/
def getExternCEntry? (env : Environment) (fn : Name) : Option ExternEntry :=
  getExternAttrData? env fn |>.bind fun d =>
    (d.entries.find? fun
      | .adhoc b | .inline b _ | .standard b _ => b == `c_inline
      | _ => false) <|> getExternEntryFor d `c

/-- Whether `fn` has a C `@[extern]` attribute. -/
def isExternCDecl (env : Environment) (fn : Name) : Bool :=
  isExternC env fn

/-- Lookup the `LCNF.Signature .impure` of a local or imported declaration. -/
def lookupImpureSig? (declName : Name) : CoreM (Option (Signature .impure)) :=
  getImpureSignature? declName

private partial def renamePureCode (ren : NameMap Name) (code : Code .pure) : CompilerM (Code .pure) := do
  match code with
  | .let decl k =>
    let decl' ← match decl.value with
      | .const dn us args =>
        match ren.find? dn with
        | some dn' => decl.updateValue (.const dn' us args)
        | none => pure decl
      | _ => pure decl
    return code.updateLet! decl' (← renamePureCode ren k)
  | .fun decl k =>
    let decl' ← decl.updateValue (← renamePureCode ren decl.value)
    return code.updateFun! decl' (← renamePureCode ren k)
  | .jp decl k =>
    let decl' ← decl.updateValue (← renamePureCode ren decl.value)
    return code.updateFun! decl' (← renamePureCode ren k)
  | .cases cs =>
    let alts ← cs.alts.mapMonoM fun a => return a.updateCode (← renamePureCode ren a.getCode)
    return code.updateAlts! alts
  | _ => return code

private def renamePureDecl (ren : NameMap Name) (d : Decl .pure) : CompilerM (Decl .pure) := do
  let name := ren.find? d.name |>.getD d.name
  let value ← d.value.mapCodeM (renamePureCode ren)
  return { d with name, value }

/-- Rename any newly-extracted `_closed_N` declarations in `decls` whose name collides with an
    already-imported declaration in `env.getModuleIdxFor?`. Because `findExtEntry?` consults
    imported `.olean` entries before local state, a colliding `_closed_N` would read the stale
    imported `impureSigExt` signature (e.g. `UInt8` instead of `tobject`) during `explicitBoxing`.
    Closed terms are module-private (`exported := false`), so renaming colliding ones is ABI-safe. -/
private def disambiguateClosedTerms (decls : Array (Decl .pure)) : CompilerM (Array (Decl .pure)) := do
  let env ← getEnv
  let mut ren : NameMap Name := {}
  for d in decls do
    if isClosedTermName env d.name && (env.getModuleIdxFor? d.name).isSome then
      let mut cand := d.name.appendAfter "_ls"
      let mut k := 0
      while (env.getModuleIdxFor? cand).isSome || isClosedTermName env cand do
        k := k + 1
        cand := d.name.appendAfter s!"_ls{k}"
      ren := ren.insert d.name cand
  if ren.isEmpty then
    return decls
  let decls' ← decls.mapM (renamePureDecl ren)
  modifyEnv fun env =>
    closedTermCacheExt.modifyState env fun s =>
      let map' := s.revExprs.foldl (init := s.map) fun m e =>
        match m.find? e with
        | some n => match ren.find? n with | some n' => m.insert e n' | none => m
        | none => m
      let names' := ren.foldl (init := s.constNames) fun ns oldN newN =>
        (ns.erase oldN).insert newN
      { s with map := map', constNames := names' }
  for d in decls' do
    if isClosedTermName (← getEnv) d.name then
      d.saveMono
  return decls'

/-- Version-adaptive LCNF compilation for already-imported declarations.
    On `lean4-stack-v4` (4.38+), `Lean.Compiler.LCNF.main` invokes `Uniqueness.withoutCheck`
    which calls `computeLends` -> `lendExt.insert`; inserting a declaration owned by an
    imported module (such as compiler-generated `._redArg` auxiliaries) triggers a panic in
    `MapDeclarationExtension.insert`. Running the LCNF pass manager directly lets ordinary
    imported SCCs skip `withoutCheck` while preserving full `checkAndStrip` for SCCs that
    actually carry `@*` uniqueness or `@[secret]` annotations. -/
local elab "compat_compile_imported_decls " declNames:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Uniqueness.lendExt then
    Elab.Term.elabTerm
      (← `(do
        let declNames ← ($declNames : Array Name).filterM (Lean.Compiler.LCNF.shouldGenerateCode ·)
        if declNames.isEmpty then return
        Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
          Lean.Compiler.LCNF.Uniqueness.setBatch declNames
          let decls ← declNames.mapM Lean.Compiler.LCNF.toDecl
          Lean.Compiler.LCNF.Uniqueness.setBatch declNames
          Lean.Compiler.LCNF.Uniqueness.resetFailedDecls
          let decls := Lean.Compiler.LCNF.markRecDecls decls
          let manager ← Lean.Compiler.LCNF.getPassManager
          let isCheckEnabled := Lean.Compiler.compiler.check.get (← getOptions)
          let runPart (inPhase outPhase : Lean.Compiler.LCNF.Purity)
              (passes : Array Lean.Compiler.LCNF.Pass)
              (ds : Array (Lean.Compiler.LCNF.Decl inPhase)) :
              Lean.Compiler.LCNF.CompilerM (Array (Lean.Compiler.LCNF.Decl outPhase)) := do
            let mut state : (pu : Lean.Compiler.LCNF.Purity) × Array (Lean.Compiler.LCNF.Decl pu) := ⟨inPhase, ds⟩
            for pass in passes do
              let envBefore ← getEnv
              let hasImportedDecl := state.snd.any fun d => (envBefore.getModuleIdxFor? d.name).isSome
              let runAct :=
                Lean.Compiler.LCNF.withPhase pass.phase do
                  state.fst.withAssertPurity pass.phase.toPurity fun h =>
                    pass.run (h ▸ state.snd)
              let ds' ←
                if pass.name == `unboxScalars && hasImportedDecl then
                  withOptions (fun o => o.setBool `compiler.unboxScalars false) runAct
                else
                  runAct
              state := ⟨_, ds'⟩
              Lean.Compiler.LCNF.withPhase pass.phaseOut <|
                Lean.Compiler.LCNF.checkpoint pass.name state.snd (isCheckEnabled || pass.shouldAlwaysRunCheck)
            let out ← state.fst.withAssertPurity outPhase fun h => pure (h ▸ state.snd)
            return out
          let decls ← runPart .pure .pure manager.basePasses decls
          let decls ← runPart .pure .pure manager.monoPasses decls
          let sccs ← Lean.Compiler.LCNF.splitScc decls
          let split := manager.monoPassesNoLambda.findIdx? (·.name == `extractClosed) |>.getD 0
          let beforeExtract := manager.monoPassesNoLambda.extract 0 split
          let afterExtract := manager.monoPassesNoLambda.extract split
          let mut checkedAcc : Array (Array (Lean.Compiler.LCNF.Decl .pure)) := #[]
          let mut uncheckedAcc : Array (Array (Lean.Compiler.LCNF.Decl .pure)) := #[]
          for scc in sccs do
            let needU ← Lean.Compiler.LCNF.Uniqueness.needsCheck #[scc] <||>
                        Lean.Compiler.LCNF.Secret.needsUniqueCheck #[scc]
            let needS ← Lean.Compiler.LCNF.Secret.needsSecretCheck #[scc]
            if needU || needS then
              checkedAcc := checkedAcc.push scc
            else
              uncheckedAcc := uncheckedAcc.push scc
          let checkedSccs ← if !checkedAcc.isEmpty then do
              let checkedBefore ← checkedAcc.mapM (runPart .pure .pure beforeExtract)
              let needS ← Lean.Compiler.LCNF.Secret.needsSecretCheck checkedBefore
              let checkedAfterU ← Lean.Compiler.LCNF.withPhase .mono <|
                Lean.Compiler.LCNF.Uniqueness.checkAndStrip checkedBefore
              if needS then
                -- `Secret.checkAndStrip` calls `secretPubResultExt.tag` / `secretFnExt.tag` which
                -- panics if `declName` already belongs to an imported module (`env.getModuleIdxFor?`).
                -- Imported `@[secret]` decls were already checked & tagged when their `.olean` was
                -- built; strip `lcDeclassify` and stamp `.unique` on secret heap types without
                -- re-tagging imported declarations.
                let envNow ← getEnv
                let allImported := checkedAfterU.all (·.all fun d => (envNow.getModuleIdxFor? d.name).isSome)
                if !allImported then
                  Lean.Compiler.LCNF.withPhase .mono <| Lean.Compiler.LCNF.Secret.checkAndStrip checkedAfterU
                else
                  Lean.Compiler.LCNF.withPhase .mono do
                    let isSecretHeapTy (ty : Expr) : CoreM Bool := do
                      let env ← getEnv
                      let fn := ty.consumeMData.getAppFn.consumeMData
                      match fn with
                      | .const n _ => return Lean.Compiler.LCNF.Secret.isSecretTypeOrBuf env n
                      | _ => return false
                    let castWord? (t : Expr) : Option (Name × Name) :=
                      if t.isConstOf ``USize then some (``USize.toUInt64, ``UInt64.toUSize)
                      else if t.isConstOf ``UInt8 then some (``UInt8.toUInt64, ``UInt64.toUInt8)
                      else if t.isConstOf ``UInt16 then some (``UInt16.toUInt64, ``UInt64.toUInt16)
                      else if t.isConstOf ``UInt32 then some (``UInt32.toUInt64, ``UInt64.toUInt32)
                      else none
                    let extractDeclassify? (val : Lean.Compiler.LCNF.LetValue .pure) : Option (Lean.Compiler.LCNF.Arg .pure) :=
                      match val with
                      | .const f _ args =>
                        if f == ``lcDeclassify && args.size == 3 then some args[2]!
                        else if f == ``lcDeclassify ++ `_redArg && args.size == 1 then some args[0]!
                        else none
                      | _ => none
                    let rec stripCode (fuel : Nat) (subst : Lean.Compiler.LCNF.FVarSubst .pure)
                        (code : Lean.Compiler.LCNF.Code .pure) :
                        Lean.Compiler.LCNF.CompilerM (Lean.Compiler.LCNF.Code .pure × Lean.Compiler.LCNF.FVarSubst .pure) := do
                      match fuel with
                      | 0 => return (code, subst)
                      | fuel + 1 =>
                      match code with
                      | .let ld k =>
                        if let some rawArg := extractDeclassify? ld.value then
                          let valArg := match rawArg with
                            | .fvar y => (subst[y]?).getD (.fvar y)
                            | a => a
                          if ld.type.isConstOf ``UInt64 then
                            let ld ← ld.updateValue (.const `CT.barrier64 [] #[valArg])
                            let (k', s') ← stripCode fuel subst k
                            return (code.updateLet! ld k', s')
                          else if let some (toU64, fromU64) := castWord? ld.type then
                            let u64Ty := mkConst ``UInt64
                            let d1 ← Lean.Compiler.LCNF.mkLetDecl (← Lean.Compiler.LCNF.mkFreshBinderName `_x) u64Ty (.const toU64 [] #[valArg])
                            let d2 ← Lean.Compiler.LCNF.mkLetDecl (← Lean.Compiler.LCNF.mkFreshBinderName `_x) u64Ty (.const `CT.barrier64 [] #[.fvar d1.fvarId])
                            let ld ← ld.updateValue (.const fromU64 [] #[.fvar d2.fvarId])
                            let (k', s') ← stripCode fuel subst k
                            return (.let d1 (.let d2 (.let ld k')), s')
                          else
                            Lean.Compiler.LCNF.eraseLetDecl ld
                            stripCode fuel (subst.insert ld.fvarId valArg) k
                        else
                          let (k', s') ← stripCode fuel subst k
                          return (code.updateLet! ld k', s')
                      | .fun fd k =>
                        let (v', s1) ← stripCode fuel subst fd.value
                        let fd ← fd.updateValue v'
                        let (k', s2) ← stripCode fuel s1 k
                        return (code.updateFun! fd k', s2)
                      | .jp jd k =>
                        let (v', s1) ← stripCode fuel subst jd.value
                        let jd ← jd.updateValue v'
                        let (k', s2) ← stripCode fuel s1 k
                        return (code.updateFun! jd k', s2)
                      | .cases cs =>
                        let mut sCur := subst
                        let mut alts' := #[]
                        for alt in cs.alts do
                          let (ac', sNext) ← stripCode fuel sCur alt.getCode
                          sCur := sNext
                          alts' := alts'.push (alt.updateCode ac')
                        return (code.updateAlts! alts', sCur)
                      | _ => return (code, subst)
                    let rec stampCode (fuel : Nat) (code : Lean.Compiler.LCNF.Code .pure) :
                        Lean.Compiler.LCNF.CompilerM (Lean.Compiler.LCNF.Code .pure) := do
                      match fuel with
                      | 0 => return code
                      | fuel + 1 =>
                      match code with
                      | .let ld k =>
                        let isConstOrLit := match ld.value with
                          | .const _ _ args => args.isEmpty
                          | .lit _ | .erased => true
                          | _ => false
                        let ld ← if !isConstOrLit && !ld.isUnique && (← isSecretHeapTy ld.type) then
                            ld.updateOwn .unique
                          else pure ld
                        return code.updateLet! ld (← stampCode fuel k)
                      | .fun fd k =>
                        let fd ← fd.updateValue (← stampCode fuel fd.value)
                        return code.updateFun! fd (← stampCode fuel k)
                      | .jp jd k =>
                        let ps ← jd.params.mapM fun p => do
                          if !p.borrow && !p.isUnique && (← isSecretHeapTy p.type) then
                            p.updateOwn .unique
                          else pure p
                        let jd ← jd.update jd.type ps (← stampCode fuel jd.value)
                        return code.updateFun! jd (← stampCode fuel k)
                      | .cases cs =>
                        let alts ← cs.alts.mapM fun alt => do
                          match alt with
                          | .alt ctorName ps k =>
                            let ps ← ps.mapM fun p => do
                              if !p.borrow && !p.isUnique && (← isSecretHeapTy p.type) then
                                p.updateOwn .unique
                              else pure p
                            return .alt ctorName ps (← stampCode fuel k)
                          | .default k => return .default (← stampCode fuel k)
                        return code.updateAlts! alts
                      | _ => return code
                    checkedAfterU.mapM fun scc => scc.mapM fun d => do
                      if Lean.Compiler.LCNF.Uniqueness.isFailedDecl (← getEnv) d.name then return d
                      let d ← match d.value with
                        | .code c =>
                          let (c', s') ← stripCode 100000 {} c
                          let c'' ← if s'.isEmpty then pure c' else Lean.Compiler.LCNF.replaceFVars c' s' (translator := false)
                          Lean.Compiler.LCNF.Decl.elimDeadVars { d with value := .code c'' }
                        | _ => pure d
                      let ps ← d.params.mapM fun p => do
                        if !p.borrow && !p.isUnique && (← isSecretHeapTy p.type) then
                          p.updateOwn .unique
                        else pure p
                      let resOwn ←
                        if !d.params.isEmpty && d.resultOwn != .unique && (← isSecretHeapTy d.type.getForallBody) then
                          pure .unique
                        else pure d.resultOwn
                      let val ← match d.value with
                        | .code c => pure (.code (← stampCode 100000 c))
                        | v => pure v
                      return { d with params := ps, resultOwn := resOwn, value := val }
              else pure checkedAfterU
            else pure #[]
          let uncheckedSccs ← uncheckedAcc.mapM (runPart .pure .pure beforeExtract)
          let extractPass := afterExtract.extract 0 1
          let postExtract := afterExtract.extract 1 afterExtract.size
          for ds in checkedSccs ++ uncheckedSccs do
            let ds ← runPart .pure .pure extractPass ds
            let ds ← disambiguateClosedTerms ds
            let ds ← runPart .pure .impure postExtract ds
            Lean.Compiler.LCNF.withPhase .impure do
              discard <| runPart .impure .impure manager.impurePasses ds))
      none
  else
    Elab.Term.elabTerm (← `(do Lean.Compiler.LCNF.main $declNames (← getOptions))) none

/-- Lower already-specialized mono declarations from an imported module's `extraConstNames`
    that were skipped by `specialize` due to `auxDeclCacheExt` hits, so `compile-module`
    does not emit dangling references to cached `*_spec_*` helpers. -/
local elab "compat_compile_cached_mono_decls " monoDecls:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Uniqueness.lendExt then
    Elab.Term.elabTerm
      (← `(do
        let ds : Array (Lean.Compiler.LCNF.Decl .pure) := $monoDecls
        if ds.isEmpty then return
        Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
          let manager ← Lean.Compiler.LCNF.getPassManager
          let isCheckEnabled := Lean.Compiler.compiler.check.get (← getOptions)
          let runPart (inPhase outPhase : Lean.Compiler.LCNF.Purity)
              (passes : Array Lean.Compiler.LCNF.Pass)
              (inDecls : Array (Lean.Compiler.LCNF.Decl inPhase)) :
              Lean.Compiler.LCNF.CompilerM (Array (Lean.Compiler.LCNF.Decl outPhase)) := do
            let mut state : (pu : Lean.Compiler.LCNF.Purity) × Array (Lean.Compiler.LCNF.Decl pu) := ⟨inPhase, inDecls⟩
            for pass in passes do
              let envBefore ← getEnv
              let hasImportedDecl := state.snd.any fun d => (envBefore.getModuleIdxFor? d.name).isSome
              let runAct :=
                Lean.Compiler.LCNF.withPhase pass.phase do
                  state.fst.withAssertPurity pass.phase.toPurity fun h =>
                    pass.run (h ▸ state.snd)
              let ds' ←
                if pass.name == `unboxScalars && hasImportedDecl then
                  withOptions (fun o => o.setBool `compiler.unboxScalars false) runAct
                else
                  runAct
              state := ⟨_, ds'⟩
              Lean.Compiler.LCNF.withPhase pass.phaseOut <|
                Lean.Compiler.LCNF.checkpoint pass.name state.snd (isCheckEnabled || pass.shouldAlwaysRunCheck)
            let out ← state.fst.withAssertPurity outPhase fun h => pure (h ▸ state.snd)
            return out
          let internalizeDecl (d : Lean.Compiler.LCNF.Decl .pure) :
              Lean.Compiler.LCNF.CompilerM (Lean.Compiler.LCNF.Decl .pure) :=
            (do
              let params ← d.params.mapM Lean.Compiler.LCNF.Internalize.internalizeParam
              let value : Lean.Compiler.LCNF.DeclValue .pure ← match d.value with
                | .code c => pure (.code (← Lean.Compiler.LCNF.Internalize.internalizeCode c))
                | .extern e => pure (.extern e)
              return { d with params, value }).run' {} {}
          let ds ← ds.mapM internalizeDecl
          let sccs ← Lean.Compiler.LCNF.splitScc ds
          let split := manager.monoPassesNoLambda.findIdx? (·.name == `extractClosed) |>.getD 0
          let beforeExtract := manager.monoPassesNoLambda.extract 0 split
          let afterExtract := manager.monoPassesNoLambda.extract split
          let extractPass := afterExtract.extract 0 1
          let postExtract := afterExtract.extract 1 afterExtract.size
          for scc in sccs do
            let scc ← runPart .pure .pure beforeExtract scc
            let scc ← runPart .pure .pure extractPass scc
            let scc ← disambiguateClosedTerms scc
            let scc ← runPart .pure .impure postExtract scc
            Lean.Compiler.LCNF.withPhase .impure do
              discard <| runPart .impure .impure manager.impurePasses scc))
      none
  else
    Elab.Term.elabTerm (← `(pure ())) none

/-- Compile already-imported declarations into `impureExt` cleanly without panicking on
    non-local `MapDeclarationExtension.insert` calls. -/
def compileImportedDecls (declNames : Array Name) : CoreM Unit :=
  compat_compile_imported_decls declNames

/-- Lower cached mono auxiliary declarations (e.g. `*_spec_*` from `extraConstNames`) into `impureExt`. -/
def compileCachedMonoDecls (decls : Array (Decl .pure)) : CoreM Unit :=
  compat_compile_cached_mono_decls decls

/-- Retrieve `LCNF.Decl .impure` from the current environment if present, otherwise run
    Lean's LCNF pipeline on `declName` inside `CoreM` to produce it without touching `lean4`. -/
def getOrCompileImpureDecl (declName : Name) : CoreM (Option (Decl .impure)) := do
  if let some d ← getLocalImpureDecl? declName then
    return some d
  compileImportedDecls #[declName]
  getLocalImpureDecl? declName

/-- Whether `n`'s terminal component is a `lean-silicon` compile-time metadata declaration (`__ls_*`). -/
def isLsMetaDeclName (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "__ls_globals" || s == "__ls_aligned_globals" || s == "__ls_weak_syms" ||
    s == "__ls_mod_inits" || s == "__ls_objc_imageinfo" ||
    s == "__ls_objc_classes" || s == "__ls_objc_global_blocks" ||
    s == "__ls_objc_stack_blocks" || s == "__ls_hfa_funcs"
  | _ => false

/-- Whether `n` is a `lean-silicon` metadata declaration or a compiler-generated auxiliary/closed
    declaration belonging to one. -/
def isLsMetaRelatedName : Name → Bool
  | .anonymous => false
  | .num p _ => isLsMetaRelatedName p
  | .str p s =>
    s == "__ls_globals" || s == "__ls_aligned_globals" || s == "__ls_weak_syms" ||
    s == "__ls_mod_inits" || s == "__ls_objc_imageinfo" ||
    s == "__ls_objc_classes" || s == "__ls_objc_global_blocks" ||
    s == "__ls_objc_stack_blocks" || s == "__ls_hfa_funcs" ||
    isLsMetaRelatedName p

/-- Ensure every computable declaration in `modName` (plus any explicit `declNames`) has been
    compiled into `impureExt` in `CoreM`, and return all transitively used local `Decl .impure`
    declarations in topological order. If `declNames` is empty, collects the whole module,
    including `._boxed` wrappers for `@[extern]` declarations and cross-module `explicitBoxing`
    wrappers (`lean-silicon#7`). -/
def compileAndCollectLocalDecls (modName : Name) (declNames : Array Name)
    (skipBoxed : Bool := false) : CoreM (Array (Decl .impure)) := do
  let env ← getEnv
  let mut modDecls : Array Name := #[]
  if let some modIdx := env.getModuleIdx? modName then
    if h : modIdx.toNat < env.header.moduleData.size then
      let mdata := env.header.moduleData[modIdx.toNat]
      for cname in mdata.constNames do
        -- Include `@[extern]` decls when `!skipBoxed` so `explicitBoxing` emits their `._boxed`
        -- wrappers (e.g. `_l_String_toByteArray___boxed`) into `impureExt`.
        if (!isExtern env cname || !skipBoxed) && !isLsMetaRelatedName cname &&
            (!skipBoxed || !isBoxedName cname) then
          if (← getImpureSignature? cname).isSome then
            if ← shouldGenerateCode cname then
              modDecls := modDecls.push cname
  let mut toCompile : Array Name := #[]
  let mut seen : NameSet := {}
  for dn in modDecls ++ declNames do
    if !seen.contains dn then
      seen := seen.insert dn
      if (← getLocalImpureDecl? dn).isNone then
        toCompile := toCompile.push dn
  if !toCompile.isEmpty then
    compileImportedDecls toCompile
  -- Fixpoint: lower any cached mono auxiliaries (e.g. `*_spec_*` hits in `auxDeclCacheExt`)
  -- owned by `modName` that are referenced by compiled decls (or their `._boxed` wrappers)
  -- but not yet in `impureExt`, and root `collectUsedDecls` on ALL local impure declarations
  -- (including cross-module `._boxed` wrappers synthesized by `explicitBoxing`).
  let mut localDecls : Array (Decl .impure) := #[]
  let modIdx? := env.getModuleIdx? modName
  for _ in [0 : 16] do
    let envCur ← getEnv
    let roots ←
      if declNames.isEmpty then
        let allLocal ← getLocalImpureDecls
        let mut rootSet : NameSet := {}
        let mut outRoots : Array Name := #[]
        let pushIfRoot (n : Name) (rs : NameSet) (arr : Array Name) : NameSet × Array Name :=
          if !rs.contains n && !isLsMetaRelatedName n && !isClosedTermName envCur n &&
              (!skipBoxed || !isBoxedName n) then
            (rs.insert n, arr.push n)
          else
            (rs, arr)
        for n in modDecls do
          let (rs, arr) := pushIfRoot n rootSet outRoots
          rootSet := rs; outRoots := arr
        for n in allLocal do
          let (rs, arr) := pushIfRoot n rootSet outRoots
          rootSet := rs; outRoots := arr
        pure outRoots
      else
        pure declNames
    let (ld, extSigs) ← collectUsedDecls roots
    localDecls := ld
    let mut missingMono : Array (Decl .pure) := #[]
    let mut seenMono : NameSet := {}
    if let some modIdx := modIdx? then
      for sig in extSigs do
        let candName := if isBoxedName sig.name then sig.name.getPrefix else sig.name
        if !seenMono.contains candName && !isExtern envCur candName &&
            !isLsMetaRelatedName candName &&
            envCur.getModuleIdxFor? candName == some modIdx then
          if (← getLocalImpureDecl? candName).isNone then
            if let some md ← getMonoDecl? candName then
              if md.value matches .code .. then
                seenMono := seenMono.insert candName
                missingMono := missingMono.push md
    if missingMono.isEmpty then
      break
    compileCachedMonoDecls missingMono
  let env ← getEnv
  let declIds := localDecls.map (·.name)
  let indexMap := getImpureDeclIndices env declIds
  let sorted := localDecls.qsort fun l r =>
    (indexMap[l.name]?.getD 0) < (indexMap[r.name]?.getD 0)
  return sorted

/-- Whether `n` is a local `@[always_inline]` / `@[macro_inline]` helper without an explicit `@[export]`. -/
def isLocalAlwaysInlineHelper (env : Environment) (n : Name) : Bool :=
  (getExportNameFor? env n).isNone &&
  match getInlineAttribute? env n with
  | some .alwaysInline | some .macroInline => true
  | _ => false

/-- Whether `n` (or the target of its `._boxed` wrapper) is a `private` unexported `@[always_inline]` / `@[macro_inline]` helper. -/
def isPrivateAlwaysInlineOrBoxed (env : Environment) (n : Name) : Bool :=
  let base := if isBoxedName n then n.getPrefix else n
  isPrivateName base && isLocalAlwaysInlineHelper env base

/-- Collect already-compiled local `Decl .impure` declarations from the current elaborated module
    (e.g. after `Elab.runFrontend`), without re-running `LCNF.main`. If `targetDecls` is empty,
    collects every local impure declaration in the module in topological order. -/
def collectCurrentModuleLocalDecls (targetDecls : Array Name)
    (skipBoxed : Bool := false) : CoreM (Array (Decl .impure)) := do
  let env ← getEnv
  let roots ←
    if targetDecls.isEmpty then
      let all ← getLocalImpureDecls
      pure <| all.filter fun n =>
        !isLsMetaRelatedName n && !isClosedTermName env n &&
        !isPrivateAlwaysInlineOrBoxed env n &&
        (!skipBoxed || (!isBoxedName n && !isLocalAlwaysInlineHelper env n))
    else
      pure targetDecls
  let (localDecls, _) ← collectUsedDecls roots
  let env ← getEnv
  let declIds := localDecls.map (·.name)
  let indexMap := getImpureDeclIndices env declIds
  let sorted := localDecls.qsort fun l r =>
    (indexMap[l.name]?.getD 0) < (indexMap[r.name]?.getD 0)
  return sorted

end LeanSilicon.Frontend.LeanCompat
