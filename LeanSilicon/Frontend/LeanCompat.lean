/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import Lean.Compiler.LCNF.EmitC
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

/-- Version-adaptive elaboration for `lean4-stack-v4` `@[secret]` function detection. -/
local elab "compat_is_secret_fn " env:term:max declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.isSecretFn then
    Elab.Term.elabTerm
      (← `(!isBoxedName $declName && (Lean.Compiler.LCNF.Secret.isSecretFn $env $declName || (`CT).isPrefixOf $declName)))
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

/-- Version-adaptive elaboration for `lean4-stack-v4` `Secret.getSecretSig?` (`paramPub`). -/
local elab "compat_secret_param_pub " declName:term:max : term => do
  let curEnv ← getEnv
  if curEnv.contains `Lean.Compiler.LCNF.Secret.getSecretSig? then
    Elab.Term.elabTerm
      (← `(do
        match ← Lean.Compiler.LCNF.Secret.getSecretSig? $declName with
        | some sig => return some sig.paramPub
        | none => return none))
      none
  else
    Elab.Term.elabTerm (← `(pure (none : Option (Array Bool)))) none

/-- Return `@pub` flags for a declaration's parameters when `lean4-stack-v4` metadata is available. -/
def getSecretParamPub? (declName : Name) : CoreM (Option (Array Bool)) :=
  compat_secret_param_pub declName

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

/-- Lookup the `@[extern]` C entry for `fn`, if any. -/
def getExternCEntry? (env : Environment) (fn : Name) : Option ExternEntry :=
  getExternAttrData? env fn |>.bind (getExternEntryFor · `c)

/-- Whether `fn` has a C `@[extern]` attribute. -/
def isExternCDecl (env : Environment) (fn : Name) : Bool :=
  isExternC env fn

/-- Lookup the `LCNF.Signature .impure` of a local or imported declaration. -/
def lookupImpureSig? (declName : Name) : CoreM (Option (Signature .impure)) :=
  getImpureSignature? declName

/-- Retrieve `LCNF.Decl .impure` from the current environment if present, otherwise run
    Lean's LCNF pipeline on `declName` inside `CoreM` to produce it without touching `lean4`. -/
def getOrCompileImpureDecl (declName : Name) : CoreM (Option (Decl .impure)) := do
  if let some d ← getLocalImpureDecl? declName then
    return some d
  Lean.Compiler.LCNF.main #[declName] (← getOptions)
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
    declarations in topological order. If `declNames` is empty, collects the whole module. -/
def compileAndCollectLocalDecls (modName : Name) (declNames : Array Name)
    (skipBoxed : Bool := false) : CoreM (Array (Decl .impure)) := do
  let env ← getEnv
  let mut modDecls : Array Name := #[]
  if let some modIdx := env.getModuleIdx? modName then
    if h : modIdx.toNat < env.header.moduleData.size then
      let mdata := env.header.moduleData[modIdx.toNat]
      for cname in mdata.constNames do
        if !isExtern env cname && !isLsMetaRelatedName cname &&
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
    Lean.Compiler.LCNF.main toCompile (← getOptions)
  let roots :=
    if declNames.isEmpty then
      modDecls.filter fun n => !isLsMetaRelatedName n && !isClosedTermName env n && (!skipBoxed || !isBoxedName n)
    else
      declNames
  let (localDecls, _) ← collectUsedDecls roots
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
