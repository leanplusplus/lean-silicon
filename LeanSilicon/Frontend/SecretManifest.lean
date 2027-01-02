/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import Lean.Compiler.LCNF.EmitUtil
import Lean.Compiler.LCNF.SimpleGroundExpr
import LeanSilicon.LowIR.AST
import LeanSilicon.Target.Triple
import LeanSilicon.Frontend.LeanCompat

/-!
  Native `.secret.json` audit manifest generator for `lean-silicon` (`lean-silicon#3`).

  Matches `leanplusplus/lean4`'s `Lean.Compiler.BinCheck.Manifest.SecretManifest` schema
  (`isa`, `symbols`, `secretRegs`, `pubRegs`, `objShapes`, `expectWipeBytes`,
  `expectStackWipeBytes`, `tier`, `expectClean`, `expectedKinds`) across both x86-64 ELF64
  (6 GP arg regs `arg0..arg5`, `xmm0..xmm7`) and ARM64 Mach-O/ELF64 (8 GP arg regs
  `arg0..arg7`, `v0..v7`), while compiling cleanly on both `leanplusplus/lean4` and
  upstream `v4.35.0`.
-/

namespace LeanSilicon.Frontend.SecretManifest

open Lean
open Lean.Compiler
open Lean.Compiler.LCNF
open LeanSilicon.LowIR
open LeanSilicon.Target
open LeanSilicon.Frontend.LeanCompat

/-- Pointer-passed secret object argument in `.secret.json` (must contain ONLY `"reg"`). -/
structure SecretObjShape where
  reg : String
  deriving Repr, BEq, Inhabited

/-- Per-symbol audit contract in `.secret.json`. -/
structure SecretSymbolSpec where
  symbol               : String
  secretRegs           : Array String := #[]
  pubRegs              : Array String := #[]
  objShapes            : Array SecretObjShape := #[]
  expectWipeBytes      : Nat := 0
  expectStackWipeBytes : Nat := 0
  tier                 : String := "fast"
  expectClean          : Bool := true
  expectedKinds        : Array String := #[]
  deriving Repr, BEq, Inhabited

/-- Top-level `.secret.json` manifest matching `Lean.Compiler.BinCheck.Manifest.SecretManifest`. -/
structure SecretManifest where
  isa     : String := "auto"
  symbols : Array SecretSymbolSpec := #[]
  deriving Repr, BEq, Inhabited

def SecretObjShape.toJson (o : SecretObjShape) : Json :=
  Json.mkObj [("reg", Json.str o.reg)]

def SecretSymbolSpec.toJson (s : SecretSymbolSpec) : Json :=
  let stackFields : List (String × Json) :=
    if s.expectStackWipeBytes > 0 then
      [("expectStackWipeBytes", Json.num s.expectStackWipeBytes)]
    else []
  Json.mkObj ([
    ("symbol", Json.str s.symbol),
    ("secretRegs", Json.arr (s.secretRegs.map Json.str)),
    ("pubRegs", Json.arr (s.pubRegs.map Json.str)),
    ("objShapes", Json.arr (s.objShapes.map SecretObjShape.toJson)),
    ("expectWipeBytes", Json.num s.expectWipeBytes)
  ] ++ stackFields ++ [
    ("tier", Json.str s.tier),
    ("expectClean", Json.bool s.expectClean),
    ("expectedKinds", Json.arr (s.expectedKinds.map Json.str))
  ])

def SecretManifest.toJson (m : SecretManifest) : Json :=
  Json.mkObj [
    ("isa", Json.str m.isa),
    ("symbols", Json.arr (m.symbols.map SecretSymbolSpec.toJson))
  ]

def SecretManifest.renderJson (m : SecretManifest) : String :=
  m.toJson.pretty

def isaStringOfArch : TargetArch → String
  | .x86_64 => "x86_64"
  | .arm64  => "arm64"

private def maxGpArgRegsOfArch : TargetArch → Nat
  | .x86_64 => 6
  | .arm64  => 8

private def fpArgPrefixOfArch : TargetArch → String
  | .x86_64 => "xmm"
  | .arm64  => "v"

private def ctorWipePayloadBytes (cw : SecretCtorWipeCompat) (alreadyReleasedObjs : Bool) : Nat :=
  if !alreadyReleasedObjs && !cw.secretChildren.isEmpty then
    0
  else
    8 * (cw.info.size + cw.info.usize) + cw.info.ssize

private def wipeInfoMinBytes (w : SecretWipeInfoCompat) (alreadyReleasedObjs : Bool) : Nat :=
  match w with
  | .single cw => ctorWipePayloadBytes cw alreadyReleasedObjs
  | .multi _ hasScalar refCtors =>
    if hasScalar then
      0
    else if h : 0 < refCtors.size then
      refCtors.foldl (init := ctorWipePayloadBytes refCtors[0] alreadyReleasedObjs) fun acc cw =>
        Nat.min acc (ctorWipePayloadBytes cw alreadyReleasedObjs)
    else
      0
  | .container .. | .array .. => 0

private def minOptNat : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

private def isInlineOrAllocLet (env : Environment) (decl : LetDecl .impure) : Bool :=
  match decl.value with
  | .lit .. | .erased | .oproj .. | .uproj .. | .sproj .. | .fvar ..
  | .ctor .. | .reuse .. | .box .. | .unbox .. | .isShared .. | .reset .. => true
  | .fap fn _ =>
    match fn with
    | `CT.barrier64 | `lean_ct_barrier_u64 | `CT.mask64 | `CT.select64 | `CT.isZero64
    | `UInt64.add | `UInt64.sub | `UInt64.mul | `UInt64.land | `UInt64.lor | `UInt64.xor
    | `UInt64.shiftLeft | `UInt64.shiftRight | `UInt64.complement | `UInt64.decEq | `UInt64.beq
    | `UInt64.decLt | `UInt64.decLe | `instDecidableEqUInt64
    | `UInt32.add | `UInt32.sub | `UInt32.mul | `UInt32.land | `UInt32.lor | `UInt32.xor
    | `UInt32.shiftLeft | `UInt32.shiftRight | `UInt32.decEq | `UInt32.beq | `instDecidableEqUInt32
    | `UInt16.add | `UInt16.sub | `UInt16.land | `UInt16.lor | `UInt16.xor | `UInt16.decEq
    | `UInt16.beq | `instDecidableEqUInt16
    | `UInt8.add | `UInt8.sub | `UInt8.land | `UInt8.lor | `UInt8.xor | `UInt8.decEq | `UInt8.beq
    | `instDecidableEqUInt8 | `USize.add | `USize.sub | `USize.mul | `USize.land | `USize.lor
    | `USize.xor | `USize.shiftLeft | `USize.shiftRight | `USize.complement | `USize.decEq
    | `USize.beq | `instDecidableEqUSize | `Bool.not | `Bool.and | `Bool.or | `Bool.xor
    | `instDecidableEqBool => true
    | _ =>
      match LeanCompat.getExternCEntry? env fn with
      | some (.standard _ cfn) =>
        cfn.startsWith "lean_uint" || cfn.startsWith "lean_usize_" ||
        cfn.startsWith "lean_bool_" || cfn == "lean_ct_barrier_u64" ||
        cfn.startsWith "lean_alloc_"
      | _ => false
  | _ => false

/-- Collect stack-local constructor allocations in `code`. -/
private partial def collectStackLocalCtors (code : Code .impure) : Array (FVarId × CtorInfo) :=
  go code #[]
where
  go (c : Code .impure) (acc : Array (FVarId × CtorInfo)) : Array (FVarId × CtorInfo) :=
    match c with
    | .let ld k =>
      let acc' :=
        match ld.value with
        | .ctor info .. =>
          if LeanCompat.isStackLocalLet ld then acc.push (ld.fvarId, info) else acc
        | _ => acc
      go k acc'
    | .jp jd k => go k (go jd.value acc)
    | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .setTag (k := k) ..
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. => go k acc
    | .cases cs => cs.alts.foldl (init := acc) fun a alt => go alt.getCode a
    | .jmp .. | .return .. | .unreach .. => acc

/-- Compute the minimum guaranteed wiped payload bytes across all reachable `free`/`ret`
    checkpoints for owned `@*` secret object parameters in `trackedObjParams`. -/
private partial def computeExpectWipeBytes (env : Environment) (currFn : Name)
    (code : Code .impure) (wipeMap : Std.HashMap FVarId SecretWipeInfoCompat)
    (stackLocals : Std.HashMap FVarId CtorInfo)
    (trackedObjParams : FVarIdSet) : Nat :=
  if trackedObjParams.isEmpty then
    0
  else
    (go code {} {} {} 0 none).getD 0
where
  go (c : Code .impure) (jps : Std.HashMap FVarId (Code .impure)) (visitedJps : FVarIdSet)
      (wipedVars : FVarIdSet) (wiped : Nat) (minCp : Option Nat) : Option Nat :=
    match c with
    | .jp jd k =>
      go k (jps.insert jd.fvarId jd.value) visitedJps wipedVars wiped minCp
    | .jmp j _ =>
      if visitedJps.contains j then
        minOptNat minCp (some wiped)
      else if let some body := jps[j]? then
        go body jps (visitedJps.insert j) wipedVars wiped minCp
      else
        minOptNat minCp (some 0)
    | .let ld k =>
      let isSelfTail := match k with
        | .return y =>
          match ld.value with
          | .fap fn _ => y == ld.fvarId && fn == currFn
          | _ => false
        | _ => false
      if isSelfTail then
        minOptNat minCp (some wiped)
      else if isInlineOrAllocLet env ld then
        go k jps visitedJps wipedVars wiped minCp
      else
        go k jps visitedJps {} 0 minCp
    | .dec x _ _ persistent _ k =>
      if persistent then
        go k jps visitedJps wipedVars wiped minCp
      else if let some ci := stackLocals[x]? then
        if ci.size == 0 then
          go k jps visitedJps wipedVars wiped minCp
        else
          go k jps visitedJps {} 0 minCp
      else if trackedObjParams.contains x then
        match wipeMap[x]? with
        | some wi =>
          let b := if wipedVars.contains x then 0 else wipeInfoMinBytes wi (alreadyReleasedObjs := false)
          let wiped' := wiped + b
          let cp := if b > 0 then wiped' else wiped
          go k jps visitedJps (wipedVars.insert x) wiped' (minOptNat minCp (some cp))
        | none =>
          go k jps visitedJps {} 0 minCp
      else
        go k jps visitedJps {} 0 minCp
    | .del x k =>
      if stackLocals.contains x then
        go k jps visitedJps wipedVars wiped minCp
      else if trackedObjParams.contains x then
        match wipeMap[x]? with
        | some wi =>
          let b := if wipedVars.contains x then 0 else wipeInfoMinBytes wi (alreadyReleasedObjs := true)
          let wiped' := wiped + b
          go k jps visitedJps (wipedVars.insert x) wiped' (minOptNat minCp (some wiped'))
        | none =>
          go k jps visitedJps wipedVars wiped (minOptNat minCp (some wiped))
      else
        go k jps visitedJps wipedVars wiped (minOptNat minCp (some wiped))
    | .inc (k := k) .. | .setTag (k := k) ..
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. =>
      go k jps visitedJps wipedVars wiped minCp
    | .cases cs =>
      cs.alts.foldl (init := none) fun acc alt =>
        minOptNat acc (go alt.getCode jps visitedJps wipedVars wiped minCp)
    | .return _ =>
      minOptNat minCp (some wiped)
    | .unreach _ =>
      none

private def secretStackPayloadBytes64 (info : CtorInfo) : Nat :=
  8 * (info.size + info.usize) + info.ssize

/-- Build `.secret.json` symbol specs for a single `@[secret]` declaration. -/
def buildSecretManifestSpecsForDecl (arch : TargetArch) (decl : Decl .impure) (baseName : String)
    (scrubBytes? : Option Nat) (wipeMap : Std.HashMap FVarId SecretWipeInfoCompat)
    (code : Code .impure) : CoreM (Array SecretSymbolSpec) := do
  let env ← getEnv
  let paramPub? ← LeanCompat.getSecretParamPub? decl.name
  let monoParams? := (← getMonoDecl? decl.name).map (·.params)
  let maxGp := maxGpArgRegsOfArch arch
  let fpPref := fpArgPrefixOfArch arch
  let mut secretRegs : Array String := #[]
  let mut pubRegs : Array String := #[]
  let mut objShapes : Array SecretObjShape := #[]
  let mut trackedObjParams : FVarIdSet := {}
  let mut gpIdx : Nat := 0
  let mut fpIdx : Nat := 0
  for h : i in 0...decl.params.size do
    let p := decl.params[i]
    if p.type.isVoid then
      continue
    let reg? : Option String ← do
      if p.type == ImpureType.float || p.type == ImpureType.float32 then
        let r := if fpIdx < 8 then some s!"{fpPref}{fpIdx}" else none
        fpIdx := fpIdx + 1
        pure r
      else
        let r := if gpIdx < maxGp then some s!"arg{gpIdx}" else none
        gpIdx := gpIdx + 1
        pure r
    let some reg := reg? | continue
    let isSecretHeapObj :=
      wipeMap.contains p.fvarId ||
      (monoParams?.bind (·[i]?)).any fun mp =>
        match mp.type.consumeMData.getAppFn.consumeMData with
        | .const n _ => LeanCompat.isSecretTypeOrBuf env n
        | _ => false
    let isPub := p.type.isErased || (paramPub?.bind (·[i]?)).getD false
    let isPossibleRef := p.type == ImpureType.object || p.type == ImpureType.tobject
    if isSecretHeapObj && isPossibleRef then
      objShapes := objShapes.push { reg }
      if !p.borrow && wipeMap.contains p.fvarId then
        trackedObjParams := trackedObjParams.insert p.fvarId
    else if isPub then
      pubRegs := pubRegs.push reg
    else if isPossibleRef then
      objShapes := objShapes.push { reg }
      if !p.borrow && wipeMap.contains p.fvarId then
        trackedObjParams := trackedObjParams.insert p.fvarId
    else
      secretRegs := secretRegs.push reg
  let stackLocalOrder := collectStackLocalCtors code
  let stackLocals := stackLocalOrder.foldl (init := ({} : Std.HashMap FVarId CtorInfo))
    fun acc (fv, ci) => acc.insert fv ci
  let expectWipeBytes := computeExpectWipeBytes env decl.name code wipeMap stackLocals trackedObjParams
  let expectStackWipeBytes := stackLocalOrder.foldl (init := 0) fun acc (_, ci) =>
    if LeanCompat.isSecretCtor env ci.name then
      acc + secretStackPayloadBytes64 ci
    else
      acc
  if scrubBytes?.isSome then
    return #[
      { symbol := baseName ++ "___secret_body", secretRegs, pubRegs, objShapes, expectWipeBytes, expectStackWipeBytes },
      { symbol := baseName, secretRegs, pubRegs, objShapes, expectWipeBytes := 0, expectStackWipeBytes := 0 }
    ]
  else
    return #[{ symbol := baseName, secretRegs, pubRegs, objShapes, expectWipeBytes, expectStackWipeBytes }]

/-- Build a complete `.secret.json` manifest for a list of compiled `Decl .impure` declarations. -/
def buildSecretManifestForDecls (arch : TargetArch) (localDecls : Array (Decl .impure)) :
    CoreM SecretManifest := do
  let env ← getEnv
  let mut symbols : Array SecretSymbolSpec := #[]
  for decl in localDecls do
    if LeanCompat.isLsMetaRelatedName decl.name ||
       hasInitAttr env decl.name || isSimpleGroundDecl env decl.name then
      continue
    if decl.params.isEmpty || !LeanCompat.isSecretFnForManifest env decl.name then
      continue
    match decl.value with
    | .extern .. =>
      if !LeanCompat.isBuiltinSecretFn decl.name then
        if let some externName := getExternNameFor env `c decl.name then
          let dummyCode : Code .impure := .unreach decl.type
          let wipeMap ← LeanCompat.collectSecretWipeMapCompat decl dummyCode
          let specs ← buildSecretManifestSpecsForDecl arch decl externName none wipeMap dummyCode
          symbols := symbols ++ specs
    | .code code =>
      let baseName := LeanCompat.symbolNameOf env decl.name
      let scrubBytes? :=
        if !isBoxedName decl.name then
          LeanCompat.getSecretScrubBytes? env decl.name
        else
          none
      let wipeMap ← LeanCompat.collectSecretWipeMapCompat decl code
      let specs ← buildSecretManifestSpecsForDecl arch decl baseName scrubBytes? wipeMap code
      symbols := symbols ++ specs
  return { isa := isaStringOfArch arch, symbols }

/-- Build a `.secret.json` manifest directly from `LowIR.Module` (for `compile-mini --secret`). -/
def buildSecretManifestForLowMod (arch : TargetArch) (lowMod : LowIR.Module) : SecretManifest := Id.run do
  let maxGp := maxGpArgRegsOfArch arch
  let fpPref := fpArgPrefixOfArch arch
  let mut symbols : Array SecretSymbolSpec := #[]
  for fn in lowMod.funcs do
    if !fn.secret || fn.params.isEmpty then
      continue
    let mut secretRegs : Array String := #[]
    let mut pubRegs : Array String := #[]
    let mut objShapes : Array SecretObjShape := #[]
    let mut gpIdx : Nat := 0
    let mut fpIdx : Nat := 0
    for i in [0 : fn.params.size] do
      let pv := fn.params[i]!
      let ty := fn.paramTy i
      let mut reg? : Option String := none
      if ty.isFloat then
        if fpIdx < 8 then reg? := some s!"{fpPref}{fpIdx}"
        fpIdx := fpIdx + 1
      else
        if gpIdx < maxGp then reg? := some s!"arg{gpIdx}"
        gpIdx := gpIdx + 1
      if let some reg := reg? then
        if fn.secretPtrParams.contains pv then
          objShapes := objShapes.push { reg }
        else if fn.secretParams.contains pv || (fn.secretParams.isEmpty && fn.secretPtrParams.isEmpty) then
          secretRegs := secretRegs.push reg
        else
          pubRegs := pubRegs.push reg
    let expectStackWipeBytes := fn.stackSlots.foldl (init := 0) fun acc sl =>
      if sl.secret then acc + sl.sizeBytes else acc
    symbols := symbols.push {
      symbol := fn.symbol
      secretRegs
      pubRegs
      objShapes
      expectWipeBytes := 0
      expectStackWipeBytes
    }
  return { isa := isaStringOfArch arch, symbols }

end LeanSilicon.Frontend.SecretManifest
