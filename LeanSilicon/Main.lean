import Lean
import LeanSilicon.LowIR.AST
import LeanSilicon.LowIR.Check
import LeanSilicon.Target.Triple
import LeanSilicon.Target.X86.Emit
import LeanSilicon.Target.ARM64.Emit
import LeanSilicon.Object.ELF64
import LeanSilicon.Object.MachO64
import LeanSilicon.Frontend.ImpureBridge
import LeanSilicon.Frontend.SecretManifest
import LeanSilicon.Frontend.MiniLower
import LeanSilicon.Runtime.MiniRt
import LeanSilicon.Verify.X86Sim
import LeanSilicon.Daemon

namespace LeanSilicon.Main

open Lean
open LeanSilicon.LowIR
open LeanSilicon.Target
open LeanSilicon.Target.X86_64
open LeanSilicon.Target.ARM64
open LeanSilicon.Object.ELF64
open LeanSilicon.Object.MachO64
open LeanSilicon.Frontend.ImpureBridge
open LeanSilicon.Frontend.SecretManifest
open LeanSilicon.Frontend.MiniLower
open LeanSilicon.Runtime.MiniRt
open LeanSilicon.Verify.X86Sim

structure CliOpts where
  arch : TargetArch := .x86_64
  march : ArmArch := .lse
  format? : Option ObjFormat := none
  platform : ApplePlatform := .macos 14 0
  minOs? : Option (Nat × Nat) := none
  emitInit : Bool := true
  emitMain : Bool := true
  skipBoxed : Bool := false
  wipeHook? : Option String := none
  secretManifestPath? : Option System.FilePath := none
  emitSecretManifest : Bool := false
  setupPath? : Option System.FilePath := none
  modName? : Option Name := none
  verifyRoundTrip : Bool := false
  hiddenVisibility : Bool := false
  functionSections : Bool := true
  quiet : Bool := false
  deriving Repr

private def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<lean-silicon>"
    fileMap := FileMap.ofString ""
  }
  let state : Core.State := { env }
  match ← (x.run ctx state).toIO' with
  | .ok (a, _) => return a
  | .error e =>
    let msg ← e.toMessageData.toString
    throw <| IO.userError s!"CoreM error: {msg}"

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr Name.anonymous

private def parseMinOs (s : String) : Except String (Nat × Nat) :=
  match s.splitOn "." with
  | [majS] =>
    match majS.toNat? with
    | some maj => .ok (maj, 0)
    | none => .error s!"invalid --minos version: {s}"
  | [majS, minS] =>
    match majS.toNat?, minS.toNat? with
    | some maj, some min => .ok (maj, min)
    | _, _ => .error s!"invalid --minos version: {s}"
  | _ => .error s!"invalid --minos version: {s}"

private def emitLowMod (opts : CliOpts) (globals : Array GlobalDef) (funcs : Array LowIR.Func)
    (outObjPath : System.FilePath) (modStr : String) : IO UInt32 := do
  let fmt := opts.format?.getD (match opts.arch with | .x86_64 => .elf64 | .arm64 => .macho64)
  let plat := match opts.minOs? with
    | some (maj, min) => opts.platform.withMinOS maj min
    | none => opts.platform
  match opts.arch, fmt with
  | .x86_64, .elf64 =>
    let mut emitted : Array EmittedFunc := #[]
    for fn in funcs do
      match compileFunc fn with
      | .ok ef =>
        if opts.verifyRoundTrip then
          match checkEncodeRoundTrip ef with
          | .ok n =>
            if !opts.quiet then
              IO.println s!"  [X86-64] {fn.name} ({ef.symbol}): {n} insns, {ef.code.size} bytes, secret={ef.secret}"
            emitted := emitted.push ef
          | .error e => IO.eprintln s!"round-trip error in {fn.name}: {e}"; return 1
        else
          if !opts.quiet then
            IO.println s!"  [X86-64] {fn.name} ({ef.symbol}): {ef.insns.size} insns, {ef.code.size} bytes, secret={ef.secret}"
          emitted := emitted.push ef
      | .error e => IO.eprintln s!"emit error in {fn.name}: {e}"; return 1
    let obj := emitObject globals emitted opts.hiddenVisibility opts.functionSections
    IO.FS.writeBinFile outObjPath obj
    IO.println s!"compiled {modStr} [x86_64/elf64]: {emitted.size} funcs, {globals.size} globals -> {outObjPath} ({obj.size} bytes)"
    return 0
  | .arm64, .macho64 | .arm64, .elf64 =>
    let mut emitted : Array EmittedArmFunc := #[]
    for fn in funcs do
      match compileArmFunc fn opts.march with
      | .ok ef =>
        if !opts.quiet then
          IO.println s!"  [ARM64]  {fn.name} ({ef.symbol}): {ef.insns.size} insns, {ef.code.size} bytes, secret={ef.secret}"
        emitted := emitted.push ef
      | .error e => IO.eprintln s!"ARM64 emit error in {fn.name}: {e}"; return 1
    let obj :=
      if fmt == .macho64 then emitArm64MachO globals emitted plat
      else emitArm64Object globals emitted opts.hiddenVisibility opts.functionSections
    let fmtName := if fmt == .macho64 then "macho64" else "elf64"
    IO.FS.writeBinFile outObjPath obj
    IO.println s!"compiled {modStr} [arm64/{fmtName}]: {emitted.size} funcs, {globals.size} globals -> {outObjPath} ({obj.size} bytes)"
    return 0
  | .x86_64, .macho64 =>
    IO.eprintln "error: x86_64 Mach-O is not supported; use --format elf64 or --arch arm64"
    return 1

private def allowedSecretCallsOf (wipeHook? : Option String) : Array String :=
  #[
    "lean_wipe_free_ctor", "lean_wipe_bytes",
    "lean_free_object", "lean_free_small_object", "lean_alloc_object",
    "lean_scrub_stack",
    "lean_secret_buf_alloc", "lean_secret_buf_size", "lean_secret_buf_uget",
    "lean_secret_buf_uset", "lean_secret_buf_ct_eq", "lean_secret_buf_wipe"
  ] ++ (wipeHook?.toList.toArray)

private def writeSecretManifestIfRequested (opts : CliOpts) (outObjPath : System.FilePath)
    (manifest : SecretManifest) : IO Unit := do
  match opts.secretManifestPath? with
  | some p =>
    IO.FS.writeFile p (manifest.renderJson ++ "\n")
    if !opts.quiet then
      IO.println s!"  [SECRET-MANIFEST] wrote {manifest.symbols.size} symbol(s) -> {p}"
  | none =>
    if opts.emitSecretManifest && !manifest.symbols.isEmpty then
      let autoPath : System.FilePath := s!"{outObjPath}.secret.json"
      IO.FS.writeFile autoPath (manifest.renderJson ++ "\n")
      if !opts.quiet then
        IO.println s!"  [SECRET-MANIFEST] wrote {manifest.symbols.size} symbol(s) -> {autoPath}"

unsafe def compileModuleDecls (opts : CliOpts) (modStr : String) (outObjPath : System.FilePath)
    (declStrs : List String) (wholeModule : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modName := parseName modStr
  let env ← importModules #[{ module := modName, importAll := true }] {} 0 (loadExts := true)
  if wholeModule then
    let targetDecls := declStrs.toArray.map parseName
    let (lowMod, manifest) ← runCore env do
      match ← compileModuleToLowIRWithDecls modName targetDecls opts.emitInit opts.wipeHook? opts.emitMain opts.skipBoxed with
      | .ok (m, localDecls) =>
        let man ←
          if opts.secretManifestPath?.isSome || opts.emitSecretManifest then
            buildSecretManifestForDecls opts.arch localDecls
          else
            pure { isa := isaStringOfArch opts.arch }
        return (m, man)
      | .error e => throwError "compileModuleToLowIR failed: {e}"
    let errs := checkModuleWithCallees lowMod (allowedSecretCallsOf opts.wipeHook?)
    if !errs.isEmpty then
      for e in errs do IO.eprintln s!"check error: {e}"
      return 1
    let rc ← emitLowMod opts lowMod.globals lowMod.funcs outObjPath modStr
    if rc == 0 then
      writeSecretManifestIfRequested opts outObjPath manifest
    return rc
  else
    let mut lowFuncs : Array LowIR.Func := #[]
    let mut compiledDecls : Array (Lean.Compiler.LCNF.Decl .impure) := #[]
    for ds in declStrs do
      let dn := parseName ds
      let (fns, decl) ← runCore env do
        let some d ← LeanSilicon.Frontend.LeanCompat.getOrCompileImpureDecl dn
          | throwError "no LCNF.Decl .impure found for {dn}"
        match ← lowerImpureDeclWithUnbox d (wipeHook? := opts.wipeHook?) (skipBoxed := opts.skipBoxed) with
        | .ok fs => return (fs, d)
        | .error e => throwError "ImpureBridge failed on {dn}: {e}"
      for fn in fns do
        let errs := checkFunc fn
        if !errs.isEmpty then
          for e in errs do IO.eprintln s!"check error in {dn}: {e}"
          return 1
        lowFuncs := lowFuncs.push fn
      compiledDecls := compiledDecls.push decl
    let rc ← emitLowMod opts #[] lowFuncs outObjPath modStr
    if rc == 0 && (opts.secretManifestPath?.isSome || opts.emitSecretManifest) then
      let manifest ← runCore env (buildSecretManifestForDecls opts.arch compiledDecls)
      writeSecretManifestIfRequested opts outObjPath manifest
    return rc

/-- Elaborate a standalone `.lean` source file directly (checking all theorems, `@[secret]`, and
    `@*` uniqueness checks in-process) and compile it straight to a native object file with zero C.
    When `--setup <Mod>.setup.json` is passed, uses Lake's `ModuleSetup` for exact module name,
    package prefix (`lp_<pkg>_*` / `initialize_<pkg>_<Mod>`), `importArts`, and compiler options. -/
unsafe def compileSourceFile (opts : CliOpts) (filePath : System.FilePath)
    (outObjPath : System.FilePath) (declStrs : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile filePath
  let setup? ← match opts.setupPath? with
    | some sp => pure (some (← ModuleSetup.load sp))
    | none => pure none
  let modName : Name :=
    match opts.modName?, setup? with
    | some n, _ => n
    | none, some s => s.name
    | none, none => Name.mkSimple (filePath.fileStem.getD "Main")
  let frontendOpts := Elab.async.set {} false
  let env? ← Elab.runFrontend input frontendOpts filePath.toString modName (setup? := setup?)
  let some env := env?
    | do
        IO.eprintln s!"elaboration failed for {filePath}"
        return 1
  let targetDecls := declStrs.toArray.map parseName
  let (lowMod, manifest) ← runCore env do
    match ← compileCurrentModuleToLowIRWithDecls modName targetDecls opts.emitInit opts.wipeHook? opts.emitMain opts.skipBoxed with
    | .ok (m, localDecls) =>
      let man ←
        if opts.secretManifestPath?.isSome || opts.emitSecretManifest then
          buildSecretManifestForDecls opts.arch localDecls
        else
          pure { isa := isaStringOfArch opts.arch }
      return (m, man)
    | .error e => throwError "compileCurrentModuleToLowIR failed: {e}"
  let errs := checkModuleWithCallees lowMod (allowedSecretCallsOf opts.wipeHook?)
  if !errs.isEmpty then
    for e in errs do IO.eprintln s!"check error: {e}"
    return 1
  let rc ← emitLowMod opts lowMod.globals lowMod.funcs outObjPath modName.toString
  if rc == 0 then
    writeSecretManifestIfRequested opts outObjPath manifest
  return rc

private def parseFlags (args : List String) (opts : CliOpts := {}) :
    Except String (CliOpts × List String) :=
  match args with
  | "--target" :: triple :: rest => do
    let spec ← parseTargetTriple triple
    parseFlags rest {
      opts with
      arch := spec.arch
      format? := some spec.format
      platform := spec.platform
    }
  | "--arch" :: "x86_64" :: rest | "--arch" :: "x86-64" :: rest =>
    parseFlags rest { opts with arch := .x86_64 }
  | "--arch" :: "arm64" :: rest | "--arch" :: "aarch64" :: rest =>
    parseFlags rest { opts with arch := .arm64 }
  | "--march" :: m :: rest => do
    parseFlags rest { opts with march := ← parseArmArch m }
  | "--format" :: "elf64" :: rest =>
    parseFlags rest { opts with format? := some .elf64 }
  | "--format" :: "macho64" :: rest | "--format" :: "macho" :: rest =>
    parseFlags rest { opts with format? := some .macho64 }
  | "--platform" :: "macos" :: rest =>
    parseFlags rest { opts with platform := .macos 14 0 }
  | "--platform" :: "ios" :: rest =>
    parseFlags rest { opts with platform := .ios 16 0 }
  | "--platform" :: "iossim" :: rest =>
    parseFlags rest { opts with platform := .iosSimulator 17 0 }
  | "--platform" :: "maccatalyst" :: rest =>
    parseFlags rest { opts with platform := .macCatalyst 17 0 }
  | "--minos" :: ver :: rest => do
    let v ← parseMinOs ver
    parseFlags rest { opts with minOs? := some v }
  | "--no-init" :: rest =>
    parseFlags rest { opts with emitInit := false }
  | "--no-main" :: rest =>
    parseFlags rest { opts with emitMain := false }
  | "--no-boxed" :: rest =>
    parseFlags rest { opts with skipBoxed := true }
  | "--wipe-hook" :: sym :: rest =>
    parseFlags rest { opts with wipeHook? := some sym }
  | "--secret-manifest" :: p :: rest =>
    parseFlags rest { opts with secretManifestPath? := some p }
  | "--emit-secret-manifest" :: rest =>
    parseFlags rest { opts with emitSecretManifest := true }
  | "--setup" :: p :: rest =>
    parseFlags rest { opts with setupPath? := some p }
  | "--mod-name" :: m :: rest =>
    parseFlags rest { opts with modName? := some (parseName m) }
  | "--verify-roundtrip" :: rest =>
    parseFlags rest { opts with verifyRoundTrip := true }
  | "--visibility" :: "hidden" :: rest =>
    parseFlags rest { opts with hiddenVisibility := true }
  | "--visibility" :: "default" :: rest =>
    parseFlags rest { opts with hiddenVisibility := false }
  | "--function-sections" :: rest =>
    parseFlags rest { opts with functionSections := true }
  | "--no-function-sections" :: rest =>
    parseFlags rest { opts with functionSections := false }
  | "--quiet" :: rest | "-q" :: rest =>
    parseFlags rest { opts with quiet := true }
  | flag :: _ =>
    if flag.startsWith "--" then .error s!"unknown flag: {flag}"
    else .ok (opts, args)
  | [] => .ok (opts, [])

private def emitCheckedLowMod (opts : CliOpts) (lowMod : LowIR.Module)
    (outObjPath : System.FilePath) : IO UInt32 := do
  let errs := checkModuleWithCallees lowMod (allowedSecretCallsOf opts.wipeHook?)
  if !errs.isEmpty then
    for e in errs do IO.eprintln s!"check error: {e}"
    return 1
  let rc ← emitLowMod opts lowMod.globals lowMod.funcs outObjPath lowMod.name
  if rc == 0 && (opts.secretManifestPath?.isSome || opts.emitSecretManifest) then
    writeSecretManifestIfRequested opts outObjPath (buildSecretManifestForLowMod opts.arch lowMod)
  return rc

unsafe def main (args : List String) : IO UInt32 := do
  let (opts, rest) ← match parseFlags args with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  if opts.march != .lse && opts.arch != .arm64 then
    IO.eprintln "error: --march requires an ARM64 target (--arch arm64 or an aarch64 --target)"
    return 1
  match rest with
  | "compile" :: modStr :: outObj :: decl1 :: more =>
    compileModuleDecls opts modStr outObj (decl1 :: more) false
  | "compile-module" :: modStr :: outObj :: more =>
    compileModuleDecls opts modStr outObj more true
  | "compile-file" :: fileStr :: outObj :: more =>
    compileSourceFile opts fileStr outObj more
  | "compile-mini" :: jsonPath :: outObj :: more =>
    let mut forceSecret := false
    let mut renames : Array (String × String) := #[]
    let rec parseMiniArgs : List String → Except String (Bool × Array (String × String))
      | "--secret" :: r => do let (_, rns) ← parseMiniArgs r; pure (true, rns)
      | "--rename" :: spec :: r => do
        match spec.splitOn "=" with
        | [oldN, newN] =>
          let (fs, rns) ← parseMiniArgs r
          pure (fs, #[(oldN, newN)] ++ rns)
        | _ => .error s!"invalid --rename spec (expected old=new): {spec}"
      | a :: _ => .error s!"unknown compile-mini argument: {a}"
      | [] => .ok (false, #[])
    match parseMiniArgs more with
    | .error e => IO.eprintln e; return 1
    | .ok (fs, rns) =>
      forceSecret := fs; renames := rns
      let text ← IO.FS.readFile jsonPath
      match compileMiniJsonToLowIR text forceSecret renames with
      | .error e => IO.eprintln s!"compile-mini failed for {jsonPath}: {e}"; return 1
      | .ok lowMod => emitCheckedLowMod opts lowMod outObj
  | "emit-mini-rt" :: more =>
    let rec parseRtArgs (smallNat libcAlloc : Bool) (exclude : Array String) (out? : Option String) :
        List String → Except String (Bool × Bool × Array String × Option String)
      | [] => .ok (smallNat, libcAlloc, exclude, out?)
      | "--small-nat" :: r => parseRtArgs true libcAlloc exclude out? r
      | "--allocator" :: "libc" :: r => parseRtArgs smallNat true exclude out? r
      | "--allocator" :: "custom" :: r => parseRtArgs smallNat false exclude out? r
      | "--allocator" :: other :: _ => .error s!"unknown --allocator value (expected libc|custom): {other}"
      | "--exclude" :: csv :: r =>
        let syms := (csv.splitOn ",").filter (!·.isEmpty) |>.toArray
        parseRtArgs smallNat libcAlloc (exclude ++ syms) out? r
      | a :: r =>
        if a.startsWith "-" then .error s!"unknown emit-mini-rt flag: {a}"
        else parseRtArgs smallNat libcAlloc exclude (some a) r
    match parseRtArgs false false #[] none more with
    | .error e => IO.eprintln e; return 1
    | .ok (smallNat, libcAlloc, exclude, some outObj) =>
      emitCheckedLowMod opts (miniRtModule smallNat libcAlloc exclude) outObj
    | .ok (_, _, _, none) =>
      IO.eprintln "usage: lean-silicon [flags] emit-mini-rt [--small-nat] [--allocator libc|custom] [--exclude s1,s2,...] <out.o>"
      return 1
  | "emit-wrap-thunks" :: outObj :: syms =>
    if syms.isEmpty then
      IO.eprintln "usage: lean-silicon [flags] emit-wrap-thunks <out.o> <sym1> [sym2 ...]"; return 1
    emitCheckedLowMod opts (wrapThunksModule syms) outObj
  | "daemon" :: more =>
    LeanSilicon.Daemon.main more
  | _ =>
    IO.println "usage:"
    IO.println "  lean-silicon [flags] compile        <Module>    <out.o> <Decl1> [Decl2 ...]"
    IO.println "  lean-silicon [flags] compile-module <Module>    <out.o> [Decl1 Decl2 ...]"
    IO.println "  lean-silicon [flags] compile-file   <File.lean> <out.o> [Decl1 Decl2 ...]"
    IO.println "  lean-silicon [flags] compile-mini   <mini.json> <out.o> [--secret] [--rename old=new ...]"
    IO.println "  lean-silicon [flags] emit-mini-rt   [--small-nat] [--allocator libc|custom] [--exclude s1,s2,...] <out.o>"
    IO.println "  lean-silicon [flags] emit-wrap-thunks <out.o> <sym1> [sym2 ...]"
    IO.println "  lean-silicon daemon --stdio | --port <port> | --connect <port> ..."
    IO.println "flags: --target <triple>  --arch x86_64|arm64  --format elf64|macho64"
    IO.println "       --march armv8.0-a  (ARM64: no LSE atomics; reject any instruction newer than v8.0)"
    IO.println "       --platform macos|ios|iossim|maccatalyst  --minos <maj.min>"
    IO.println "       --setup <Mod.setup.json>  --mod-name <Mod>  --no-init  --no-main  --no-boxed"
    IO.println "       --wipe-hook <sym>  --secret-manifest <out.secret.json>  --emit-secret-manifest"
    IO.println "       --visibility default|hidden  --[no-]function-sections  --verify-roundtrip  --quiet"
    return 1

end LeanSilicon.Main

unsafe def main (args : List String) : IO UInt32 := LeanSilicon.Main.main args
