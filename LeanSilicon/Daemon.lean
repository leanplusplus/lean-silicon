/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import Std.Async.TCP
import Std.Net.Addr
import LeanSilicon.LowIR.AST
import LeanSilicon.LowIR.Check
import LeanSilicon.Target.Triple
import LeanSilicon.Target.X86.Emit
import LeanSilicon.Target.ARM64.Emit
import LeanSilicon.Object.ELF64
import LeanSilicon.Object.MachO64
import LeanSilicon.Frontend.ImpureBridge
import LeanSilicon.Frontend.SecretManifest

/-!
  `leand`: Warm resident incremental native compiler daemon for `lean-silicon`.

  Eliminates cold process startup and `.olean` import loading by holding warm in-memory
  `Lean.Language.Lean.InitialSnapshot` trees (and imported `Environment`s) across edits.
  When a `.lean` source file is edited, `Language.Lean.process` reuses the imported header
  `Environment` plus every unchanged top-level command snapshot in RAM, re-elaborates only
  the changed declarations, lowers through `ImpureBridge` -> `LowIR.Opt` -> `LinearScan` ->
  `ARM64`/`X86`, and emits a native `.o` (and optionally links a binary) in tens of ms.

  Transports:
    - `leand --stdio`               JSON-lines over stdin/stdout (zero socket overhead)
    - `leand --port <port>`         JSON-lines over loopback TCP `127.0.0.1:<port>`
    - `leand --connect <port> ...`  Lightweight CLI client talking to a running `leand`
-/

namespace LeanSilicon.Daemon

open Lean
open Std.Net
open Std.Async
open LeanSilicon.LowIR
open LeanSilicon.Target
open LeanSilicon.Target.X86_64
open LeanSilicon.Target.ARM64
open LeanSilicon.Object.ELF64
open LeanSilicon.Object.MachO64
open LeanSilicon.Frontend.ImpureBridge
open LeanSilicon.Frontend.SecretManifest

structure CompileRequest where
  cmd : String := "compile-file"
  file : String := ""
  outObj : String := ""
  modName? : Option String := none
  setupPath? : Option String := none
  target? : Option String := none
  march? : Option String := none
  emitInit : Bool := true
  emitMain : Bool := true
  hiddenVisibility : Bool := false
  wipeHook? : Option String := none
  secretManifestPath? : Option String := none
  decls : Array String := #[]
  linkCmd? : Option (Array String) := none
  deriving Repr, Inhabited

structure CompileStats where
  ok : Bool
  error? : Option String := none
  cacheHit : Bool := false
  funcs : Nat := 0
  globals : Nat := 0
  bytes : Nat := 0
  elabMs : Float := 0.0
  irMs : Float := 0.0
  emitMs : Float := 0.0
  linkMs : Float := 0.0
  totalMs : Float := 0.0
  deriving Repr

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr Name.anonymous

private def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<leand>"
    fileMap := FileMap.ofString ""
  }
  let state : Core.State := { env }
  match ← (x.run ctx state).toIO' with
  | .ok (a, _) => return a
  | .error e =>
    let msg ← e.toMessageData.toString
    throw <| IO.userError s!"CoreM error: {msg}"

private def nsToMs (startNs endNs : Nat) : Float :=
  ((endNs - startNs).toFloat) / 1000000.0

private def round1 (f : Float) : Float :=
  Float.round (f * 10.0) / 10.0

def statsToJson (st : CompileStats) : Json :=
  let base : List (String × Json) := [
    ("ok", toJson st.ok),
    ("cacheHit", toJson st.cacheHit),
    ("funcs", toJson st.funcs),
    ("globals", toJson st.globals),
    ("bytes", toJson st.bytes),
    ("elabMs", toJson (round1 st.elabMs)),
    ("irMs", toJson (round1 st.irMs)),
    ("emitMs", toJson (round1 st.emitMs)),
    ("linkMs", toJson (round1 st.linkMs)),
    ("totalMs", toJson (round1 st.totalMs))
  ]
  match st.error? with
  | some err => Json.mkObj (("error", toJson err) :: base)
  | none => Json.mkObj base

private def getOptStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

private def getOptBool (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def getOptStrArr (j : Json) (k : String) : Option (Array String) :=
  match j.getObjVal? k with
  | .ok (.arr xs) =>
    let strs := xs.filterMap fun x => match x with | .str s => some s | _ => none
    some strs
  | _ => none

def parseRequestJson (line : String) : Except String CompileRequest := do
  let j ← Json.parse line
  let cmd := (getOptStr j "cmd").getD "compile-file"
  return {
    cmd
    file := (getOptStr j "file").getD ""
    outObj := (getOptStr j "out").getD ((getOptStr j "outObj").getD "")
    modName? := getOptStr j "modName"
    setupPath? := getOptStr j "setup"
    target? := getOptStr j "target"
    march? := getOptStr j "march"
    emitInit := getOptBool j "emitInit" true
    emitMain := getOptBool j "emitMain" true
    hiddenVisibility := getOptBool j "hidden" false
    wipeHook? := getOptStr j "wipeHook"
    secretManifestPath? := getOptStr j "secretManifest"
    decls := (getOptStrArr j "decls").getD #[]
    linkCmd? := getOptStrArr j "linkCmd"
  }

def requestToJson (req : CompileRequest) : Json := Id.run do
  let mut kvs : List (String × Json) := [
    ("cmd", toJson req.cmd),
    ("file", toJson req.file),
    ("out", toJson req.outObj),
    ("emitInit", toJson req.emitInit),
    ("emitMain", toJson req.emitMain),
    ("hidden", toJson req.hiddenVisibility)
  ]
  if let some m := req.modName? then kvs := ("modName", toJson m) :: kvs
  if let some s := req.setupPath? then kvs := ("setup", toJson s) :: kvs
  if let some t := req.target? then kvs := ("target", toJson t) :: kvs
  if let some m := req.march? then kvs := ("march", toJson m) :: kvs
  if let some w := req.wipeHook? then kvs := ("wipeHook", toJson w) :: kvs
  if let some sm := req.secretManifestPath? then kvs := ("secretManifest", toJson sm) :: kvs
  if !req.decls.isEmpty then kvs := ("decls", toJson req.decls) :: kvs
  if let some lc := req.linkCmd? then kvs := ("linkCmd", toJson lc) :: kvs
  return Json.mkObj kvs

structure DaemonState where
  snapCache : Std.HashMap String Language.Lean.InitialSnapshot := {}
  modEnvCache : Std.HashMap String Environment := {}
  requestsServed : Nat := 0
  cacheHits : Nat := 0

private def emitNativeObject (spec : TargetSpec) (march : ArmArch) (globals : Array GlobalDef) (funcs : Array LowIR.Func)
    (outObjPath : System.FilePath) : IO (Except String Nat) := do
  match spec.arch, spec.format with
  | .x86_64, .elf64 =>
    let mut emitted : Array EmittedFunc := #[]
    for fn in funcs do
      match compileFunc fn with
      | .ok ef => emitted := emitted.push ef
      | .error e => return .error s!"x86-64 emit error in {fn.name}: {e}"
    let obj := emitObject globals emitted spec.hiddenVisibility
    IO.FS.writeBinFile outObjPath obj
    return .ok obj.size
  | .arm64, .macho64 | .arm64, .elf64 =>
    let mut emitted : Array EmittedArmFunc := #[]
    for fn in funcs do
      match compileArmFunc fn march with
      | .ok ef => emitted := emitted.push ef
      | .error e => return .error s!"ARM64 emit error in {fn.name}: {e}"
    let obj :=
      if spec.format == .macho64 then emitArm64MachO globals emitted spec.platform
      else emitArm64Object globals emitted spec.hiddenVisibility
    IO.FS.writeBinFile outObjPath obj
    return .ok obj.size
  | .x86_64, .macho64 =>
    return .error "x86_64 Mach-O is not supported"

/-- Run an incremental elaboration + native object emit on a `.lean` source file using cached
    in-memory `Language.Lean.InitialSnapshot` trees. -/
unsafe def handleCompileFile (stateRef : IO.Ref DaemonState) (req : CompileRequest) : IO CompileStats := do
  let t0 ← IO.monoNanosNow
  if req.file.isEmpty || req.outObj.isEmpty then
    return { ok := false, error? := some "compile-file requires 'file' and 'out'" }
  let spec ← match req.target? with
    | some t =>
      match parseTargetTriple t with
      | .ok sp => pure sp
      | .error e => return { ok := false, error? := some e }
    | none => pure hostDefaultTarget
  let spec := if req.hiddenVisibility then { spec with hiddenVisibility := true } else spec
  let march ← match req.march? with
    | some m =>
      match parseArmArch m with
      | .ok a => pure a
      | .error e => return { ok := false, error? := some e }
    | none => pure .lse
  if march != .lse && spec.arch != .arm64 then
    return { ok := false, error? := some "--march requires an ARM64 target" }

  let filePath : System.FilePath := req.file
  let input ← try IO.FS.readFile filePath catch e =>
    return { ok := false, error? := some s!"failed to read {req.file}: {e}" }
  let setup? ← match req.setupPath? with
    | some sp =>
      try pure (some (← ModuleSetup.load sp))
      catch e => return { ok := false, error? := some s!"failed to load setup {sp}: {e}" }
    | none => pure none
  let modName : Name :=
    match req.modName?, setup? with
    | some m, _ => parseName m
    | none, some s => s.name
    | none, none => Name.mkSimple (filePath.fileStem.getD "Main")

  let cacheKey := req.file ++ "\x00" ++ (req.setupPath?.getD "") ++ "\x00" ++ modName.toString
    ++ "\x00" ++ reprStr march
  let st0 ← stateRef.get
  let old? := st0.snapCache.get? cacheKey
  let cacheHit := old?.isSome

  let inputCtx := Parser.mkInputContext input filePath.toString
  let opts := Elab.async.set {} false
  let setupFn (stx : Elab.HeaderSyntax) :
      Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) := do
    if let some setup := setup? then
      liftM <| setup.dynlibs.forM Lean.loadDynlib
      return .ok {
        trustLevel := 0
        package? := setup.package?
        mainModuleName := setup.name
        isModule := setup.isModule || stx.isModule
        imports := setup.imports?.getD stx.imports
        plugins := setup.plugins
        importArts := setup.importArts
        opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
      }
    else
      return .ok {
        imports := stx.imports
        isModule := stx.isModule
        mainModuleName := modName
        opts
        trustLevel := 0
        plugins := #[]
      }

  -- `withImporting` resets the initializer-execution flag on import; ensure it is set before
  -- every `Language.Lean.process` invocation in a long-lived daemon.
  enableInitializersExecution
  let snap ← Language.Lean.process setupFn old? { inputCtx with }
  let tree := Language.toSnapshotTree snap
  -- Collect any error messages cleanly without polluting JSON stdout
  let mut errMsgs : Array String := #[]
  for s in tree.getAll do
    for msg in s.diagnostics.msgLog.toList do
      if msg.severity == .error then
        errMsgs := errMsgs.push (← msg.toString)
  if !errMsgs.isEmpty then
    let tEnd ← IO.monoNanosNow
    return {
      ok := false
      error? := some (String.intercalate "\n" errMsgs.toList)
      cacheHit
      elabMs := nsToMs t0 tEnd
      totalMs := nsToMs t0 tEnd
    }

  let some cmdState := Language.Lean.waitForFinalCmdState? snap
    | do
      let tEnd ← IO.monoNanosNow
      return {
        ok := false
        error? := some s!"elaboration produced no final command state for {req.file}"
        cacheHit
        elabMs := nsToMs t0 tEnd
        totalMs := nsToMs t0 tEnd
      }
  let env := cmdState.env
  -- Save warm snapshot in RAM for subsequent edits
  stateRef.modify fun st => {
    st with
    snapCache := st.snapCache.insert cacheKey snap
    requestsServed := st.requestsServed + 1
    cacheHits := st.cacheHits + (if cacheHit then 1 else 0)
  }
  let tElab ← IO.monoNanosNow

  let targetDecls := req.decls.map parseName
  let (lowMod, manifest?) ← try
    runCore env do
      match ← compileCurrentModuleToLowIRWithDecls modName targetDecls req.emitInit req.wipeHook? req.emitMain with
      | .ok (m, localDecls) =>
        let man? ← match req.secretManifestPath? with
          | some _ => some <$> buildSecretManifestForDecls spec.arch localDecls
          | none => pure none
        return (m, man?)
      | .error e => throwError "compileCurrentModuleToLowIR failed: {e}"
  catch e =>
    let tEnd ← IO.monoNanosNow
    return {
      ok := false, error? := some e.toString, cacheHit
      elabMs := nsToMs t0 tElab, irMs := nsToMs tElab tEnd, totalMs := nsToMs t0 tEnd
    }

  let allowedSecretCalls := #[
    "lean_wipe_free_ctor", "lean_wipe_bytes",
    "lean_free_object", "lean_free_small_object", "lean_alloc_object",
    "lean_scrub_stack",
    "lean_secret_buf_alloc", "lean_secret_buf_size", "lean_secret_buf_uget",
    "lean_secret_buf_uset", "lean_secret_buf_ct_eq", "lean_secret_buf_wipe"
  ] ++ (req.wipeHook?.toList.toArray)
  let errs := checkModuleWithCallees lowMod allowedSecretCalls
  if !errs.isEmpty then
    let tEnd ← IO.monoNanosNow
    return {
      ok := false
      error? := some s!"LowIR.Check errors: {errs.map toString}"
      cacheHit
      elabMs := nsToMs t0 tElab, irMs := nsToMs tElab tEnd, totalMs := nsToMs t0 tEnd
    }
  let tIr ← IO.monoNanosNow

  let objBytes ← match ← emitNativeObject spec march lowMod.globals lowMod.funcs req.outObj with
    | .ok sz => pure sz
    | .error e =>
      let tEnd ← IO.monoNanosNow
      return {
        ok := false, error? := some e, cacheHit
        elabMs := nsToMs t0 tElab, irMs := nsToMs tElab tIr,
        emitMs := nsToMs tIr tEnd, totalMs := nsToMs t0 tEnd
      }
  if let (some smPath, some man) := (req.secretManifestPath?, manifest?) then
    IO.FS.writeFile smPath (man.renderJson ++ "\n")
  let tEmit ← IO.monoNanosNow

  let mut tLink := tEmit
  if let some linkCmd := req.linkCmd? then
    if linkCmd.size > 0 then
      let out ← IO.Process.output {
        cmd := linkCmd[0]!
        args := linkCmd.extract 1 linkCmd.size
      }
      tLink ← IO.monoNanosNow
      if out.exitCode != 0 then
        return {
          ok := false
          error? := some s!"link command failed ({out.exitCode}): {out.stderr}"
          cacheHit
          funcs := lowMod.funcs.size
          globals := lowMod.globals.size
          bytes := objBytes
          elabMs := nsToMs t0 tElab
          irMs := nsToMs tElab tIr
          emitMs := nsToMs tIr tEmit
          linkMs := nsToMs tEmit tLink
          totalMs := nsToMs t0 tLink
        }

  return {
    ok := true
    cacheHit
    funcs := lowMod.funcs.size
    globals := lowMod.globals.size
    bytes := objBytes
    elabMs := nsToMs t0 tElab
    irMs := nsToMs tElab tIr
    emitMs := nsToMs tIr tEmit
    linkMs := nsToMs tEmit tLink
    totalMs := nsToMs t0 tLink
  }

/-- Handle a single JSON request line and return `(responseJsonLine, shouldQuit)`. -/
unsafe def handleRequestLine (stateRef : IO.Ref DaemonState) (line : String) : IO (String × Bool) := do
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    return ("", false)
  match parseRequestJson trimmed with
  | .error e =>
    return ((statsToJson { ok := false, error? := some s!"invalid JSON request: {e}" }).compress, false)
  | .ok req =>
    match req.cmd with
    | "ping" =>
      let st ← stateRef.get
      let j := Json.mkObj [
        ("ok", toJson true),
        ("pong", toJson true),
        ("cachedFiles", toJson st.snapCache.size),
        ("requestsServed", toJson st.requestsServed),
        ("cacheHits", toJson st.cacheHits)
      ]
      return (j.compress, false)
    | "clear" =>
      stateRef.set {}
      return ((Json.mkObj [("ok", toJson true), ("cleared", toJson true)]).compress, false)
    | "quit" | "shutdown" =>
      return ((Json.mkObj [("ok", toJson true), ("bye", toJson true)]).compress, true)
    | "compile-file" =>
      let st ← handleCompileFile stateRef req
      return ((statsToJson st).compress, false)
    | other =>
      return ((statsToJson { ok := false, error? := some s!"unknown daemon cmd: {other}" }).compress, false)

/-- Persistent JSON-lines daemon over stdin/stdout. -/
unsafe def runStdioDaemon : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let stateRef ← IO.mkRef ({} : DaemonState)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut running := true
  while running do
    let line ← stdin.getLine
    if line.isEmpty then
      running := false
    else
      let (resp, quit) ← handleRequestLine stateRef line
      if !resp.isEmpty then
        stdout.putStrLn resp
        stdout.flush
      if quit then
        running := false
  return 0

private partial def recvAllLine (client : TCP.Socket.Client) (acc : ByteArray := .empty) : IO String := do
  match ← Async.block (client.recv? 65536) with
  | none => return String.fromUTF8! acc
  | some chunk =>
    let next := acc ++ chunk
    if chunk.data.any (· == 10) then
      return String.fromUTF8! next
    else
      recvAllLine client next

/-- Persistent JSON-lines daemon over loopback TCP `127.0.0.1:<port>`. -/
unsafe def runTcpDaemon (port : UInt16) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let stateRef ← IO.mkRef ({} : DaemonState)
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := .ofParts 127 0 0 1, port })
  server.listen 64
  let boundAddr ← server.getSockName
  IO.println s!"leand listening on {boundAddr}"
  (← IO.getStdout).flush
  let mut running := true
  while running do
    let client ← Async.block server.accept
    let reqLine ← recvAllLine client
    let (resp, quit) ← handleRequestLine stateRef reqLine
    if !resp.isEmpty then
      Async.block (client.send (resp ++ "\n").toUTF8)
    try Async.block client.shutdown catch _ => pure ()
    if quit then
      running := false
  return 0

/-- Send a single JSON request line to a running TCP `leand` on `127.0.0.1:<port>`. -/
def sendTcpRequest (port : UInt16) (jsonLine : String) : IO UInt32 := do
  let client ← TCP.Socket.Client.mk
  Async.block (client.connect (.v4 { addr := .ofParts 127 0 0 1, port }))
  Async.block (client.send (jsonLine ++ "\n").toUTF8)
  let resp ← recvAllLine client
  let trimmed := resp.trimAscii.toString
  IO.println trimmed
  match Json.parse trimmed with
  | .ok j =>
    match j.getObjVal? "ok" with
    | .ok (.bool true) => return 0
    | _ => return 1
  | .error _ => return 1

private def parseClientArgs (args : List String) (req : CompileRequest := {}) :
    Except String CompileRequest :=
  match args with
  | [] => .ok req
  | "--target" :: t :: rest => parseClientArgs rest { req with target? := some t }
  | "--march" :: m :: rest => parseClientArgs rest { req with march? := some m }
  | "--setup" :: s :: rest => parseClientArgs rest { req with setupPath? := some s }
  | "--mod-name" :: m :: rest => parseClientArgs rest { req with modName? := some m }
  | "--no-init" :: rest => parseClientArgs rest { req with emitInit := false }
  | "--no-main" :: rest => parseClientArgs rest { req with emitMain := false }
  | "--visibility" :: "hidden" :: rest => parseClientArgs rest { req with hiddenVisibility := true }
  | "--wipe-hook" :: w :: rest => parseClientArgs rest { req with wipeHook? := some w }
  | "--secret-manifest" :: p :: rest => parseClientArgs rest { req with secretManifestPath? := some p }
  | "ping" :: [] => .ok { req with cmd := "ping" }
  | "clear" :: [] => .ok { req with cmd := "clear" }
  | "quit" :: [] | "shutdown" :: [] => .ok { req with cmd := "quit" }
  | "compile-file" :: file :: outObj :: more =>
    .ok { req with cmd := "compile-file", file, outObj, decls := more.toArray }
  | file :: outObj :: [] =>
    if !file.startsWith "--" then .ok { req with cmd := "compile-file", file, outObj }
    else .error s!"unknown client flag: {file}"
  | bad :: _ => .error s!"unexpected client argument: {bad}"

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--stdio"] => runStdioDaemon
  | ["--port", portStr] =>
    match portStr.toNat? with
    | some p =>
      if p < 65536 then runTcpDaemon (UInt16.ofNat p)
      else IO.eprintln s!"invalid port: {portStr}"; return 1
    | none => IO.eprintln s!"invalid port: {portStr}"; return 1
  | "--connect" :: portStr :: rest =>
    match portStr.toNat? with
    | some p =>
      if p > 0 && p < 65536 then
        match parseClientArgs rest with
        | .ok req => sendTcpRequest (UInt16.ofNat p) (requestToJson req).compress
        | .error e => IO.eprintln e; return 1
      else IO.eprintln s!"invalid port: {portStr}"; return 1
    | none => IO.eprintln s!"invalid port: {portStr}"; return 1
  | _ =>
    IO.println "usage:"
    IO.println "  leand --stdio                                           (JSON-lines daemon on stdio)"
    IO.println "  leand --port <port>                                     (JSON-lines TCP daemon on 127.0.0.1:<port>)"
    IO.println "  leand --connect <port> [flags] compile-file <f.lean> <o> (client request to warm daemon)"
    IO.println "  leand --connect <port> ping | clear | quit"
    return 1

end LeanSilicon.Daemon
