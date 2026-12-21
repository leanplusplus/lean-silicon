/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lake
import LeanSilicon.Target.Triple

/-!
  Native `Lake` build integration for `lean-silicon`.

  Provides reusable Lake builders and a `siliconO` `ModuleFacet` so downstream `lakefile.lean`
  packages can compile Lean modules directly to native ELF64/Mach-O `.o` object files (zero
  generated `.c`, zero Clang), with automatic opt-in routing to a warm `leand` daemon when
  `LEAN_SILICON_DAEMON_PORT` is set.
-/

open _root_.Lake
open System (FilePath)
open LeanSilicon.Target

namespace LeanSilicon.Lake

/-- Output path for a module's `lean-silicon` native object file (`.silicon.o`). -/
def siliconOFile (mod : Module) : FilePath :=
  mod.irPath "silicon.o"

/-- Construct the CLI argument vector for `lean-silicon compile-file` on a Lake `Module`. -/
def siliconCompileFileArgs (mod : Module) (spec : TargetSpec)
    (outObj : FilePath) (extraFlags : Array String := #[]) : Array String :=
  let base : Array String := #[
    "--target", spec.triple,
    "--setup", mod.setupFile.toString,
    "--mod-name", mod.name.toString,
    "--quiet"
  ]
  let vis : Array String :=
    if spec.hiddenVisibility then #["--visibility", "hidden"] else #[]
  base ++ vis ++ extraFlags ++ #["compile-file", mod.leanFile.toString, outObj.toString]

/-- Construct the CLI argument vector for `leand --connect <port>` on a Lake `Module`. -/
def leandClientArgs (port : String) (mod : Module) (spec : TargetSpec)
    (outObj : FilePath) (extraFlags : Array String := #[]) : Array String :=
  let base : Array String := #[
    "--connect", port,
    "--target", spec.triple,
    "--setup", mod.setupFile.toString,
    "--mod-name", mod.name.toString
  ]
  let vis : Array String :=
    if spec.hiddenVisibility then #["--visibility", "hidden"] else #[]
  base ++ vis ++ extraFlags ++ #["compile-file", mod.leanFile.toString, outObj.toString]

/-- Resolve the active target triple from `LEAN_SILICON_TARGET` or default to the host platform. -/
def resolveSiliconTarget (override? : Option String := none) : IO TargetSpec := do
  let raw? := override? <|> (← IO.getEnv "LEAN_SILICON_TARGET")
  match raw? with
  | some raw =>
    match parseTargetTriple raw with
    | .ok spec => return spec
    | .error e => throw <| IO.userError e
  | none => return hostDefaultTarget

/-- Build a Lake `Module`'s native `.o` object file directly via `lean-silicon` (or warm `leand`
    when `LEAN_SILICON_DAEMON_PORT` is set), bypassing Lean's C emitter and Clang completely. -/
def buildSiliconO (mod : Module) (targetOverride? : Option String := none)
    (extraFlags : Array String := #[]) : FetchM (Job FilePath) := do
  withRegisterJob s!"{mod.name}:silicon.o" <| withCurrPackage mod.pkg do
    let setupJob ← mod.setup.fetch
    let oleanJob ← mod.olean.fetch
    let outObj := siliconOFile mod
    setupJob.bindM (sync := true) fun _ =>
      oleanJob.mapM (sync := true) fun _ => do
        let spec ← resolveSiliconTarget targetOverride?
        addLeanTrace
        addPureTrace spec.triple "target"
        addPureTrace extraFlags "siliconFlags"
        buildFileUnlessUpToDate' outObj do
          let daemonPort? ← IO.getEnv "LEAN_SILICON_DAEMON_PORT"
          match daemonPort? with
          | some port =>
            let leandBin := (← IO.getEnv "LEAND_BIN").getD "leand"
            proc {
              cmd := leandBin
              args := leandClientArgs port mod spec outObj extraFlags
            }
          | none =>
            let siliconBin := (← IO.getEnv "LEAN_SILICON_BIN").getD "lean-silicon"
            proc {
              cmd := siliconBin
              args := siliconCompileFileArgs mod spec outObj extraFlags
            }
        return outObj

/-- Register the `siliconO` module facet output type (`FilePath`) with Lake's `FacetOut` family. -/
module_data siliconO : FilePath

/-- Module facet name (`siliconO`) for native `lean-silicon` object compilation. -/
abbrev siliconOFacetName : Lean.Name :=
  Module.facetKind ++ `siliconO

/-- Reusable `ModuleFacetConfig` for `siliconOFacetName` that downstream `lakefile.lean` packages
    can register directly. -/
def siliconOFacetConfig : ModuleFacetConfig siliconOFacetName :=
  mkFacetJobConfig fun mod => buildSiliconO mod

end LeanSilicon.Lake
