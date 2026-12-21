/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanSilicon.Object.MachO64

/-!
  Standard LLVM-style target triple parsing (`--target <triple>`) shared across
  `lean-silicon`, `leand`, and `LeanSilicon.Lake`.
-/

namespace LeanSilicon.Target

open LeanSilicon.Object.MachO64

inductive TargetArch where
  | x86_64
  | arm64
  deriving DecidableEq, Repr, Inhabited

inductive ObjFormat where
  | elf64
  | macho64
  deriving DecidableEq, Repr, Inhabited

structure TargetSpec where
  arch : TargetArch := .x86_64
  format : ObjFormat := .elf64
  platform : ApplePlatform := .macos 14 0
  hiddenVisibility : Bool := false
  triple : String := "x86_64-unknown-linux-gnu"
  deriving DecidableEq, Repr, Inhabited

private def parseVersionSuffix (s : String) (defMaj defMin : Nat) : Nat × Nat :=
  if s.isEmpty then (defMaj, defMin)
  else
    match s.splitOn "." with
    | [majS] => (majS.toNat?.getD defMaj, 0)
    | majS :: minS :: _ => (majS.toNat?.getD defMaj, minS.toNat?.getD defMin)
    | _ => (defMaj, defMin)

private def stripPrefix? (s pfx : String) : Option String :=
  if s.startsWith pfx then some (s.drop pfx.length).toString else none

/-- Parse standard target triples into `TargetSpec`:
    - `x86_64-unknown-linux-gnu`, `x86_64-linux-gnu`, `x86_64-unknown-none-elf`, `x86_64-none-elf`
    - `aarch64-unknown-none-elf`, `aarch64-none-elf`, `aarch64-unknown-linux-gnu`, `aarch64-linux-gnu`
    - `aarch64-apple-darwin`, `arm64-apple-darwin`, `arm64-apple-macos[X.Y]`
    - `aarch64-apple-ios[X.Y]`, `arm64-apple-ios[X.Y]`
    - `aarch64-apple-ios[X.Y]-simulator`, `arm64-apple-ios[X.Y]-simulator`
    - `aarch64-apple-ios[X.Y]-macabi`, `arm64-apple-ios[X.Y]-macabi`, `arm64-apple-maccatalyst` -/
def parseTargetTriple (raw : String) : Except String TargetSpec := do
  let s := raw.trimAscii.toString.toLower
  match s with
  | "x86_64-unknown-linux-gnu" | "x86_64-linux-gnu" | "x86_64-elf" =>
    return { arch := .x86_64, format := .elf64, triple := s }
  | "x86_64-unknown-none-elf" | "x86_64-none-elf" | "x86_64-unknown-uefi" =>
    return { arch := .x86_64, format := .elf64, triple := s }
  | "aarch64-unknown-none-elf" | "aarch64-none-elf" | "arm64-none-elf" | "arm64-elf" =>
    return { arch := .arm64, format := .elf64, triple := s }
  | "aarch64-unknown-linux-gnu" | "aarch64-linux-gnu" | "arm64-linux-gnu" =>
    return { arch := .arm64, format := .elf64, triple := s }
  | "aarch64-apple-darwin" | "arm64-apple-darwin" =>
    return { arch := .arm64, format := .macho64, platform := .macos 14 0, triple := s }
  | "aarch64-apple-maccatalyst" | "arm64-apple-maccatalyst" =>
    return { arch := .arm64, format := .macho64, platform := .macCatalyst 17 0, triple := s }
  | _ =>
    -- Prefix-based Apple triples with optional OS version numbers
    let appleRest? :=
      stripPrefix? s "arm64-apple-" <|> stripPrefix? s "aarch64-apple-"
    if let some rest := appleRest? then
      if let some ver := stripPrefix? rest "macos" then
        let (maj, min) := parseVersionSuffix ver 14 0
        return { arch := .arm64, format := .macho64, platform := .macos maj min, triple := s }
      if let some ver := stripPrefix? rest "darwin" then
        let (maj, min) := parseVersionSuffix ver 14 0
        return { arch := .arm64, format := .macho64, platform := .macos maj min, triple := s }
      if rest.endsWith "-simulator" then
        let base := (rest.dropEnd "-simulator".length).toString
        if let some ver := stripPrefix? base "ios" then
          let (maj, min) := parseVersionSuffix ver 17 0
          return { arch := .arm64, format := .macho64, platform := .iosSimulator maj min, triple := s }
      if rest.endsWith "-macabi" then
        let base := (rest.dropEnd "-macabi".length).toString
        if let some ver := stripPrefix? base "ios" then
          let (maj, min) := parseVersionSuffix ver 17 0
          return { arch := .arm64, format := .macho64, platform := .macCatalyst maj min, triple := s }
      if let some ver := stripPrefix? rest "ios" then
        let (maj, min) := parseVersionSuffix ver 16 0
        return { arch := .arm64, format := .macho64, platform := .ios maj min, triple := s }
    throw s!"unsupported --target triple '{raw}' (supported: x86_64-unknown-linux-gnu, x86_64-unknown-none-elf, aarch64-unknown-none-elf, aarch64-unknown-linux-gnu, arm64-apple-darwin, arm64-apple-macos, arm64-apple-ios, arm64-apple-ios-simulator, arm64-apple-ios-macabi)"

/-- Default host target triple derived from the running Lean platform. -/
def hostDefaultTarget : TargetSpec :=
  if System.Platform.isOSX then
    { arch := .arm64, format := .macho64, platform := .macos 14 0, triple := "arm64-apple-darwin" }
  else if System.Platform.target.startsWith "aarch64" then
    { arch := .arm64, format := .elf64, triple := "aarch64-unknown-linux-gnu" }
  else
    { arch := .x86_64, format := .elf64, triple := "x86_64-unknown-linux-gnu" }

end LeanSilicon.Target
