/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Arm64.Trusted.ISA.Syntax
import Arm64.Testing.Harness.Encode
import LeanSilicon.LowIR.AST
import LeanSilicon.Target.ARM64.Emit

/-!
  Self-contained Mach-O 64-bit relocatable object file (`MH_OBJECT`, `CPU_TYPE_ARM64`) writer
  for Apple Silicon macOS, iOS, and iOS Simulator (`LC_BUILD_VERSION` selectable).
  Zero Clang/LLVM required; produces `.o` files directly linkable by Apple `ld` / `lld`
  against `libleanshared.dylib`, `libInit.a`, or Xcode / LeanNative static libraries.
-/

namespace LeanSilicon.Object.MachO64

open LeanSilicon.LowIR
open LeanSilicon.Target.ARM64

/-- Target Apple platform encoded in `LC_BUILD_VERSION`. -/
inductive ApplePlatform where
  /-- macOS ARM64 (`PLATFORM_MACOS = 1`, minOS 14.0). -/
  | macos (minMajor : Nat := 14) (minMinor : Nat := 0)
  /-- iOS ARM64 (`PLATFORM_IOS = 2`, minOS 16.0). -/
  | ios (minMajor : Nat := 16) (minMinor : Nat := 0)
  /-- Mac Catalyst ARM64 (`PLATFORM_MACCATALYST = 6`, minOS 17.0). -/
  | macCatalyst (minMajor : Nat := 17) (minMinor : Nat := 0)
  /-- iOS Simulator ARM64 (`PLATFORM_IOSSIMULATOR = 7`, minOS 16.0). -/
  | iosSimulator (minMajor : Nat := 16) (minMinor : Nat := 0)
  deriving DecidableEq, Repr, Inhabited

private def ApplePlatform.platformId : ApplePlatform → Nat
  | .macos ..        => 1
  | .ios ..          => 2
  | .macCatalyst ..  => 6
  | .iosSimulator .. => 7

private def ApplePlatform.versionWord : ApplePlatform → Nat
  | .macos maj min        => (maj <<< 16) ||| (min <<< 8)
  | .ios maj min          => (maj <<< 16) ||| (min <<< 8)
  | .macCatalyst maj min  => (maj <<< 16) ||| (min <<< 8)
  | .iosSimulator maj min => (maj <<< 16) ||| (min <<< 8)

def ApplePlatform.withMinOS (p : ApplePlatform) (maj min : Nat) : ApplePlatform :=
  match p with
  | .macos ..        => .macos maj min
  | .ios ..          => .ios maj min
  | .macCatalyst ..  => .macCatalyst maj min
  | .iosSimulator .. => .iosSimulator maj min

private def pushU8 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  a.push (UInt8.ofNat (v &&& 0xFF))

private def pushU16 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  pushU8 (pushU8 a v) (v >>> 8)

private def pushU32 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  pushU16 (pushU16 a v) (v >>> 16)

private def pushU64 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  pushU32 (pushU32 a v) (v >>> 32)

private def pushFixedStr16 (a : Array UInt8) (s : String) : Array UInt8 := Id.run do
  let bs := s.toUTF8.data
  let mut out := a
  for i in [0 : 16] do
    out := out.push (bs.getD i 0)
  return out

private def alignBuf (a : Array UInt8) (align : Nat) : Array UInt8 := Id.run do
  if align <= 1 then return a
  let rem := a.size % align
  if rem == 0 then return a
  let mut out := a
  for _ in [0 : align - rem] do out := out.push 0
  return out

private def alignNat (n align : Nat) : Nat :=
  if align <= 1 then n else ((n + align - 1) / align) * align

private def writeU32At (a : Array UInt8) (off v : Nat) : Array UInt8 :=
  a
    |>.set! off       (UInt8.ofNat (v &&& 0xFF))
    |>.set! (off + 1) (UInt8.ofNat ((v >>> 8) &&& 0xFF))
    |>.set! (off + 2) (UInt8.ofNat ((v >>> 16) &&& 0xFF))
    |>.set! (off + 3) (UInt8.ofNat ((v >>> 24) &&& 0xFF))

private def writeU64At (a : Array UInt8) (off v : Nat) : Array UInt8 :=
  writeU32At (writeU32At a off (v &&& 0xFFFFFFFF)) (off + 4) (v >>> 32)

private def readU32At (a : Array UInt8) (off : Nat) : Nat :=
  (a.getD off 0).toNat |||
  ((a.getD (off + 1) 0).toNat <<< 8) |||
  ((a.getD (off + 2) 0).toNat <<< 16) |||
  ((a.getD (off + 3) 0).toNat <<< 24)

/-- Map ELF/C symbol name to Darwin Mach-O symbol name (leading `_`; `.Lstr_*` → `_l_str_*`). -/
private def darwinSymName (s : String) : String :=
  if s.startsWith ".L" then "_l_" ++ (s.drop 2).toString
  else "_" ++ s

private structure StrTab where
  bytes : Array UInt8 := #[0]
  entries : Std.HashMap String Nat := {}

private def StrTab.add (st : StrTab) (s : String) : StrTab × Nat :=
  if s.isEmpty then (st, 0)
  else
    match st.entries[s]? with
    | some off => (st, off)
    | none =>
      let off := st.bytes.size
      let bytes := (st.bytes ++ s.toUTF8.data).push 0
      ({ bytes, entries := st.entries.insert s off }, off)

private structure MachSym where
  origName : String
  machName : String
  nType : Nat   -- 0x0e = N_SECT, 0x0f = N_SECT|N_EXT, 0x01 = N_UNDF|N_EXT
  nSect : Nat   -- 1..4, or 0 for NO_SECT
  nValue : Nat  -- VM address relative to segment vmaddr (0)
  deriving Repr

private def encodeNlist64 (strx : Nat) (s : MachSym) : Array UInt8 :=
  let a := pushU32 #[] strx
  let a := pushU8 a s.nType
  let a := pushU8 a s.nSect
  let a := pushU16 a 0 -- n_desc
  pushU64 a s.nValue

private def encodeRelocInfo (rAddr symNum : Nat) (pcrel : Bool) (rLen : Nat)
    (isExtern : Bool) (rType : Nat) : Array UInt8 :=
  let word1 : Nat :=
    (symNum &&& 0xFFFFFF) |||
    ((if pcrel then 1 else 0) <<< 24) |||
    ((rLen &&& 0x3) <<< 25) |||
    ((if isExtern then 1 else 0) <<< 27) |||
    ((rType &&& 0xF) <<< 28)
  pushU32 (pushU32 #[] rAddr) word1

private structure Section64 where
  sectName : String
  segName : String
  addr : Nat
  size : Nat
  offset : Nat
  alignLog2 : Nat
  reloff : Nat
  nreloc : Nat
  flags : Nat

private def encodeSection64 (s : Section64) : Array UInt8 :=
  let a := pushFixedStr16 #[] s.sectName
  let a := pushFixedStr16 a s.segName
  let a := pushU64 a s.addr
  let a := pushU64 a s.size
  let a := pushU32 a s.offset
  let a := pushU32 a s.alignLog2
  let a := pushU32 a s.reloff
  let a := pushU32 a s.nreloc
  let a := pushU32 a s.flags
  let a := pushU32 a 0 -- reserved1
  let a := pushU32 a 0 -- reserved2
  pushU32 a 0          -- reserved3

private structure ExtraSectState where
  segName : String
  sectName : String
  flags : Nat
  alignLog2 : Nat := 2
  buf : Array UInt8 := #[]
  relocs : Array DataReloc := #[]
  deriving Inhabited

/-- Emit a Mach-O 64-bit ARM64 relocatable object file (`MH_OBJECT`) for macOS / iOS / iOS Simulator. -/
def emitArm64MachO (globals : Array GlobalDef) (funcs : Array EmittedArmFunc)
    (platform : ApplePlatform := .macos 14 0) : ByteArray := Id.run do
  -- Core sections (1-based indices in Mach-O n_sect):
  -- 1: __TEXT,__text   (code, 4B/16B aligned)
  -- 2: __TEXT,__const  (read-only data & string literals, 8B aligned)
  -- 3: __DATA,__data   (writable/relocated globals, 8B aligned)
  -- 4..4+K-1: optional explicit Mach-O sections (`__DATA,__mod_init_func`, `__DATA,__objc_*`, etc.)
  -- 4+K: __DATA,__bss  (S_ZEROFILL zero-initialized globals, 8B aligned, 0 file bytes; always last)
  let secText  := 1
  let secConst := 2
  let secData  := 3

  let mut textBuf  : Array UInt8 := #[]
  let mut constBuf : Array UInt8 := #[]
  let mut dataBuf  : Array UInt8 := #[]
  let mut extraSects : Array ExtraSectState := #[]
  let mut bssSize  : Nat := 0

  -- Track symbols with section-relative offsets first; convert to VM addresses once section sizes are known
  -- Use `nSect = 0` temporarily as sentinel for `__DATA,__bss` until `secBss = 4 + extraSects.size` is known.
  let mut localRawSyms : Array (String × Nat × Nat × Bool) := #[] -- (origName, nSect, secOff, exported)
  let mut definedNames : Std.HashSet String := {}

  -- 1. Lay out functions into __TEXT,__text (16-byte aligned with ARM64 NOPs `0xD503201F`)
  let nopWord : Nat := 0xD503201F
  let mut textRelocs : Array ArmReloc := #[]
  for f in funcs do
    while textBuf.size % 16 != 0 do
      textBuf := pushU32 textBuf nopWord
    let fnOff := textBuf.size
    textBuf := textBuf ++ f.code.data
    definedNames := definedNames.insert f.symbol
    localRawSyms := localRawSyms.push (f.symbol, secText, fnOff, f.exported)
    for r in f.relocs do
      textRelocs := textRelocs.push { r with offset := fnOff + r.offset }

  -- 2. Lay out interned string literals into __TEXT,__const
  let mut seenRoStrs : Std.HashSet String := {}
  for f in funcs do
    for (sym, text) in f.roStrings do
      if !seenRoStrs.contains sym then
        seenRoStrs := seenRoStrs.insert sym
        definedNames := definedNames.insert sym
        let off := constBuf.size
        constBuf := (constBuf ++ text.toUTF8.data).push 0
        localRawSyms := localRawSyms.push (sym, secConst, off, false)

  -- 3. Lay out globals into explicit Mach-O sections, __TEXT,__const, __DATA,__data, or __DATA,__bss
  let mut dataRelocs : Array DataReloc := #[]
  for g in globals do
    definedNames := definedNames.insert g.name
    let a := max g.align 1
    match g.section? with
    | some (segName, sectName, flags) =>
      let idx ← match extraSects.findIdx? (fun s => s.segName == segName && s.sectName == sectName && s.flags == flags) with
        | some i => pure i
        | none =>
          let i := extraSects.size
          extraSects := extraSects.push { segName, sectName, flags }
          pure i
      let mut es := extraSects[idx]!
      let aLog := if a >= 8 then 3 else if a >= 4 then 2 else 0
      es := { es with alignLog2 := max es.alignLog2 aLog, buf := alignBuf es.buf a }
      let off := es.buf.size
      let payload := if g.init.isEmpty then Array.replicate (max g.sizeBytes 1) 0 else g.init.data
      let mut buf := es.buf ++ payload
      let mut rels := es.relocs
      for dr in g.relocs do
        let relOff := off + dr.offset
        if dr.addend != 0 then
          let addU64 := (BitVec.ofInt 64 dr.addend).toNat
          buf := writeU64At buf relOff addU64
        rels := rels.push { dr with offset := relOff }
      extraSects := extraSects.set! idx { es with buf, relocs := rels }
      localRawSyms := localRawSyms.push (g.name, 4 + idx, off, g.exported)
    | none =>
      if g.init.isEmpty then
        let off := alignNat bssSize a
        let sz := max g.sizeBytes 1
        bssSize := off + sz
        localRawSyms := localRawSyms.push (g.name, 0, off, g.exported)
      else if g.readOnly && g.relocs.isEmpty then
        constBuf := alignBuf constBuf a
        let off := constBuf.size
        constBuf := constBuf ++ g.init.data
        localRawSyms := localRawSyms.push (g.name, secConst, off, g.exported)
      else
        dataBuf := alignBuf dataBuf a
        let off := dataBuf.size
        dataBuf := dataBuf ++ g.init.data
        localRawSyms := localRawSyms.push (g.name, secData, off, g.exported)
        for dr in g.relocs do
          let relOff := off + dr.offset
          -- In Mach-O ARM64_RELOC_UNSIGNED, the 64-bit addend is stored in-place in the data bytes
          if dr.addend != 0 then
            let addU64 := (BitVec.ofInt 64 dr.addend).toNat
            dataBuf := writeU64At dataBuf relOff addU64
          dataRelocs := dataRelocs.push { dr with offset := relOff }

  let secBss := 4 + extraSects.size

  -- Ensure non-empty alignment for VM layout:
  -- textAddr = 0, constAddr = align8(textEnd), dataAddr = align8(constEnd), extraAddrs..., bssAddr = align8(lastFileBackedEnd)
  let textAddr  := 0
  let constAddr := alignNat (textAddr + textBuf.size) 8
  let dataAddr  := alignNat (constAddr + constBuf.size) 8
  let mut extraAddrs : Array Nat := Array.mkEmpty extraSects.size
  let mut curVm := alignNat (dataAddr + dataBuf.size) 8
  for es in extraSects do
    extraAddrs := extraAddrs.push curVm
    curVm := alignNat (curVm + es.buf.size) 8
  let bssAddr := curVm
  let totalVmSize := bssAddr + bssSize

  let secBaseAddr (nSect : Nat) : Nat :=
    if nSect == secText then textAddr
    else if nSect == secConst then constAddr
    else if nSect == secData then dataAddr
    else if nSect == secBss then bssAddr
    else extraAddrs.getD (nSect - 4) bssAddr

  -- 4. Build symbol table ordered as: local defined, external defined, external undefined
  let mut locSyms : Array MachSym := #[]
  let mut extDefSyms : Array MachSym := #[]
  for (origName, rawSect, secOff, exported) in localRawSyms do
    let nSect := if rawSect == 0 then secBss else rawSect
    let ms : MachSym := {
      origName
      machName := darwinSymName origName
      nType := if exported then 0x0F else 0x0E
      nSect
      nValue := secBaseAddr nSect + secOff
    }
    if exported then extDefSyms := extDefSyms.push ms
    else locSyms := locSyms.push ms

  let mut undefNames : Std.HashSet String := {}
  let mut extUndefSyms : Array MachSym := #[]
  let addUndef (uNames : Std.HashSet String) (uSyms : Array MachSym) (orig : String) :
      Std.HashSet String × Array MachSym :=
    if !definedNames.contains orig && !uNames.contains orig then
      (uNames.insert orig, uSyms.push {
        origName := orig
        machName := darwinSymName orig
        nType := 0x01 -- N_UNDF | N_EXT
        nSect := 0
        nValue := 0
      })
    else (uNames, uSyms)

  for r in textRelocs do
    let (u', s') := addUndef undefNames extUndefSyms r.symbol
    undefNames := u'; extUndefSyms := s'
  for dr in dataRelocs do
    let (u', s') := addUndef undefNames extUndefSyms dr.symbol
    undefNames := u'; extUndefSyms := s'
  for es in extraSects do
    for dr in es.relocs do
      let (u', s') := addUndef undefNames extUndefSyms dr.symbol
      undefNames := u'; extUndefSyms := s'

  let allSyms := locSyms ++ extDefSyms ++ extUndefSyms
  let mut symMap : Std.HashMap String Nat := {}
  for h : i in 0...allSyms.size do
    symMap := symMap.insert allSyms[i].origName i
  let symIdxOf (orig : String) : Nat := symMap[orig]?.getD 0

  -- 5. Encode __text relocations (auto-upgrading external PAGE21/PAGEOFF12 to GOT_LOAD_PAGE21/PAGEOFF12!)
  let mut textRelocBuf : Array UInt8 := #[]
  for r in textRelocs do
    let sIdx := symIdxOf r.symbol
    let isExternalUndef := !definedNames.contains r.symbol
    match r.kind with
    | .branch26 =>
      textRelocBuf := textRelocBuf ++ encodeRelocInfo r.offset sIdx true 2 true 2 -- ARM64_RELOC_BRANCH26
    | .page21 =>
      if isExternalUndef then
        textRelocBuf := textRelocBuf ++ encodeRelocInfo r.offset sIdx true 2 true 5 -- GOT_LOAD_PAGE21
      else
        textRelocBuf := textRelocBuf ++ encodeRelocInfo r.offset sIdx true 2 true 3 -- PAGE21
    | .pageoff12 =>
      if isExternalUndef then
        -- Rewrite `ADD Xd, Xd, #0` into `LDR Xd, [Xd, #0]` via DeepMind `Arm64.encode`
        let curWord := readU32At textBuf r.offset
        let rdBits := BitVec.ofNat 5 (curWord &&& 0x1F)
        let rd : _root_.Arm64.Reg := .gpr rdBits
        let ldrWord := (_root_.Arm64.encode (.ldr .W64 .X64 false rd (.Offset rd 0#64))).getD 0#32
        textBuf := writeU32At textBuf r.offset ldrWord.toNat
        textRelocBuf := textRelocBuf ++ encodeRelocInfo r.offset sIdx false 2 true 6 -- GOT_LOAD_PAGEOFF12
      else
        textRelocBuf := textRelocBuf ++ encodeRelocInfo r.offset sIdx false 2 true 4 -- PAGEOFF12

  -- 6. Encode __data and extra-section relocations (`ARM64_RELOC_UNSIGNED`, r_length = 3 for 64-bit pointer)
  let mut dataRelocBuf : Array UInt8 := #[]
  for dr in dataRelocs do
    let sIdx := symIdxOf dr.symbol
    dataRelocBuf := dataRelocBuf ++ encodeRelocInfo dr.offset sIdx false 3 true 0 -- ARM64_RELOC_UNSIGNED
  let mut extraRelocBufs : Array (Array UInt8) := Array.mkEmpty extraSects.size
  for es in extraSects do
    let mut rbuf : Array UInt8 := #[]
    for dr in es.relocs do
      let sIdx := symIdxOf dr.symbol
      rbuf := rbuf ++ encodeRelocInfo dr.offset sIdx false 3 true 0 -- ARM64_RELOC_UNSIGNED
    extraRelocBufs := extraRelocBufs.push rbuf

  -- 7. Build string table & nlist_64 array
  let mut strtab : StrTab := {}
  let mut symtabBuf : Array UInt8 := #[]
  for s in allSyms do
    let (st', strx) := strtab.add s.machName
    strtab := st'
    symtabBuf := symtabBuf ++ encodeNlist64 strx s
  let strtabBytes := alignBuf strtab.bytes 4

  -- 8. Compute exact file offsets
  let totalSects   := 4 + extraSects.size
  let segCmdSize   := 72 + totalSects * 80
  let buildCmdSize := 24
  let symCmdSize   := 24
  let sizeofcmds   := segCmdSize + buildCmdSize + symCmdSize
  let hdrEnd       := 32 + sizeofcmds
  let segFileOff   := alignNat hdrEnd 16

  let textFileOff  := segFileOff + textAddr
  let constFileOff := segFileOff + constAddr
  let dataFileOff  := segFileOff + dataAddr
  let segFileSize  :=
    if extraSects.isEmpty then dataAddr + dataBuf.size
    else extraAddrs.back! + extraSects.back!.buf.size

  let mut cursor := segFileOff + segFileSize
  cursor := alignNat cursor 4
  let textRelOff := if textRelocs.isEmpty then 0 else cursor
  cursor := cursor + textRelocBuf.size
  cursor := alignNat cursor 4
  let dataRelOff := if dataRelocs.isEmpty then 0 else cursor
  cursor := cursor + dataRelocBuf.size
  let mut extraRelOffs : Array Nat := Array.mkEmpty extraSects.size
  for i in [0 : extraSects.size] do
    cursor := alignNat cursor 4
    let rbuf := extraRelocBufs[i]!
    let roff := if rbuf.isEmpty then 0 else cursor
    extraRelOffs := extraRelOffs.push roff
    cursor := cursor + rbuf.size
  cursor := alignNat cursor 8
  let symOff := cursor
  cursor := cursor + symtabBuf.size
  let strOff := cursor

  -- 9. Assemble Mach-O binary
  let mut out : Array UInt8 := #[]
  -- mach_header_64 (32 bytes)
  out := pushU32 out 0xFEEDFACF    -- MH_MAGIC_64
  out := pushU32 out 0x0100000C    -- CPU_TYPE_ARM64
  out := pushU32 out 0             -- CPU_SUBTYPE_ARM64_ALL
  out := pushU32 out 1             -- MH_OBJECT
  out := pushU32 out 3             -- ncmds
  out := pushU32 out sizeofcmds    -- sizeofcmds
  out := pushU32 out 0x2000        -- MH_SUBSECTIONS_VIA_SYMBOLS
  out := pushU32 out 0             -- reserved

  -- LC_SEGMENT_64
  out := pushU32 out 0x19          -- LC_SEGMENT_64
  out := pushU32 out segCmdSize
  out := pushFixedStr16 out ""     -- unnamed segment for MH_OBJECT
  out := pushU64 out 0             -- vmaddr
  out := pushU64 out totalVmSize   -- vmsize
  out := pushU64 out segFileOff    -- fileoff
  out := pushU64 out segFileSize   -- filesize
  out := pushU32 out 7             -- maxprot (RWX)
  out := pushU32 out 7             -- initprot (RWX)
  out := pushU32 out totalSects    -- nsects
  out := pushU32 out 0             -- flags

  out := out ++ encodeSection64 {
    sectName := "__text", segName := "__TEXT",
    addr := textAddr, size := textBuf.size, offset := textFileOff,
    alignLog2 := 4, reloff := textRelOff, nreloc := textRelocs.size,
    flags := 0x80000400 -- S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
  }
  out := out ++ encodeSection64 {
    sectName := "__const", segName := "__TEXT",
    addr := constAddr, size := constBuf.size, offset := constFileOff,
    alignLog2 := 3, reloff := 0, nreloc := 0, flags := 0
  }
  out := out ++ encodeSection64 {
    sectName := "__data", segName := "__DATA",
    addr := dataAddr, size := dataBuf.size, offset := dataFileOff,
    alignLog2 := 3, reloff := dataRelOff, nreloc := dataRelocs.size, flags := 0
  }
  for i in [0 : extraSects.size] do
    let es := extraSects[i]!
    let ea := extraAddrs[i]!
    out := out ++ encodeSection64 {
      sectName := es.sectName, segName := es.segName,
      addr := ea, size := es.buf.size, offset := segFileOff + ea,
      alignLog2 := es.alignLog2, reloff := extraRelOffs[i]!, nreloc := es.relocs.size,
      flags := es.flags
    }
  out := out ++ encodeSection64 {
    sectName := "__bss", segName := "__DATA",
    addr := bssAddr, size := bssSize, offset := 0,
    alignLog2 := 3, reloff := 0, nreloc := 0, flags := 1 -- S_ZEROFILL
  }

  -- LC_BUILD_VERSION (24 bytes)
  out := pushU32 out 0x32 -- LC_BUILD_VERSION
  out := pushU32 out buildCmdSize
  out := pushU32 out platform.platformId
  out := pushU32 out platform.versionWord -- minos
  out := pushU32 out platform.versionWord -- sdk
  out := pushU32 out 0                    -- ntools

  -- LC_SYMTAB (24 bytes)
  out := pushU32 out 0x02 -- LC_SYMTAB
  out := pushU32 out symCmdSize
  out := pushU32 out symOff
  out := pushU32 out allSyms.size
  out := pushU32 out strOff
  out := pushU32 out strtabBytes.size

  -- Pad to segFileOff, write section contents
  while out.size < segFileOff do out := out.push 0
  out := out ++ textBuf
  while out.size < constFileOff do out := out.push 0
  out := out ++ constBuf
  while out.size < dataFileOff do out := out.push 0
  out := out ++ dataBuf
  for i in [0 : extraSects.size] do
    let fileOff := segFileOff + extraAddrs[i]!
    while out.size < fileOff do out := out.push 0
    out := out ++ extraSects[i]!.buf

  -- Write relocations, symbol table, string table
  if !textRelocs.isEmpty then
    while out.size < textRelOff do out := out.push 0
    out := out ++ textRelocBuf
  if !dataRelocs.isEmpty then
    while out.size < dataRelOff do out := out.push 0
    out := out ++ dataRelocBuf
  for i in [0 : extraSects.size] do
    let rbuf := extraRelocBufs[i]!
    if !rbuf.isEmpty then
      while out.size < extraRelOffs[i]! do out := out.push 0
      out := out ++ rbuf
  while out.size < symOff do out := out.push 0
  out := out ++ symtabBuf
  while out.size < strOff do out := out.push 0
  out := out ++ strtabBytes

  return ByteArray.mk out

end LeanSilicon.Object.MachO64
