/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import Std.Data.HashSet
import LeanSilicon.LowIR.AST
import LeanSilicon.Target.X86.Emit
import LeanSilicon.Target.ARM64.Emit

namespace LeanSilicon.Object.ELF64

open LeanSilicon.LowIR
open LeanSilicon.Target.X86_64
open LeanSilicon.Target.ARM64

private def pushU8 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  a.push (UInt8.ofNat (v &&& 0xFF))

private def pushU16 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  let a := pushU8 a v
  pushU8 a (v >>> 8)

private def pushU32 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  let a := pushU16 a v
  pushU16 a (v >>> 16)

private def pushU64 (a : Array UInt8) (v : Nat) : Array UInt8 :=
  let a := pushU32 a v
  pushU32 a (v >>> 32)

private def pushI64 (a : Array UInt8) (v : Int) : Array UInt8 :=
  pushU64 a (BitVec.ofInt 64 v).toNat

private def pushFill (a : Array UInt8) (n : Nat) (fill : UInt8) : Array UInt8 := Id.run do
  let mut out := a
  for _ in [0:n] do out := out.push fill
  return out

private def alignBufWith (a : Array UInt8) (align : Nat) (fill : UInt8) : Array UInt8 :=
  if align <= 1 then a
  else
    let rem := a.size % align
    if rem == 0 then a else pushFill a (align - rem) fill

private def alignBuf (a : Array UInt8) (align : Nat) : Array UInt8 :=
  alignBufWith a align 0

/-- ELF64 string table builder (starts with NUL byte at offset 0). -/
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
      let utf8 := s.toUTF8.data
      let bytes := (st.bytes ++ utf8).push 0
      ({ bytes, entries := st.entries.insert s off }, off)

/-- ELF64 symbol entry. -/
private structure SymEntry where
  name : String
  /-- `0` = STB_LOCAL, `1` = STB_GLOBAL -/
  bind : Nat
  /-- `0` = NOTYPE, `1` = OBJECT, `2` = FUNC, `3` = SECTION -/
  symType : Nat
  /-- `0` = STV_DEFAULT, `2` = STV_HIDDEN -/
  other : Nat := 0
  shndx : Nat
  value : Nat
  size : Nat
  deriving Repr

private def encodeSym (nameOff : Nat) (s : SymEntry) : Array UInt8 :=
  let info := (s.bind <<< 4) ||| (s.symType &&& 0xF)
  let a := #[]
  let a := pushU32 a nameOff
  let a := pushU8 a info
  let a := pushU8 a s.other
  let a := pushU16 a s.shndx
  let a := pushU64 a s.value
  pushU64 a s.size

private def relocTypeNum : RelocKind → Nat
  | .pc32  => 2 -- R_X86_64_PC32
  | .plt32 => 4 -- R_X86_64_PLT32

private def arm64RelocTypeNum : ArmRelocKind → Nat
  | .branch26  => 283 -- R_AARCH64_CALL26
  | .page21    => 275 -- R_AARCH64_ADR_PREL_PG_HI21
  | .pageoff12 => 277 -- R_AARCH64_ADD_ABS_LO12_NC

private def encodeRela (offset : Nat) (symIdx : Nat) (rType : Nat) (addend : Int) : Array UInt8 :=
  let info := (symIdx <<< 32) ||| (rType &&& 0xFFFFFFFF)
  let a := #[]
  let a := pushU64 a offset
  let a := pushU64 a info
  pushI64 a addend

private structure Shdr where
  nameOff : Nat
  shType : Nat
  flags : Nat
  addr : Nat := 0
  offset : Nat
  size : Nat
  link : Nat := 0
  info : Nat := 0
  addralign : Nat
  entsize : Nat := 0

private def encodeShdr (s : Shdr) : Array UInt8 :=
  let a := #[]
  let a := pushU32 a s.nameOff
  let a := pushU32 a s.shType
  let a := pushU64 a s.flags
  let a := pushU64 a s.addr
  let a := pushU64 a s.offset
  let a := pushU64 a s.size
  let a := pushU32 a s.link
  let a := pushU32 a s.info
  let a := pushU64 a s.addralign
  pushU64 a s.entsize

/-- Architecture-neutral relocation record for `emitElf64Core`. -/
private structure ElfRelocEntry where
  offset : Nat
  symbol : String
  rType : Nat
  addend : Int

/-- Architecture-neutral emitted function record for `emitElf64Core`. -/
private structure ElfFuncData where
  symbol : String
  exported : Bool
  weak : Bool := false
  code : ByteArray
  relocs : Array ElfRelocEntry
  roStrings : Array (String × String)

/-- Pending content section prior to final file-offset assembly. -/
private structure RawSec where
  name : String
  shType : Nat
  flags : Nat
  addralign : Nat
  data : Array UInt8
  nobitsSize : Nat := 0

/-- Pending relocation section referencing `targetShndx`. -/
private structure PendingRela where
  name : String
  targetShndx : Nat
  entries : Array ElfRelocEntry

/-- Emit a standards-compliant ELF64 relocatable object (`ET_REL`).
    When `functionSections` is true (default), emits per-function `.text.<sym>` + `.rela.text.<sym>`,
    per-global `.rodata.<sym>`/`.data.<sym>`/`.bss.<sym>`, and per-string `.rodata.str.<sym>` sections
    (matching Clang `-ffunction-sections -fdata-sections` so `ld.lld --gc-sections --icf=all` strips
    dead code, globals, and string literals). When `functionSections` is false, combines code/data/
    strings into monolithic `.text`/`.rodata`/`.data`/`.bss` sections.
    When `hiddenVisibility` is true, defined global symbols get `STV_HIDDEN` (matching
    `-fvisibility=hidden` for bare-metal PIE links with zero GOT/PLT relocations). -/
private def emitElf64Core (eMachine : Nat) (dataRelocType : Nat)
    (globals : Array GlobalDef) (funcs : Array ElfFuncData)
    (hiddenVisibility : Bool := false) (functionSections : Bool := true) : ByteArray := Id.run do
  let visOf (exported : Bool) : Nat := if hiddenVisibility && exported then 2 else 0

  let mut rawSecs : Array RawSec := #[]
  let mut pendingRelas : Array PendingRela := #[]

  let mut localSyms : Array SymEntry := #[
    -- Symbol 0: STN_UNDEF
    { name := "", bind := 0, symType := 0, shndx := 0, value := 0, size := 0 }
  ]
  let mut globalSyms : Array SymEntry := #[]
  let mut definedNames : Std.HashSet String := {}
  let mut seenRoStrs : Std.HashSet String := {}

  -- AArch64 uses 4-byte alignment so ld.lld never inserts 0x00000000 padding words between functions.
  let textAlign : Nat := if eMachine == 183 then 4 else 16

  if functionSections then
    -- Per-string `.rodata.str.<sym>` sections so dead functions' literals are GC'd by ld.lld
    for f in funcs do
      for (sym, text) in f.roStrings do
        if !seenRoStrs.contains sym then
          seenRoStrs := seenRoStrs.insert sym
          definedNames := definedNames.insert sym
          let bytes := text.toUTF8.data.push 0
          let shndx := 1 + rawSecs.size
          rawSecs := rawSecs.push {
            name := ".rodata.str." ++ sym, shType := 1, flags := 0x2, addralign := 1, data := bytes
          }
          localSyms := localSyms.push {
            name := sym, bind := 0, symType := 1, shndx, value := 0, size := bytes.size
          }

    -- Per-global sections (`.rodata.<sym>`, `.data.<sym>`, or `.bss.<sym>`)
    for g in globals do
      definedNames := definedNames.insert g.name
      let a := max g.align 1
      let shndx := 1 + rawSecs.size
      let sz : Nat :=
        if g.init.isEmpty then max g.sizeBytes 1 else g.init.size
      if g.init.isEmpty then
        rawSecs := rawSecs.push {
          name := ".bss." ++ g.name, shType := 8, flags := 0x3, addralign := a,
          data := #[], nobitsSize := sz
        }
      else if g.readOnly && g.relocs.isEmpty then
        rawSecs := rawSecs.push {
          name := ".rodata." ++ g.name, shType := 1, flags := 0x2, addralign := a,
          data := g.init.data
        }
      else
        rawSecs := rawSecs.push {
          name := ".data." ++ g.name, shType := 1, flags := 0x3, addralign := a,
          data := g.init.data
        }
        if !g.relocs.isEmpty then
          let entries := g.relocs.map fun dr => {
            offset := dr.offset, symbol := dr.symbol, rType := dataRelocType, addend := dr.addend
          }
          pendingRelas := pendingRelas.push {
            name := ".rela.data." ++ g.name, targetShndx := shndx, entries
          }
      let entry : SymEntry := {
        name := g.name
        bind := if g.exported then 1 else 0
        symType := 1 -- STT_OBJECT
        other := visOf g.exported
        shndx
        value := 0
        size := sz
      }
      if g.exported then globalSyms := globalSyms.push entry
      else localSyms := localSyms.push entry

    -- Per-function sections (`.text.<sym>`)
    if funcs.isEmpty then
      rawSecs := rawSecs.push {
        name := ".text", shType := 1, flags := 0x6, addralign := textAlign, data := #[]
      }
    else
      for f in funcs do
        definedNames := definedNames.insert f.symbol
        let shndx := 1 + rawSecs.size
        rawSecs := rawSecs.push {
          name := ".text." ++ f.symbol, shType := 1, flags := 0x6, addralign := textAlign,
          data := f.code.data
        }
        let isNonLocal := f.exported || f.weak
        let entry : SymEntry := {
          name := f.symbol
          bind := if f.weak then 2 else if f.exported then 1 else 0
          symType := 2 -- STT_FUNC
          other := visOf isNonLocal
          shndx
          value := 0
          size := f.code.size
        }
        if isNonLocal then globalSyms := globalSyms.push entry
        else localSyms := localSyms.push entry
        if !f.relocs.isEmpty then
          pendingRelas := pendingRelas.push {
            name := ".rela.text." ++ f.symbol, targetShndx := shndx, entries := f.relocs
          }
  else
    -- Monolithic `.rodata`, `.data`, `.bss`, `.text`
    let mut roBuf : Array UInt8 := #[]
    let mut roAlign : Nat := 1
    let mut roSyms : Array (SymEntry × Bool) := #[]
    for f in funcs do
      for (sym, text) in f.roStrings do
        if !seenRoStrs.contains sym then
          seenRoStrs := seenRoStrs.insert sym
          definedNames := definedNames.insert sym
          let off := roBuf.size
          let bytes := text.toUTF8.data.push 0
          roBuf := roBuf ++ bytes
          roSyms := roSyms.push ({
            name := sym, bind := 0, symType := 1, shndx := 0, value := off, size := bytes.size
          }, false)

    let mut dataBuf : Array UInt8 := #[]
    let mut dataAlign : Nat := 1
    let mut dataSyms : Array (SymEntry × Bool) := #[]
    let mut dataRelas : Array ElfRelocEntry := #[]

    let mut bssSize : Nat := 0
    let mut bssAlign : Nat := 1
    let mut bssSyms : Array (SymEntry × Bool) := #[]

    for g in globals do
      definedNames := definedNames.insert g.name
      let a := max g.align 1
      let sz : Nat := if g.init.isEmpty then max g.sizeBytes 1 else g.init.size
      if g.init.isEmpty then
        bssAlign := max bssAlign a
        let rem := bssSize % a
        let off := if rem == 0 then bssSize else bssSize + (a - rem)
        bssSize := off + sz
        bssSyms := bssSyms.push ({
          name := g.name, bind := if g.exported then 1 else 0, symType := 1,
          other := visOf g.exported, shndx := 0, value := off, size := sz
        }, g.exported)
      else if g.readOnly && g.relocs.isEmpty then
        roAlign := max roAlign a
        roBuf := alignBuf roBuf a
        let off := roBuf.size
        roBuf := roBuf ++ g.init.data
        roSyms := roSyms.push ({
          name := g.name, bind := if g.exported then 1 else 0, symType := 1,
          other := visOf g.exported, shndx := 0, value := off, size := sz
        }, g.exported)
      else
        dataAlign := max dataAlign a
        dataBuf := alignBuf dataBuf a
        let off := dataBuf.size
        dataBuf := dataBuf ++ g.init.data
        for dr in g.relocs do
          dataRelas := dataRelas.push {
            offset := off + dr.offset, symbol := dr.symbol, rType := dataRelocType, addend := dr.addend
          }
        dataSyms := dataSyms.push ({
          name := g.name, bind := if g.exported then 1 else 0, symType := 1,
          other := visOf g.exported, shndx := 0, value := off, size := sz
        }, g.exported)

    if !roBuf.isEmpty then
      let shndx := 1 + rawSecs.size
      rawSecs := rawSecs.push {
        name := ".rodata", shType := 1, flags := 0x2, addralign := roAlign, data := roBuf
      }
      for (e, isG) in roSyms do
        let e := { e with shndx }
        if isG then globalSyms := globalSyms.push e else localSyms := localSyms.push e

    if !dataBuf.isEmpty then
      let shndx := 1 + rawSecs.size
      rawSecs := rawSecs.push {
        name := ".data", shType := 1, flags := 0x3, addralign := dataAlign, data := dataBuf
      }
      for (e, isG) in dataSyms do
        let e := { e with shndx }
        if isG then globalSyms := globalSyms.push e else localSyms := localSyms.push e
      if !dataRelas.isEmpty then
        pendingRelas := pendingRelas.push {
          name := ".rela.data", targetShndx := shndx, entries := dataRelas
        }

    if bssSize > 0 then
      let shndx := 1 + rawSecs.size
      rawSecs := rawSecs.push {
        name := ".bss", shType := 8, flags := 0x3, addralign := bssAlign,
        data := #[], nobitsSize := bssSize
      }
      for (e, isG) in bssSyms do
        let e := { e with shndx }
        if isG then globalSyms := globalSyms.push e else localSyms := localSyms.push e

    let secText := 1 + rawSecs.size
    let textPad : UInt8 := if eMachine == 183 then 0 else 0x90
    let mut textBuf : Array UInt8 := #[]
    let mut textRelas : Array ElfRelocEntry := #[]
    for f in funcs do
      definedNames := definedNames.insert f.symbol
      textBuf := alignBufWith textBuf textAlign textPad
      let off := textBuf.size
      textBuf := textBuf ++ f.code.data
      let isNonLocal := f.exported || f.weak
      let entry : SymEntry := {
        name := f.symbol
        bind := if f.weak then 2 else if f.exported then 1 else 0
        symType := 2 -- STT_FUNC
        other := visOf isNonLocal
        shndx := secText
        value := off
        size := f.code.size
      }
      if isNonLocal then globalSyms := globalSyms.push entry
      else localSyms := localSyms.push entry
      for rel in f.relocs do
        textRelas := textRelas.push { rel with offset := off + rel.offset }
    rawSecs := rawSecs.push {
      name := ".text", shType := 1, flags := 0x6, addralign := textAlign, data := textBuf
    }
    if !textRelas.isEmpty then
      pendingRelas := pendingRelas.push {
        name := ".rela.text", targetShndx := secText, entries := textRelas
      }

  -- Add SHN_UNDEF global symbols for all referenced external symbols
  let mut undefNames : Std.HashSet String := {}
  for pr in pendingRelas do
    for rel in pr.entries do
      if !definedNames.contains rel.symbol && !undefNames.contains rel.symbol then
        undefNames := undefNames.insert rel.symbol
        globalSyms := globalSyms.push {
          name := rel.symbol, bind := 1, symType := 0, other := 0, shndx := 0, value := 0, size := 0
        }

  -- Final symbol table: ALL STB_LOCAL first, then ALL STB_GLOBAL
  let firstGlobalIdx := localSyms.size
  let syms := localSyms ++ globalSyms

  let mut strtab : StrTab := {}
  let mut symtabBuf : Array UInt8 := #[]
  let mut symMap : Std.HashMap String Nat := {}
  for h : i in 0...syms.size do
    let s := syms[i]
    if !s.name.isEmpty then
      symMap := symMap.insert s.name i
    let (st', nameOff) := strtab.add s.name
    strtab := st'
    symtabBuf := symtabBuf ++ encodeSym nameOff s

  let symIdxOf (name : String) : Nat := symMap[name]?.getD 0

  -- Fixed indices for metadata sections placed after all content & rela sections:
  --   0                           : NULL
  --   1 .. rawSecs.size           : content sections (.rodata.str, .bss.*, .rodata.*, .data.*, .text.*)
  --   rawSecs.size+1 .. +relas    : .rela.* sections
  --   secSymtab                   : .symtab
  --   secStrtab                   : .strtab
  --   secShstr                    : .shstrtab
  --   secGnuStk                   : .note.GNU-stack
  let secSymtab := 1 + rawSecs.size + pendingRelas.size
  let secStrtab := secSymtab + 1
  let secShstr  := secSymtab + 2

  -- Assemble file body and section headers
  let hdrSize := 64
  let mut body : Array UInt8 := #[]
  let mut shstr : StrTab := {}
  let (shstr', shNameNull) := shstr.add ""
  shstr := shstr'
  let mut shdrs : Array Shdr := #[
    { nameOff := shNameNull, shType := 0, flags := 0, offset := 0, size := 0, addralign := 0 }
  ]

  -- Emit content sections
  for rs in rawSecs do
    let (st', nameOff) := shstr.add rs.name
    shstr := st'
    if rs.shType == 8 then
      -- SHT_NOBITS consumes 0 file bytes
      let off := hdrSize + body.size
      shdrs := shdrs.push {
        nameOff, shType := 8, flags := rs.flags, offset := off,
        size := rs.nobitsSize, addralign := rs.addralign
      }
    else
      body := alignBuf body rs.addralign
      let off := hdrSize + body.size
      body := body ++ rs.data
      shdrs := shdrs.push {
        nameOff, shType := rs.shType, flags := rs.flags, offset := off,
        size := rs.data.size, addralign := rs.addralign
      }

  -- Emit .rela.* sections
  for pr in pendingRelas do
    let (st', nameOff) := shstr.add pr.name
    shstr := st'
    let mut rbuf : Array UInt8 := #[]
    for rel in pr.entries do
      rbuf := rbuf ++ encodeRela rel.offset (symIdxOf rel.symbol) rel.rType rel.addend
    body := alignBuf body 8
    let off := hdrSize + body.size
    body := body ++ rbuf
    shdrs := shdrs.push {
      nameOff, shType := 4, flags := 0x40, offset := off, size := rbuf.size,
      link := secSymtab, info := pr.targetShndx, addralign := 8, entsize := 24
    }

  -- .symtab, .strtab, .shstrtab, .note.GNU-stack
  let (shstr', shNameSymtab) := shstr.add ".symtab"
  let (shstr', shNameStrtab) := shstr'.add ".strtab"
  let (shstr', shNameShstr)  := shstr'.add ".shstrtab"
  let (shstr', shNameGnuStk) := shstr'.add ".note.GNU-stack"
  shstr := shstr'

  body := alignBuf body 8
  let offSymtab := hdrSize + body.size
  body := body ++ symtabBuf

  let offStrtab := hdrSize + body.size
  body := body ++ strtab.bytes

  let offShstr := hdrSize + body.size
  body := body ++ shstr.bytes

  let offGnuStk := hdrSize + body.size

  shdrs := shdrs.push {
    nameOff := shNameSymtab, shType := 2, flags := 0, offset := offSymtab, size := symtabBuf.size,
    link := secStrtab, info := firstGlobalIdx, addralign := 8, entsize := 24
  }
  shdrs := shdrs.push {
    nameOff := shNameStrtab, shType := 3, flags := 0, offset := offStrtab, size := strtab.bytes.size,
    addralign := 1
  }
  shdrs := shdrs.push {
    nameOff := shNameShstr, shType := 3, flags := 0, offset := offShstr, size := shstr.bytes.size,
    addralign := 1
  }
  shdrs := shdrs.push {
    nameOff := shNameGnuStk, shType := 1, flags := 0, offset := offGnuStk, size := 0,
    addralign := 1
  }

  body := alignBuf body 8
  let shoff := hdrSize + body.size

  let mut shdrBuf : Array UInt8 := #[]
  for s in shdrs do shdrBuf := shdrBuf ++ encodeShdr s

  let mut ehdr : Array UInt8 := #[
    0x7F, 0x45, 0x4C, 0x46, -- e_ident: "\x7fELF"
    2,                      -- EI_CLASS = ELFCLASS64
    1,                      -- EI_DATA = ELFDATA2LSB
    1,                      -- EI_VERSION = EV_CURRENT
    0,                      -- EI_OSABI = ELFOSABI_NONE
    0, 0, 0, 0, 0, 0, 0, 0  -- EI_PAD
  ]
  ehdr := pushU16 ehdr 1          -- e_type = ET_REL
  ehdr := pushU16 ehdr eMachine   -- e_machine
  ehdr := pushU32 ehdr 1          -- e_version = EV_CURRENT
  ehdr := pushU64 ehdr 0          -- e_entry
  ehdr := pushU64 ehdr 0          -- e_phoff
  ehdr := pushU64 ehdr shoff      -- e_shoff
  ehdr := pushU32 ehdr 0          -- e_flags
  ehdr := pushU16 ehdr 64         -- e_ehsize
  ehdr := pushU16 ehdr 0          -- e_phentsize
  ehdr := pushU16 ehdr 0          -- e_phnum
  ehdr := pushU16 ehdr 64         -- e_shentsize
  ehdr := pushU16 ehdr shdrs.size -- e_shnum
  ehdr := pushU16 ehdr secShstr   -- e_shstrndx

  return ByteArray.mk (ehdr ++ body ++ shdrBuf)

/-- Emit a standards-compliant ELF64 relocatable object file (`ET_REL`, `EM_X86_64`) combining
    `globals` and `funcs`. Compatible with `ld.lld`, GNU `ld`, `objdump`, and `lean-bincheck`. -/
def emitObject (globals : Array GlobalDef) (funcs : Array EmittedFunc)
    (hiddenVisibility : Bool := false) (functionSections : Bool := true) : ByteArray :=
  let elfFuncs := funcs.map fun f => {
    symbol := f.symbol
    exported := f.exported
    code := f.code
    relocs := f.relocs.map fun r => {
      offset := r.offset, symbol := r.symbol, rType := relocTypeNum r.kind, addend := r.addend
    }
    roStrings := f.roStrings
  }
  emitElf64Core 62 1 globals elfFuncs hiddenVisibility functionSections -- EM_X86_64 = 62, R_X86_64_64 = 1

/-- Emit an ELF64 relocatable object file (`ET_REL`, `EM_AARCH64 = 183`) for Linux ARM64,
    Android ARM64, and bare-metal AArch64 (`silo-el2`). -/
def emitArm64Object (globals : Array GlobalDef) (funcs : Array EmittedArmFunc)
    (hiddenVisibility : Bool := false) (functionSections : Bool := true) : ByteArray :=
  let elfFuncs := funcs.map fun f => {
    symbol := f.symbol
    exported := f.exported
    weak := f.weak
    code := f.code
    relocs := f.relocs.map fun r => {
      offset := r.offset, symbol := r.symbol, rType := arm64RelocTypeNum r.kind, addend := r.addend
    }
    roStrings := f.roStrings
  }
  emitElf64Core 183 257 globals elfFuncs hiddenVisibility functionSections -- EM_AARCH64 = 183, R_AARCH64_ABS64 = 257

end LeanSilicon.Object.ELF64
