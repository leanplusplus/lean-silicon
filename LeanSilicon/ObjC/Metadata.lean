/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import LeanSilicon.LowIR.AST

/-!
  Generic ARM64 Mach-O Objective-C ABI v2, Block ABI, and image-initializer metadata emitter.

  Produces pure `LowIR.GlobalDef` and `LowIR.Func` artifacts consumed by `ImpureBridge`:
  - `__DATA,__mod_init_func` image constructors
  - `__DATA,__objc_imageinfo` ABI marker
  - Static Objective-C ABI v2 classes (`_OBJC_CLASS_$_*`, `_OBJC_METACLASS_$_*`,
    `__DATA,__objc_const` RO structs & method lists, `__DATA,__objc_data`, `__DATA,__objc_classlist`)
  - `_NSConcreteGlobalBlock` static literals + descriptors
  - `_NSConcreteStackBlock` descriptors + ARC / Lean-RC copy/dispose helper functions

  Contains zero application-, framework-, or SDK-specific names.
-/

namespace LeanSilicon.ObjC.Metadata

set_option linter.constructorNameAsVariable false

open LeanSilicon.LowIR

/-! ## 1. Mach-O Section Descriptors & Byte Encoding Helpers -/

def secModInitFunc : Option (String × String × Nat) :=
  some ("__DATA", "__mod_init_func", 0x9) -- S_MOD_INIT_FUNC_POINTERS

def secObjcData : Option (String × String × Nat) :=
  some ("__DATA", "__objc_data", 0x0)

def secObjcConst : Option (String × String × Nat) :=
  some ("__DATA", "__objc_const", 0x0)

def secObjcClassList : Option (String × String × Nat) :=
  some ("__DATA", "__objc_classlist", 0x10000000) -- S_ATTR_NO_DEAD_STRIP

def secObjcImageInfo : Option (String × String × Nat) :=
  some ("__DATA", "__objc_imageinfo", 0x10000000) -- S_ATTR_NO_DEAD_STRIP

def u32LE (v : UInt32) : ByteArray :=
  let n := v.toNat
  ByteArray.mk #[
    UInt8.ofNat (n &&& 0xFF),
    UInt8.ofNat ((n >>> 8) &&& 0xFF),
    UInt8.ofNat ((n >>> 16) &&& 0xFF),
    UInt8.ofNat ((n >>> 24) &&& 0xFF)
  ]

def u64LE (v : UInt64) : ByteArray :=
  let n := v.toNat
  ByteArray.mk #[
    UInt8.ofNat (n &&& 0xFF),
    UInt8.ofNat ((n >>> 8) &&& 0xFF),
    UInt8.ofNat ((n >>> 16) &&& 0xFF),
    UInt8.ofNat ((n >>> 24) &&& 0xFF),
    UInt8.ofNat ((n >>> 32) &&& 0xFF),
    UInt8.ofNat ((n >>> 40) &&& 0xFF),
    UInt8.ofNat ((n >>> 48) &&& 0xFF),
    UInt8.ofNat ((n >>> 56) &&& 0xFF)
  ]

def cstrBytes (s : String) : ByteArray :=
  ByteArray.mk (s.toUTF8.data.push 0)

def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

/-! ## 2. Minimal SSA Builder for Block Copy/Dispose Helper Functions -/

private structure MetaBuildState where
  nextReg : VReg := 0
  nextBid : BlockId := 0
  curBid : BlockId := 0
  curParams : Array VReg := #[]
  curInstrs : Array Instr := #[]
  blocks : Array Block := #[]
  terminated : Bool := false

private abbrev MetaBuildM := StateM MetaBuildState

private def freshReg : MetaBuildM VReg := do
  let s ← get; let r := s.nextReg; set { s with nextReg := r + 1 }; return r

private def freshBid : MetaBuildM BlockId := do
  let s ← get; let b := s.nextBid; set { s with nextBid := b + 1 }; return b

private def push (ins : Instr) : MetaBuildM Unit := do
  let s ← get
  if !s.terminated then set { s with curInstrs := s.curInstrs.push ins }

private def term (t : Term) : MetaBuildM Unit := do
  let s ← get
  if !s.terminated then
    let blk : Block := { id := s.curBid, params := s.curParams, instrs := s.curInstrs, term := t }
    set { s with blocks := s.blocks.push blk, curInstrs := #[], curParams := #[], terminated := true }

private def startBlock (bid : BlockId) (params : Array VReg := #[]) : MetaBuildM Unit := do
  let s ← get
  set { s with curBid := bid, curParams := params, curInstrs := #[], terminated := false }

private def k (v : UInt64) : MetaBuildM VReg := do
  let r ← freshReg; push (.const r v); return r

private def bin (op : BinOp) (l r : VReg) : MetaBuildM VReg := do
  let d ← freshReg; push (.bin d op l r); return d

private def un (op : UnOp) (x : VReg) : MetaBuildM VReg := do
  let d ← freshReg; push (.un d op x); return d

private def ld (w : Width) (addr : VReg) (off : Int32 := 0) : MetaBuildM VReg := do
  let d ← freshReg; push (.load d w addr off); return d

private def st (w : Width) (addr : VReg) (off : Int32) (val : VReg) : MetaBuildM Unit :=
  push (.store w addr off val)

private def callR (sym : String) (args : Array VReg) : MetaBuildM VReg := do
  let d ← freshReg; push (.call (some d) sym args); return d

private def callV (sym : String) (args : Array VReg) : MetaBuildM Unit :=
  push (.call none sym args)

private def retNone : MetaBuildM Unit := term (.ret none)

private def ifDo (cond : VReg) (thenBody : MetaBuildM Unit) : MetaBuildM Unit := do
  let bThen ← freshBid
  let bDone ← freshBid
  term (.br cond bThen #[] bDone #[] true)
  startBlock bThen
  thenBody
  if !(← get).terminated then term (.jmp bDone #[])
  startBlock bDone

private def ifElseVoid (cond : VReg) (thenBody : MetaBuildM Unit) (elseBody : MetaBuildM Unit) : MetaBuildM Unit := do
  let bThen ← freshBid
  let bElse ← freshBid
  let bDone ← freshBid
  term (.br cond bThen #[] bElse #[] true)
  startBlock bThen
  thenBody
  if !(← get).terminated then term (.jmp bDone #[])
  startBlock bElse
  elseBody
  if !(← get).terminated then term (.jmp bDone #[])
  startBlock bDone

private def mkHelperFunc (name : String) (nParams : Nat) (body : Array VReg → MetaBuildM Unit) : Func :=
  let initSt : MetaBuildState := { nextReg := nParams, nextBid := 1, curBid := 0 }
  let params := Array.range nParams
  let (_, st) := (body params).run initSt
  { name, symbol := name, exported := false, params, blocks := st.blocks }

/-! ## 3. Objective-C Block ABI (`_NSConcreteGlobalBlock` & `_NSConcreteStackBlock`) -/

private def BLOCK_IS_GLOBAL : UInt32 := 0x10000000
private def BLOCK_HAS_SIGNATURE : UInt32 := 0x40000000

/-- Capture retention policy for a captured 64-bit word inside an `_NSConcreteStackBlock`. -/
inductive BlockCaptureKind where
  /-- Plain scalar / non-owning pointer (bitwise copy only). -/
  | raw
  /-- Objective-C object pointer (`objc_retain` / `objc_release`). -/
  | objcObj
  /-- Lean 4 `lean_object *` pointer (Lean RC increment / decrement). -/
  | leanObj
  deriving DecidableEq, Repr, Inhabited

def BlockCaptureKind.ofUInt8 : UInt8 → BlockCaptureKind
  | 1 => .objcObj
  | 2 => .leanObj
  | _ => .raw

/-- Emit static globals for an Objective-C GlobalBlock (`_NSConcreteGlobalBlock`, 32-byte literal +
    32-byte descriptor + type signature string). -/
def mkGlobalBlockGlobals (blockSym invokeFnSym sigEncoding : String) : Array GlobalDef :=
  let sigSym := s!".Lbsig_{blockSym}"
  let descSym := s!"ls_bdesc_{blockSym}"
  let flags : UInt32 := BLOCK_IS_GLOBAL ||| BLOCK_HAS_SIGNATURE
  #[
    { name := sigSym, sizeBytes := sigEncoding.toUTF8.size + 1,
      init := cstrBytes sigEncoding, readOnly := true, align := 1 },
    { name := descSym, sizeBytes := 32, exported := false,
      init := u64LE 0 ++ u64LE 32 ++ u64LE 0 ++ u64LE 0,
      readOnly := false, align := 8,
      relocs := #[{ offset := 16, symbol := sigSym }] },
    { name := blockSym, sizeBytes := 32, exported := false,
      init := u64LE 0 ++ u32LE flags ++ u32LE 0 ++ u64LE 0 ++ u64LE 0,
      readOnly := false, align := 8,
      relocs := #[
        { offset := 0, symbol := "_NSConcreteGlobalBlock" },
        { offset := 16, symbol := invokeFnSym },
        { offset := 24, symbol := descSym }
      ] }
  ]

/-- Emit descriptor globals and ARC/Lean-RC copy/dispose helper functions for an
    `_NSConcreteStackBlock` capturing `captures` words starting at byte offset 32. -/
def mkStackBlockDescAndHelpers (descName sigEncoding : String)
    (captures : Array BlockCaptureKind) : Array GlobalDef × Array Func :=
  let sigSym := s!".Lbsig_{descName}"
  let blockSize : UInt64 := UInt64.ofNat (32 + captures.size * 8)
  let needsHelpers := captures.any (· != .raw)
  if !needsHelpers then
    let globs : Array GlobalDef := #[
      { name := sigSym, sizeBytes := sigEncoding.toUTF8.size + 1,
        init := cstrBytes sigEncoding, readOnly := true, align := 1 },
      { name := descName, sizeBytes := 32, exported := false,
        init := u64LE 0 ++ u64LE blockSize ++ u64LE 0 ++ u64LE 0,
        readOnly := false, align := 8,
        relocs := #[{ offset := 16, symbol := sigSym }] }
    ]
    (globs, #[])
  else
    let copySym := s!"ls_bcopy_{descName}"
    let dispSym := s!"ls_bdisp_{descName}"
    let copyFn := mkHelperFunc copySym 2 fun p => do
      let dst := p[0]!; let src := p[1]!
      for i in [0 : captures.size] do
        let off : Int32 := Int32.ofNat (32 + i * 8)
        let val ← ld .w64 src off
        match captures[i]! with
        | .raw => st .w64 dst off val
        | .objcObj =>
          let r ← callR "objc_retain" #[val]
          st .w64 dst off r
        | .leanObj =>
          let bit ← bin .and val (← k 1)
          let isPtr ← bin .eq bit (← k 0)
          ifDo isPtr do
            let rc ← un (.sext .w32) (← ld .w32 val 0)
            let isPos ← bin .sgt rc (← k 0)
            ifDo isPos do
              let rc1 ← bin .add rc (← k 1)
              st .w32 val 0 rc1
            let isNeg ← bin .slt rc (← k 0)
            ifDo isNeg do
              push (.atomicSub32 val (← k 1))
          st .w64 dst off val
      retNone
    let dispFn := mkHelperFunc dispSym 1 fun p => do
      let src := p[0]!
      for i in [0 : captures.size] do
        let off : Int32 := Int32.ofNat (32 + i * 8)
        let val ← ld .w64 src off
        match captures[i]! with
        | .raw => pure ()
        | .objcObj => callV "objc_release" #[val]
        | .leanObj =>
          let bit ← bin .and val (← k 1)
          let isPtr ← bin .eq bit (← k 0)
          ifDo isPtr do
            let rc ← un (.sext .w32) (← ld .w32 val 0)
            let gt1 ← bin .sgt rc (← k 1)
            ifElseVoid gt1
              (do st .w32 val 0 (← bin .sub rc (← k 1)))
              (do
                let nz ← bin .ne rc (← k 0)
                ifDo nz do callV "lean_dec_ref_cold" #[val])
      retNone
    let globs : Array GlobalDef := #[
      { name := sigSym, sizeBytes := sigEncoding.toUTF8.size + 1,
        init := cstrBytes sigEncoding, readOnly := true, align := 1 },
      { name := descName, sizeBytes := 48, exported := false,
        init := u64LE 0 ++ u64LE blockSize ++ u64LE 0 ++ u64LE 0 ++ u64LE 0 ++ u64LE 0,
        readOnly := false, align := 8,
        relocs := #[
          { offset := 16, symbol := copySym },
          { offset := 24, symbol := dispSym },
          { offset := 32, symbol := sigSym }
        ] }
    ]
    (globs, #[copyFn, dispFn])

/-! ## 4. Mach-O Constructors & Objective-C ABI v2 Static Class Metadata -/

structure ObjCMethodEntry where
  selector : String
  types : String
  impSym : String
  isClassMethod : Bool := false
  deriving Repr, Inhabited

/-- Emit an 8-byte Mach-O `__DATA,__mod_init_func` entry so `dyld` invokes `initFnSym` at load time. -/
def mkModInitEntry (entrySym initFnSym : String) : GlobalDef :=
  { name := entrySym, sizeBytes := 8, exported := false,
    init := u64LE 0, readOnly := false, align := 8,
    relocs := #[{ offset := 0, symbol := initFnSym }],
    section? := secModInitFunc }

/-- Mach-O `__DATA,__objc_imageinfo` marker (version 0, flags = 64). -/
def objcImageInfoGlobal (symName : String := "ls_objc_imageinfo") : GlobalDef :=
  { name := symName, sizeBytes := 8, exported := false,
    init := u32LE 0 ++ u32LE 64, readOnly := false, align := 4,
    section? := secObjcImageInfo }

/-- Emit full ARM64 Objective-C ABI v2 static class metadata (`_OBJC_CLASS_$_<cls>`,
    `_OBJC_METACLASS_$_<cls>`, method lists, RO structs, `__DATA,__objc_classlist`). -/
def emitStaticClassGlobals (clsName superName : String)
    (methods : Array ObjCMethodEntry) : Array GlobalDef := Id.run do
  let mut globs : Array GlobalDef := #[]
  let clsNameStrSym := s!".Lobjc_cname_{clsName}"
  globs := globs.push {
    name := clsNameStrSym, sizeBytes := clsName.toUTF8.size + 1,
    init := cstrBytes clsName, readOnly := true, align := 1
  }

  let emitMethodList (tag : String) (ms : Array ObjCMethodEntry) :
      Array GlobalDef × Option String := Id.run do
    if ms.isEmpty then return (#[], none)
    let mut gs : Array GlobalDef := #[]
    let listSym := s!"ls_objc_{tag}_methods_{clsName}"
    let mut buf := u32LE 24 ++ u32LE (UInt32.ofNat ms.size)
    let mut rels : Array DataReloc := #[]
    for i in [0 : ms.size] do
      let m := ms[i]!
      let nSym := s!".Lobjc_mname_{clsName}_{tag}_{i}"
      let tSym := s!".Lobjc_mtype_{clsName}_{tag}_{i}"
      gs := gs.push ({
        name := nSym, sizeBytes := m.selector.toUTF8.size + 1,
        init := cstrBytes m.selector, readOnly := true, align := 1
      })
      gs := gs.push ({
        name := tSym, sizeBytes := m.types.toUTF8.size + 1,
        init := cstrBytes m.types, readOnly := true, align := 1
      })
      let baseOff := 8 + i * 24
      buf := buf ++ u64LE 0 ++ u64LE 0 ++ u64LE 0
      rels := rels.push { offset := baseOff, symbol := nSym }
      rels := rels.push { offset := baseOff + 8, symbol := tSym }
      rels := rels.push { offset := baseOff + 16, symbol := m.impSym }
    gs := gs.push {
      name := listSym, sizeBytes := buf.size, exported := false,
      init := buf, readOnly := false, align := 8, relocs := rels,
      section? := secObjcConst
    }
    return (gs, some listSym)

  let instMs := methods.filter (!·.isClassMethod)
  let clsMs := methods.filter (·.isClassMethod)
  let (ig, instListSym?) := emitMethodList "inst" instMs
  let (cg, clsListSym?) := emitMethodList "cls" clsMs
  globs := globs ++ ig ++ cg

  let metaRoSym := s!"ls_objc_metaclass_ro_{clsName}"
  let mut metaRoRels : Array DataReloc := #[{ offset := 24, symbol := clsNameStrSym }]
  if let some cl := clsListSym? then
    metaRoRels := metaRoRels.push { offset := 32, symbol := cl }
  globs := globs.push {
    name := metaRoSym, sizeBytes := 72, exported := false,
    init := u32LE 1 ++ u32LE 40 ++ u32LE 40 ++ u32LE 0 ++ zeroBytes 56,
    readOnly := false, align := 8, relocs := metaRoRels,
    section? := secObjcConst
  }

  let clsRoSym := s!"ls_objc_class_ro_{clsName}"
  let mut clsRoRels : Array DataReloc := #[{ offset := 24, symbol := clsNameStrSym }]
  if let some il := instListSym? then
    clsRoRels := clsRoRels.push { offset := 32, symbol := il }
  globs := globs.push {
    name := clsRoSym, sizeBytes := 72, exported := false,
    init := u32LE 0 ++ u32LE 8 ++ u32LE 8 ++ u32LE 0 ++ zeroBytes 56,
    readOnly := false, align := 8, relocs := clsRoRels,
    section? := secObjcConst
  }

  let metaSym := s!"OBJC_METACLASS_$_{clsName}"
  let clsSym := s!"OBJC_CLASS_$_{clsName}"
  let superMetaSym := s!"OBJC_METACLASS_$_{superName}"
  let superClsSym := s!"OBJC_CLASS_$_{superName}"

  globs := globs.push {
    name := metaSym, sizeBytes := 40, exported := true,
    init := zeroBytes 40, readOnly := false, align := 8,
    relocs := #[
      { offset := 0, symbol := "OBJC_METACLASS_$_NSObject" },
      { offset := 8, symbol := superMetaSym },
      { offset := 16, symbol := "_objc_empty_cache" },
      { offset := 32, symbol := metaRoSym }
    ],
    section? := secObjcData
  }
  globs := globs.push {
    name := clsSym, sizeBytes := 40, exported := true,
    init := zeroBytes 40, readOnly := false, align := 8,
    relocs := #[
      { offset := 0, symbol := metaSym },
      { offset := 8, symbol := superClsSym },
      { offset := 16, symbol := "_objc_empty_cache" },
      { offset := 32, symbol := clsRoSym }
    ],
    section? := secObjcData
  }
  globs := globs.push {
    name := s!"ls_objc_classlist_{clsName}", sizeBytes := 8, exported := false,
    init := u64LE 0, readOnly := false, align := 8,
    relocs := #[{ offset := 0, symbol := clsSym }],
    section? := secObjcClassList
  }
  return globs

end LeanSilicon.ObjC.Metadata
