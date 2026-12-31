/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import Arm64.Trusted.ISA
import Arm64.Testing.Harness.Encode
import LeanSilicon.LowIR.AST
import LeanSilicon.Target.ARM64.ABI
import LeanSilicon.Target.ARM64.Emit

/-!
  Linked multi-function ARM64 + formal Lean heap runtime simulator backed directly by
  Google DeepMind's trusted `Arm64.decode` and `Arm64.execInstPure`.
  Maintains O(1) `Std.HashMap`-backed memory and flat `Array UInt64` register snapshots
  (zero closure-chain blowup) while delegating every single instruction's semantics to
  DeepMind's formal AArch64 ISA evaluator.
-/

namespace LeanSilicon.Verify.Arm64Sim

open _root_.Arm64
open LeanSilicon.LowIR
open LeanSilicon.Target.ARM64

abbrev FastMem := Std.HashMap UInt64 UInt8

def fmReadU32LE (m : FastMem) (addr : UInt64) : Nat :=
  (m.getD addr 0).toNat |||
  ((m.getD (addr + 1) 0).toNat <<< 8) |||
  ((m.getD (addr + 2) 0).toNat <<< 16) |||
  ((m.getD (addr + 3) 0).toNat <<< 24)

def fmReadU16LE (m : FastMem) (addr : UInt64) : Nat :=
  (m.getD addr 0).toNat ||| ((m.getD (addr + 1) 0).toNat <<< 8)

def fmReadU64LE (m : FastMem) (addr : UInt64) : UInt64 :=
  let lo := fmReadU32LE m addr
  let hi := fmReadU32LE m (addr + 4)
  UInt64.ofNat (lo ||| (hi <<< 32))

def fmWriteU32LE (m : FastMem) (addr : UInt64) (v : UInt32) : FastMem :=
  let n := v.toNat
  m
    |>.insert addr       (UInt8.ofNat (n &&& 0xFF))
    |>.insert (addr + 1) (UInt8.ofNat ((n >>> 8) &&& 0xFF))
    |>.insert (addr + 2) (UInt8.ofNat ((n >>> 16) &&& 0xFF))
    |>.insert (addr + 3) (UInt8.ofNat ((n >>> 24) &&& 0xFF))

def fmWriteU64LE (m : FastMem) (addr : UInt64) (v : UInt64) : FastMem :=
  let n := v.toNat
  let m := fmWriteU32LE m addr (UInt32.ofNat (n &&& 0xFFFFFFFF))
  fmWriteU32LE m (addr + 4) (UInt32.ofNat (n >>> 32))

def fmWriteBytes (m : FastMem) (addr : UInt64) (bs : ByteArray) : FastMem := Id.run do
  let mut out := m
  for i in [0 : bs.size] do
    out := out.insert (addr + UInt64.ofNat i) bs.data[i]!
  return out

def fmReadLeanString (m : FastMem) (obj : UInt64) : String := Id.run do
  let mSize := (fmReadU64LE m (obj + 8)).toNat
  let nBytes := if mSize > 0 then mSize - 1 else 0
  let mut bs : Array UInt8 := #[]
  for i in [0 : nBytes] do
    bs := bs.push (m.getD (obj + 32 + UInt64.ofNat i) 0)
  return String.fromUTF8! (ByteArray.mk bs)

structure ArmSimEnv where
  mem : FastMem
  symAddrs : Std.HashMap String UInt64
  rtStubByAddr : Std.HashMap UInt64 String
  heapPtr : UInt64 := 0x2000000
  liveAllocs : Nat := 0
  totalAllocs : Nat := 0
  totalFrees : Nat := 0
  /-- Pending store-exclusive outcomes (`true` = `STXR`/`STLXR` fails), consumed one per executed
      store-exclusive. Empty means every one succeeds. -/
  exclFails : List Bool := []

private def alignU64 (n align : UInt64) : UInt64 :=
  if align <= 1 then n else ((n + align - 1) / align) * align

/-- Link `globals` and `funcs` into a flat executable memory image for DeepMind `Arm64` simulation.
    Patches `BRANCH26`, `PAGE21`, `PAGEOFF12`, and `.data` 64-bit relocations using `Arm64.encode`. -/
def linkArmForSim (globals : Array GlobalDef) (funcs : Array EmittedArmFunc) :
    Except String ArmSimEnv := do
  let mut mem : FastMem := {}
  let mut symAddrs : Std.HashMap String UInt64 := {}
  let mut rtStubByAddr : Std.HashMap UInt64 String := {}
  let mut stubCursor : UInt64 := 0x01800000

  let mut textCursor : UInt64 := 0x400000
  let mut funcLayouts : Array (EmittedArmFunc × UInt64) := #[]
  for f in funcs do
    textCursor := alignU64 textCursor 16
    let addr := textCursor
    mem := fmWriteBytes mem addr f.code
    symAddrs := symAddrs.insert f.symbol addr
    funcLayouts := funcLayouts.push (f, addr)
    textCursor := addr + UInt64.ofNat f.code.size

  let mut dataCursor : UInt64 := 0x1000000
  let mut globalLayouts : Array (GlobalDef × UInt64) := #[]
  for g in globals do
    dataCursor := alignU64 dataCursor (UInt64.ofNat (max g.align 8))
    let addr := dataCursor
    let sz := if g.init.isEmpty then max g.sizeBytes 8 else g.init.size
    if g.init.isEmpty then
      for i in [0 : sz] do mem := mem.insert (addr + UInt64.ofNat i) 0
    else
      mem := fmWriteBytes mem addr g.init
    symAddrs := symAddrs.insert g.name addr
    globalLayouts := globalLayouts.push (g, addr)
    dataCursor := addr + UInt64.ofNat sz

  for f in funcs do
    for (sym, text) in f.roStrings do
      if !symAddrs.contains sym then
        dataCursor := alignU64 dataCursor 8
        let addr := dataCursor
        let utf8 := text.toUTF8
        mem := fmWriteBytes mem addr utf8
        mem := mem.insert (addr + UInt64.ofNat utf8.size) 0
        symAddrs := symAddrs.insert sym addr
        dataCursor := addr + UInt64.ofNat (utf8.size + 1)

  let ensureSym (sym : String) (sAddrs : Std.HashMap String UInt64)
      (rStubs : Std.HashMap UInt64 String) (sCur : UInt64) :
      UInt64 × Std.HashMap String UInt64 × Std.HashMap UInt64 String × UInt64 :=
    match sAddrs[sym]? with
    | some a => (a, sAddrs, rStubs, sCur)
    | none =>
      let a := sCur
      (a, sAddrs.insert sym a, rStubs.insert a sym, sCur + 16)

  -- Apply 64-bit data relocations
  for (g, gAddr) in globalLayouts do
    for dr in g.relocs do
      let (tAddr, s', r', sc') := ensureSym dr.symbol symAddrs rtStubByAddr stubCursor
      symAddrs := s'; rtStubByAddr := r'; stubCursor := sc'
      let val := UInt64.ofNat ((Int.ofNat tAddr.toNat + dr.addend).toNat)
      mem := fmWriteU64LE mem (gAddr + UInt64.ofNat dr.offset) val

  -- Apply ARM64 text relocations using DeepMind `Arm64.decode` + `Arm64.encode`
  for (f, fAddr) in funcLayouts do
    for rel in f.relocs do
      let (tAddr, s', r', sc') := ensureSym rel.symbol symAddrs rtStubByAddr stubCursor
      symAddrs := s'; rtStubByAddr := r'; stubCursor := sc'
      let patchAddr := fAddr + UInt64.ofNat rel.offset
      let oldWord := BitVec.ofNat 32 (fmReadU32LE mem patchAddr)
      let some oldInstr := _root_.Arm64.decode oldWord
        | throw s!"Arm64Sim link: failed to decode word at 0x{String.ofList (Nat.toDigits 16 patchAddr.toNat)}"
      let target := UInt64.ofNat ((Int.ofNat tAddr.toNat + rel.addend).toNat)
      let patchedInstr : _root_.Arm64.Instr ←
        match rel.kind, oldInstr with
        | .branch26, .bl _ =>
          let diff := Int.ofNat target.toNat - Int.ofNat patchAddr.toNat
          pure (.bl (BitVec.ofInt 64 diff))
        | .page21, .adr true rd _ =>
          let tPage : Int := Int.ofNat (target &&& ~~~0xFFF).toNat
          let pPage : Int := Int.ofNat (patchAddr &&& ~~~0xFFF).toNat
          pure (.adr true rd (BitVec.ofInt 64 (tPage - pPage)))
        | .pageoff12, .addSubImm .W64 .ADD rd rn _ false =>
          let off12 := (target &&& 0xFFF).toNat
          pure (.addSubImm .W64 .ADD rd rn (BitVec.ofNat 12 off12) false)
        | k, i =>
          throw s!"Arm64Sim link: unexpected reloc {repr k} on {repr i}"
      let some newWord := _root_.Arm64.encode patchedInstr
        | throw s!"Arm64Sim link: failed to re-encode {repr patchedInstr}"
      mem := fmWriteU32LE mem patchAddr (UInt32.ofNat newWord.toNat)

  return { mem, symAddrs, rtStubByAddr }

private def readRegFromArr (regs : Array UInt64) (sp : UInt64) (r : Reg) : UInt64 :=
  match r with
  | .gpr idx => regs.getD idx.toNat 0
  | .sp      => sp
  | .xzr     => 0

private def evalAddrEA (regs : Array UInt64) (sp : UInt64) : AddrMode → UInt64
  | .Offset base off => readRegFromArr regs sp base + UInt64.ofNat off.toNat
  | .UnscaledOffset base off => readRegFromArr regs sp base + UInt64.ofNat off.toNat
  | .PreIndex base off => readRegFromArr regs sp base + UInt64.ofNat off.toNat
  | .PostIndex base _ => readRegFromArr regs sp base
  | .RegOffset base idx _ _ => readRegFromArr regs sp base + readRegFromArr regs sp idx

private def memWidthLen : MemWidth → Nat
  | .B8 => 1 | .H16 => 2 | .W32 => 4 | .X64 => 8

private def simdMemWidthLen : SimdMemSize → Nat
  | .B8 => 1 | .H16 => 2 | .S32 => 4 | .D64 => 8 | .Q128 => 16

/-- Execute a single ARM64 instruction via DeepMind's trusted `Arm64.decode` and `Arm64.execInstPure`,
    materializing updated registers (GPR + SIMD/FP `d0..d31`) and any written bytes back into O(1) flat state. -/
private def stepArmFast (regs : Array UInt64) (vregs : Array UInt64) (sp pc : UInt64)
    (pstate : PState) (mem : FastMem) (exclFails : List Bool := []) :
    Except String (Array UInt64 × Array UInt64 × UInt64 × UInt64 × PState × FastMem × List Bool) := do
  let word := BitVec.ofNat 32 (fmReadU32LE mem pc)
  let some inst := _root_.Arm64.decode word
    | throw s!"Arm64Sim: decode failed at pc=0x{String.ofList (Nat.toDigits 16 pc.toNat)} word=0x{String.ofList (Nat.toDigits 16 word.toNat)}"
  let rf : RegFile := { regs := fun idx => BitVec.ofNat 64 (regs.getD idx.toNat 0).toNat }
  let vf : VRegFile := { regs := fun idx => BitVec.ofNat 128 (vregs.getD idx.toNat 0).toNat }
  let armMem : _root_.AsmCore.Mem Unit :=
    _root_.AsmCore.Mem.ofFn
      (fun a => BitVec.ofNat 8 (mem.getD (UInt64.ofNat a.toNat) 0).toNat)
      (fun _ => some Perm.rw)
  let s0 : CpuState Unit Unit := {
    regs := rf
    vregs := vf
    sp := BitVec.ofNat 64 sp.toNat
    pc := BitVec.ofNat 64 pc.toNat
    pstate := pstate
    mem := armMem
    os := ()
    exclFails := exclFails
  }
  let s1 := _root_.Arm64.execInstPure inst s0
  if s1.status != .Running then
    throw s!"Arm64Sim: architectural fault at pc=0x{String.ofList (Nat.toDigits 16 pc.toNat)} ({repr inst}): {repr s1.status}"
  let mut newRegs : Array UInt64 := Array.mkEmpty 31
  for i in [0 : 31] do
    newRegs := newRegs.push (UInt64.ofNat (s1.regs.read (BitVec.ofNat 5 i)).toNat)
  let mut newVRegs : Array UInt64 := Array.mkEmpty 32
  for i in [0 : 32] do
    newVRegs := newVRegs.push (UInt64.ofNat ((s1.vregs.read (BitVec.ofNat 5 i)).truncate 64).toNat)
  let newSp := UInt64.ofNat s1.sp.toNat
  let newPc := UInt64.ofNat s1.pc.toNat
  -- Sync back only the exact bytes written by memory-modifying instructions (O(1)!)
  let mut newMem := mem
  let syncRange (m : FastMem) (ea : UInt64) (n : Nat) : FastMem := Id.run do
    let mut out := m
    for i in [0 : n] do
      let a := ea + UInt64.ofNat i
      out := out.insert a (UInt8.ofNat (s1.mem.read8 (BitVec.ofNat 64 a.toNat)).toNat)
    return out
  match inst with
  | .str sz _ addr =>
    newMem := syncRange newMem (evalAddrEA regs sp addr) (memWidthLen sz)
  | .stp w _ _ addr =>
    let n := if w == .W64 then 16 else 8
    newMem := syncRange newMem (evalAddrEA regs sp addr) n
  | .strSimd sz _ addr =>
    newMem := syncRange newMem (evalAddrEA regs sp addr) (simdMemWidthLen sz)
  | .stpSimd sz _ _ addr =>
    newMem := syncRange newMem (evalAddrEA regs sp addr) (2 * simdMemWidthLen sz)
  | .atomicRmw _ sz _ _ _ rn _ =>
    newMem := syncRange newMem (readRegFromArr regs sp rn) (memWidthLen sz)
  | .ldarStlr sz false rn _ =>
    newMem := syncRange newMem (readRegFromArr regs sp rn) (memWidthLen sz)
  | .stxr sz _ _ rn _ =>
    newMem := syncRange newMem (readRegFromArr regs sp rn) (memWidthLen sz)
  | _ => pure ()
  return (newRegs, newVRegs, newSp, newPc, s1.pstate, newMem, s1.exclFails)

-- Formal Lean heap helpers (exact lean.h 64-bit layout)
private def simAlloc (se : ArmSimEnv) (sz : Nat) : UInt64 × ArmSimEnv := Id.run do
  let alignedSz := ((max sz 16 + 15) / 16) * 16
  let ptr := se.heapPtr
  let mut m := se.mem
  for i in [0 : alignedSz] do m := m.insert (ptr + UInt64.ofNat i) 0
  return (ptr, { se with
    mem := m
    heapPtr := ptr + UInt64.ofNat alignedSz
    liveAllocs := se.liveAllocs + 1
    totalAllocs := se.totalAllocs + 1
  })

private def simFree (se : ArmSimEnv) (_ptr : UInt64) : ArmSimEnv :=
  { se with
    liveAllocs := if se.liveAllocs > 0 then se.liveAllocs - 1 else 0
    totalFrees := se.totalFrees + 1
  }

partial def simDecObj (se : ArmSimEnv) (obj : UInt64) : ArmSimEnv := Id.run do
  if (obj &&& 1) == 1 || obj == 0 then return se
  let rc32 := fmReadU32LE se.mem obj
  if rc32 == 0 then return se
  else if rc32 > 1 && rc32 < 0x80000000 then
    return { se with mem := fmWriteU32LE se.mem obj (UInt32.ofNat (rc32 - 1)) }
  else
    let tag := (se.mem.getD (obj + 7) 0).toNat
    let other := (se.mem.getD (obj + 6) 0).toNat
    let mut cur := se
    if tag <= 243 then
      for i in [0 : other] do
        cur := simDecObj cur (fmReadU64LE cur.mem (obj + 8 + UInt64.ofNat (8 * i)))
    else if tag == 245 then
      let nFixed := fmReadU16LE cur.mem (obj + 18)
      for i in [0 : nFixed] do
        cur := simDecObj cur (fmReadU64LE cur.mem (obj + 24 + UInt64.ofNat (8 * i)))
    else if tag == 246 then
      let sz := (fmReadU64LE cur.mem (obj + 8)).toNat
      for i in [0 : sz] do
        cur := simDecObj cur (fmReadU64LE cur.mem (obj + 24 + UInt64.ofNat (8 * i)))
    return simFree cur obj

private def simIncObj (se : ArmSimEnv) (obj : UInt64) : ArmSimEnv :=
  if (obj &&& 1) == 1 || obj == 0 then se
  else
    let rc32 := fmReadU32LE se.mem obj
    if rc32 == 0 then se
    else { se with mem := fmWriteU32LE se.mem obj (UInt32.ofNat (rc32 + 1)) }

private partial def simMarkPersistent (se : ArmSimEnv) (obj : UInt64) : ArmSimEnv := Id.run do
  if (obj &&& 1) == 1 || obj == 0 then return se
  let rc32 := fmReadU32LE se.mem obj
  if rc32 == 0 then return se
  let mut cur := { se with
    mem := fmWriteU32LE se.mem obj 0
    liveAllocs := if se.liveAllocs > 0 then se.liveAllocs - 1 else 0
  }
  let tag := (cur.mem.getD (obj + 7) 0).toNat
  let other := (cur.mem.getD (obj + 6) 0).toNat
  if tag <= 243 then
    for i in [0 : other] do
      cur := simMarkPersistent cur (fmReadU64LE cur.mem (obj + 8 + UInt64.ofNat (8 * i)))
  else if tag == 245 then
    let nFixed := fmReadU16LE cur.mem (obj + 18)
    for i in [0 : nFixed] do
      cur := simMarkPersistent cur (fmReadU64LE cur.mem (obj + 24 + UInt64.ofNat (8 * i)))
  else if tag == 246 then
    let sz := (fmReadU64LE cur.mem (obj + 8)).toNat
    for i in [0 : sz] do
      cur := simMarkPersistent cur (fmReadU64LE cur.mem (obj + 24 + UInt64.ofNat (8 * i)))
  return cur

private def simMkString (se : ArmSimEnv) (bytes : ByteArray) (charLen : Nat) : UInt64 × ArmSimEnv := Id.run do
  let sz := bytes.size + 1
  let (ptr, se1) := simAlloc se (32 + sz)
  let mut m := se1.mem
  m := fmWriteU32LE m ptr 1
  m := m.insert (ptr + 6) 0
  m := m.insert (ptr + 7) 249
  m := fmWriteU64LE m (ptr + 8) (UInt64.ofNat sz)
  m := fmWriteU64LE m (ptr + 16) (UInt64.ofNat sz)
  m := fmWriteU64LE m (ptr + 24) (UInt64.ofNat charLen)
  m := fmWriteBytes m (ptr + 32) bytes
  m := m.insert (ptr + 32 + UInt64.ofNat bytes.size) 0
  return (ptr, { se1 with mem := m })

mutual
partial def simApplyClosure (se : ArmSimEnv) (fObj : UInt64) (extraArgs : Array UInt64)
    (spBase : UInt64) (maxSteps : Nat) : Except String (UInt64 × ArmSimEnv × Nat) := do
  let funAddr := fmReadU64LE se.mem (fObj + 8)
  let arity := fmReadU16LE se.mem (fObj + 16)
  let nFixed := fmReadU16LE se.mem (fObj + 18)
  let mut allArgs : Array UInt64 := #[]
  let mut cur := se
  for i in [0 : nFixed] do
    let fx := fmReadU64LE cur.mem (fObj + 24 + UInt64.ofNat (8 * i))
    cur := simIncObj cur fx
    allArgs := allArgs.push fx
  for a in extraArgs do allArgs := allArgs.push a
  cur := simDecObj cur fObj
  if allArgs.size == arity then
    let (v, _, se', st') ← callAddrOnArm64 cur funAddr allArgs spBase maxSteps
    return (v, se', st')
  else if allArgs.size < arity then
    let (clo, se1) := simAlloc cur (24 + 8 * allArgs.size)
    let mut m := se1.mem
    m := fmWriteU32LE m clo 1
    m := m.insert (clo + 6) 0
    m := m.insert (clo + 7) 245
    m := fmWriteU64LE m (clo + 8) funAddr
    m := m.insert (clo + 16) (UInt8.ofNat (arity &&& 0xFF))
    m := m.insert (clo + 17) (UInt8.ofNat ((arity >>> 8) &&& 0xFF))
    m := m.insert (clo + 18) (UInt8.ofNat (allArgs.size &&& 0xFF))
    m := m.insert (clo + 19) (UInt8.ofNat ((allArgs.size >>> 8) &&& 0xFF))
    for i in [0 : allArgs.size] do
      m := fmWriteU64LE m (clo + 24 + UInt64.ofNat (8 * i)) allArgs[i]!
    return (clo, { se1 with mem := m }, 0)
  else
    let firstArgs := allArgs.extract 0 arity
    let remArgs := allArgs.extract arity allArgs.size
    let (resClo, _, se1, st1) ← callAddrOnArm64 cur funAddr firstArgs spBase maxSteps
    let (v, se2, st2) ← simApplyClosure se1 resClo remArgs spBase maxSteps
    return (v, se2, st1 + st2)

/-- Call an ARM64 entry address under AAPCS64 / Darwin ARM64 ABI on DeepMind's `Arm64.execInstPure`,
    verifying SP, `x18` (platform reg), and callee-saved `x19`..`x29` preservation on return. -/
partial def callAddrOnArm64 (se : ArmSimEnv) (entryAddr : UInt64) (args : Array UInt64)
    (spBase : UInt64 := 0x7FFF0000) (maxSteps : Nat := 200000) (fpArgs : Array UInt64 := #[]) :
    Except String (UInt64 × Array UInt64 × ArmSimEnv × Nat) := do
  let retAddr : UInt64 := 0x900000
  let stackArgCount := if args.size > 8 then args.size - 8 else 0
  let stackArgBytes := ((stackArgCount * 8 + 15) / 16) * 16
  let spAtCall := spBase - UInt64.ofNat stackArgBytes
  let mut curSe := se
  for i in [0 : stackArgCount] do
    curSe := { curSe with mem := fmWriteU64LE curSe.mem (spAtCall + UInt64.ofNat (8 * i)) args[8 + i]! }

  let mut initRegs : Array UInt64 := Array.replicate 31 0
  -- Seed caller-saved regs with non-zero sentinels (so secret wipe check is non-trivial!)
  for i in [8 : 18] do
    initRegs := initRegs.set! i (0xCAFE000000000000 + UInt64.ofNat i)
  -- Seed x18 (Apple/Android platform reg) and x19..x29 (callee-saved) with canary values
  for i in [18 : 30] do
    initRegs := initRegs.set! i (0xBEEF000000000000 + UInt64.ofNat i)
  -- Load x0..x7 args
  for i in [0 : min 8 args.size] do
    initRegs := initRegs.set! i args[i]!
  -- Link register x30 = sentinel retAddr
  initRegs := initRegs.set! 30 retAddr

  let mut initVRegs : Array UInt64 := Array.replicate 32 0
  for i in [8 : 16] do
    initVRegs := initVRegs.set! i (0xF00D000000000000 + UInt64.ofNat i)
  for i in [0 : min 8 fpArgs.size] do
    initVRegs := initVRegs.set! i fpArgs[i]!

  let mut regs := initRegs
  let mut vregs := initVRegs
  let mut sp := spAtCall
  let mut pc := entryAddr
  let mut pstate := PState.zero
  let mut steps : Nat := 0

  let getArg (r : Array UInt64) (curSp : UInt64) (m : FastMem) (idx : Nat) : UInt64 :=
    if idx < 8 then r.getD idx 0
    else fmReadU64LE m (curSp + UInt64.ofNat (8 * (idx - 8)))

  for _ in [0 : maxSteps] do
    if pc == retAddr then
      if sp != spAtCall then
        throw s!"ARM64 SP mismatch after ret (got 0x{String.ofList (Nat.toDigits 16 sp.toNat)}, expected 0x{String.ofList (Nat.toDigits 16 spAtCall.toNat)})"
      for i in [18 : 30] do
        if regs[i]! != initRegs[i]! then
          throw s!"ARM64 reserved/callee-saved register x{i} clobbered!"
      for i in [8 : 16] do
        if vregs[i]! != initVRegs[i]! then
          throw s!"ARM64 callee-saved FP register d{i} clobbered!"
      return (regs[0]!, regs.push vregs[0]!, curSe, steps)

    if let some rtName := curSe.rtStubByAddr[pc]? then
      let callerRet := regs[30]!
      let a0 := getArg regs sp curSe.mem 0
      let a1 := getArg regs sp curSe.mem 1
      let a2 := getArg regs sp curSe.mem 2
      let (retVal, nextSe, extraSteps) ←
        match rtName with
        | "lean_alloc_object" =>
          let (p, se') := simAlloc curSe a0.toNat
          pure (p, se', 0)
        | "lean_free_object" =>
          pure (0, simFree curSe a0, 0)
        | "lean_dec_ref_cold" =>
          pure (0, simDecObj curSe a0, 0)
        | "lean_mark_persistent" =>
          pure (0, simMarkPersistent curSe a0, 0)
        | "lean_initialize_runtime_module" | "lean_initialize" =>
          pure (0, curSe, 0)
        | "initialize_Init" =>
          let (p, se1) := simAlloc curSe 16
          let m := fmWriteU32LE se1.mem p 1
          let m := m.insert (p + 6) 1
          let m := m.insert (p + 7) 0
          let m := fmWriteU64LE m (p + 8) 1
          pure (p, { se1 with mem := m }, 0)
        | "lean_mk_string_unchecked" =>
          let mut bs : Array UInt8 := #[]
          for i in [0 : a1.toNat] do
            bs := bs.push (curSe.mem.getD (a0 + UInt64.ofNat i) 0)
          let (p, se') := simMkString curSe (ByteArray.mk bs) a2.toNat
          pure (p, se', 0)
        | "lean_string_append" =>
          let s1 := fmReadLeanString curSe.mem a0
          let s2 := fmReadLeanString curSe.mem a1
          let joined := s1 ++ s2
          let se1 := simDecObj curSe a0
          let (p, se2) := simMkString se1 joined.toUTF8 joined.length
          pure (p, se2, 0)
        | "lean_string_push" | "lean_string_push_cold" =>
          let s1 := fmReadLeanString curSe.mem a0
          let joined := s1.push (Char.ofNat a1.toNat)
          let se1 := simDecObj curSe a0
          let (p, se2) := simMkString se1 joined.toUTF8 joined.length
          pure (p, se2, 0)
        | "lean_string_eq_cold" =>
          let s1 := fmReadLeanString curSe.mem a0
          let s2 := fmReadLeanString curSe.mem a1
          pure (if s1 == s2 then 1 else 0, curSe, 0)
        | "lean_array_push" =>
          let sz := (fmReadU64LE curSe.mem (a0 + 8)).toNat
          let cap := (fmReadU64LE curSe.mem (a0 + 16)).toNat
          let rc := fmReadU32LE curSe.mem a0
          if rc == 1 && sz < cap then
            let mut m := curSe.mem
            m := fmWriteU64LE m (a0 + 24 + UInt64.ofNat (8 * sz)) a1
            m := fmWriteU64LE m (a0 + 8) (UInt64.ofNat (sz + 1))
            pure (a0, { curSe with mem := m }, 0)
          else
            let newCap := max (cap * 2) (sz + 4)
            let (newArr, se1) := simAlloc curSe (24 + 8 * newCap)
            let mut cur := se1
            let mut m := cur.mem
            m := fmWriteU32LE m newArr 1
            m := m.insert (newArr + 6) 0
            m := m.insert (newArr + 7) 246
            m := fmWriteU64LE m (newArr + 8) (UInt64.ofNat (sz + 1))
            m := fmWriteU64LE m (newArr + 16) (UInt64.ofNat newCap)
            cur := { cur with mem := m }
            for i in [0 : sz] do
              let elem := fmReadU64LE cur.mem (a0 + 24 + UInt64.ofNat (8 * i))
              if rc != 1 then cur := simIncObj cur elem
              cur := { cur with mem := fmWriteU64LE cur.mem (newArr + 24 + UInt64.ofNat (8 * i)) elem }
            cur := { cur with mem := fmWriteU64LE cur.mem (newArr + 24 + UInt64.ofNat (8 * sz)) a1 }
            if rc == 1 then cur := simFree cur a0 else cur := simDecObj cur a0
            pure (newArr, cur, 0)
        | "lean_copy_expand_array_nonlinear" | "lean_copy_expand_array" =>
          let sz := (fmReadU64LE curSe.mem (a0 + 8)).toNat
          let cap := (fmReadU64LE curSe.mem (a0 + 16)).toNat
          let newCap := if a1 != 0 then max (cap * 2) (sz + 4) else max cap sz
          let (newArr, se1) := simAlloc curSe (24 + 8 * newCap)
          let mut cur := se1
          let mut m := cur.mem
          m := fmWriteU32LE m newArr 1
          m := m.insert (newArr + 6) 0
          m := m.insert (newArr + 7) 246
          m := fmWriteU64LE m (newArr + 8) (UInt64.ofNat sz)
          m := fmWriteU64LE m (newArr + 16) (UInt64.ofNat newCap)
          cur := { cur with mem := m }
          for i in [0 : sz] do
            let elem := fmReadU64LE cur.mem (a0 + 24 + UInt64.ofNat (8 * i))
            cur := simIncObj cur elem
            cur := { cur with mem := fmWriteU64LE cur.mem (newArr + 24 + UInt64.ofNat (8 * i)) elem }
          cur := simDecObj cur a0
          pure (newArr, cur, 0)
        | "lean_copy_sarray_nonlinear" | "lean_copy_sarray" | "lean_byte_array_copy" =>
          let sz := (fmReadU64LE curSe.mem (a0 + 8)).toNat
          let esz := ((curSe.mem.getD (a0 + 6) 1).toNat) &&& 0x7F
          let cap := if rtName == "lean_byte_array_copy" then sz else max a1.toNat sz
          let (newArr, se1) := simAlloc curSe (24 + esz * cap)
          let mut m := se1.mem
          m := fmWriteU32LE m newArr 1
          m := m.insert (newArr + 6) (UInt8.ofNat esz)
          m := m.insert (newArr + 7) 248
          m := fmWriteU64LE m (newArr + 8) (UInt64.ofNat sz)
          m := fmWriteU64LE m (newArr + 16) (UInt64.ofNat cap)
          for i in [0 : sz * esz] do
            m := m.insert (newArr + 24 + UInt64.ofNat i) (curSe.mem.getD (a0 + 24 + UInt64.ofNat i) 0)
          let se2 := simDecObj { se1 with mem := m } a0
          pure (newArr, se2, 0)
        | "lean_byte_array_push" =>
          let sz := (fmReadU64LE curSe.mem (a0 + 8)).toNat
          let cap := (fmReadU64LE curSe.mem (a0 + 16)).toNat
          let rc := fmReadU32LE curSe.mem a0
          if rc == 1 && sz < cap then
            let mut m := curSe.mem
            m := m.insert (a0 + 24 + UInt64.ofNat sz) (UInt8.ofNat (a1.toNat &&& 0xFF))
            m := fmWriteU64LE m (a0 + 8) (UInt64.ofNat (sz + 1))
            pure (a0, { curSe with mem := m }, 0)
          else
            let newCap := max (cap * 2) (sz + 8)
            let (newArr, se1) := simAlloc curSe (24 + newCap)
            let mut m := se1.mem
            m := fmWriteU32LE m newArr 1
            m := m.insert (newArr + 6) 1
            m := m.insert (newArr + 7) 248
            m := fmWriteU64LE m (newArr + 8) (UInt64.ofNat (sz + 1))
            m := fmWriteU64LE m (newArr + 16) (UInt64.ofNat newCap)
            for i in [0 : sz] do
              m := m.insert (newArr + 24 + UInt64.ofNat i) (curSe.mem.getD (a0 + 24 + UInt64.ofNat i) 0)
            m := m.insert (newArr + 24 + UInt64.ofNat sz) (UInt8.ofNat (a1.toNat &&& 0xFF))
            let se2 := simDecObj { se1 with mem := m } a0
            pure (newArr, se2, 0)
        | "lean_alloc_sarray" =>
          -- `lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity)`
          let esz := a0.toNat
          let sz := a1.toNat
          let cap := max a2.toNat sz
          let (ptr, se1) := simAlloc curSe (24 + esz * cap)
          let mut m := se1.mem
          m := fmWriteU32LE m ptr 1
          m := m.insert (ptr + 6) (UInt8.ofNat esz)
          m := m.insert (ptr + 7) 248
          m := fmWriteU64LE m (ptr + 8) (UInt64.ofNat sz)
          m := fmWriteU64LE m (ptr + 16) (UInt64.ofNat cap)
          pure (ptr, { se1 with mem := m }, 0)
        | "lean_float_array_push" =>
          let sz := (fmReadU64LE curSe.mem (a0 + 8)).toNat
          let cap := (fmReadU64LE curSe.mem (a0 + 16)).toNat
          let rc := fmReadU32LE curSe.mem a0
          let dBits := vregs.getD 0 0
          if rc == 1 && sz < cap then
            let mut m := curSe.mem
            m := fmWriteU64LE m (a0 + 24 + UInt64.ofNat (8 * sz)) dBits
            m := fmWriteU64LE m (a0 + 8) (UInt64.ofNat (sz + 1))
            pure (a0, { curSe with mem := m }, 0)
          else
            let newCap := max (cap * 2) (sz + 8)
            let (newArr, se1) := simAlloc curSe (24 + 8 * newCap)
            let mut m := se1.mem
            m := fmWriteU32LE m newArr 1
            m := m.insert (newArr + 6) 8
            m := m.insert (newArr + 7) 248
            m := fmWriteU64LE m (newArr + 8) (UInt64.ofNat (sz + 1))
            m := fmWriteU64LE m (newArr + 16) (UInt64.ofNat newCap)
            for i in [0 : sz] do
              let v := fmReadU64LE curSe.mem (a0 + 24 + UInt64.ofNat (8 * i))
              m := fmWriteU64LE m (newArr + 24 + UInt64.ofNat (8 * i)) v
            m := fmWriteU64LE m (newArr + 24 + UInt64.ofNat (8 * sz)) dBits
            let se2 := simDecObj { se1 with mem := m } a0
            pure (newArr, se2, 0)
        | "lean_obj_once_cold" | "lean_uint64_once_cold" | "lean_usize_once_cold"
        | "lean_uint32_once_cold" | "lean_uint16_once_cold" | "lean_uint8_once_cold" =>
          let state := fmReadU32LE curSe.mem a1
          if state == 1 then
            pure (fmReadU64LE curSe.mem a0, curSe, 0)
          else
            let subSp := ((sp - 256) / 16) * 16
            let (v, _, se1, st1) ← callAddrOnArm64 curSe a2 #[] subSp maxSteps
            let mut se2 := { se1 with
              mem := fmWriteU32LE (fmWriteU64LE se1.mem a0 v) a1 1
            }
            if rtName == "lean_obj_once_cold" then
              se2 := simMarkPersistent se2 v
            pure (v, se2, st1)
        | "l_Float_ofScientific" =>
          -- `Float.ofScientific (m : Nat) (s : Bool) (e : Nat) : Float` (returns double in d0)
          let m := (a0 >>> 1).toNat
          let s := a1 != 0
          let e := (a2 >>> 1).toNat
          let fv := (Float.ofScientific m s e).toBits
          vregs := vregs.set! 0 fv
          pure (fv, curSe, 0)
        | "lean_float_once_cold" | "lean_float32_once_cold" =>
          let state := fmReadU32LE curSe.mem a1
          if state == 1 then
            let v := fmReadU64LE curSe.mem a0
            vregs := vregs.set! 0 v
            pure (v, curSe, 0)
          else
            let subSp := ((sp - 256) / 16) * 16
            let (_, rArr, se1, st1) ← callAddrOnArm64 curSe a2 #[] subSp maxSteps
            let fv := rArr.getD 31 0
            let se2 := { se1 with mem := fmWriteU32LE (fmWriteU64LE se1.mem a0 fv) a1 1 }
            vregs := vregs.set! 0 fv
            pure (fv, se2, st1)
        | s =>
          if s.startsWith "initialize_Init" || s.startsWith "runtime_initialize_Init" || s.startsWith "meta_initialize_Init" then
            let (p, se1) := simAlloc curSe 16
            let m := fmWriteU32LE se1.mem p 1
            let m := m.insert (p + 6) 1
            let m := m.insert (p + 7) 0
            let m := fmWriteU64LE m (p + 8) 1
            pure (p, { se1 with mem := m }, 0)
          else if s.startsWith "lean_apply_" then
            let suffix := s.drop 11
            let k := suffix.toNat?.getD 0
            if k == 0 then throw s!"unsupported closure apply stub: {s}"
            let mut extraArgs : Array UInt64 := #[]
            for i in [0 : k] do
              extraArgs := extraArgs.push (getArg regs sp curSe.mem (i + 1))
            let subSp := ((sp - 256) / 16) * 16
            simApplyClosure curSe a0 extraArgs subSp maxSteps
          else
            throw s!"unhandled external runtime call in Arm64Sim: {rtName}"
      curSe := nextSe
      steps := steps + 1 + extraSteps
      regs := regs.set! 0 retVal
      pc := callerRet
      continue

    let (regs', vregs', sp', pc', ps', mem', ef') ←
      stepArmFast regs vregs sp pc pstate curSe.mem curSe.exclFails
    regs := regs'
    vregs := vregs'
    sp := sp'
    pc := pc'
    pstate := ps'
    curSe := { curSe with mem := mem', exclFails := ef' }
    steps := steps + 1

  throw s!"Arm64Sim: exceeded maxSteps ({maxSteps})"
end

/-- Call a named symbol inside a linked `ArmSimEnv` on DeepMind's formal ARM64 evaluator. -/
def callSymOnArm64 (se : ArmSimEnv) (sym : String) (args : Array UInt64)
    (maxSteps : Nat := 200000) : Except String (UInt64 × Array UInt64 × ArmSimEnv × Nat) := do
  let some addr := se.symAddrs[sym]?
    | throw s!"symbol not found in ArmSimEnv: {sym}"
  callAddrOnArm64 se addr args 0x7FFF0000 maxSteps

/-- Call a named symbol with separate integer (`intArgs` in `x0..x7`) and FP (`fpArgs` in `d0..d7`)
    arguments, returning `(x0, d0, se', steps)`. -/
def callSymOnArm64Fp (se : ArmSimEnv) (sym : String) (intArgs fpArgs : Array UInt64)
    (maxSteps : Nat := 200000) : Except String (UInt64 × UInt64 × ArmSimEnv × Nat) := do
  let some addr := se.symAddrs[sym]?
    | throw s!"symbol not found in ArmSimEnv: {sym}"
  let (x0, rArr, se', st) ← callAddrOnArm64 se addr intArgs 0x7FFF0000 maxSteps fpArgs
  return (x0, rArr.getD 31 0, se', st)

end LeanSilicon.Verify.Arm64Sim
