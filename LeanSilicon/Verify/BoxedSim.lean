/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import X86
import LeanSilicon.LowIR.AST
import LeanSilicon.Target.X86.ABI
import LeanSilicon.Target.X86.Emit
import LeanSilicon.Verify.X86Sim

/-!
  AGPL-3.0-or-later linked multi-function + Lean 4 heap runtime simulator over Anthropic Rattle's
  formal `X86` model (`X86.decode targetDialect` + `X86.Instr.dispatch`).
  Uses an O(1) `HashMap`-backed 64-bit address space so complex boxed Lean programs (recursive
  ADTs, closures, FBIP `reset`/`reuse`, `Array`, `String`, `ByteArray`, closed terms) execute
  in milliseconds directly on Rattle's x86-64 semantics.
-/

namespace LeanSilicon.Verify.BoxedSim

open _root_.X86
open LeanSilicon.LowIR
open LeanSilicon.Target.X86_64
open LeanSilicon.Verify.X86Sim

abbrev FastMem := Std.HashMap UInt64 UInt8

def fmGet (m : FastMem) (addr : UInt64) : BitVec 8 :=
  BitVec.ofNat 8 (m.getD addr 0).toNat

def fmSet (m : FastMem) (addr : UInt64) (b : UInt8) : FastMem :=
  m.insert addr b

def fmWriteBytes (m : FastMem) (base : UInt64) (bs : ByteArray) : FastMem := Id.run do
  let mut cur := m
  for h : i in 0...bs.size do
    cur := cur.insert (base + UInt64.ofNat i) bs[i]
  return cur

def fmWriteU32LE (m : FastMem) (addr : UInt64) (v : UInt32) : FastMem := Id.run do
  let mut cur := m
  let n := v.toNat
  for i in [0:4] do
    cur := cur.insert (addr + UInt64.ofNat i) (UInt8.ofNat ((n >>> (8 * i)) &&& 0xFF))
  return cur

def fmWriteU64LE (m : FastMem) (addr : UInt64) (v : UInt64) : FastMem := Id.run do
  let mut cur := m
  let n := v.toNat
  for i in [0:8] do
    cur := cur.insert (addr + UInt64.ofNat i) (UInt8.ofNat ((n >>> (8 * i)) &&& 0xFF))
  return cur

def fmReadU16LE (m : FastMem) (addr : UInt64) : Nat :=
  (m.getD addr 0).toNat ||| ((m.getD (addr + 1) 0).toNat <<< 8)

def fmReadU32LE (m : FastMem) (addr : UInt64) : Nat :=
  (m.getD addr 0).toNat |||
  ((m.getD (addr + 1) 0).toNat <<< 8) |||
  ((m.getD (addr + 2) 0).toNat <<< 16) |||
  ((m.getD (addr + 3) 0).toNat <<< 24)

def fmReadU64LE (m : FastMem) (addr : UInt64) : UInt64 := Id.run do
  let mut v : Nat := 0
  for i in [0:8] do
    v := v ||| ((m.getD (addr + UInt64.ofNat i) 0).toNat <<< (8 * i))
  return UInt64.ofNat v

def fmReadCString (m : FastMem) (addr : UInt64) (maxLen : Nat := 4096) : String := Id.run do
  let mut bs : Array UInt8 := #[]
  for i in [0 : maxLen] do
    let b := m.getD (addr + UInt64.ofNat i) 0
    if b == 0 then break
    bs := bs.push b
  return String.fromUTF8! (ByteArray.mk bs)

def fmReadLeanString (m : FastMem) (obj : UInt64) : String := Id.run do
  let sz := (fmReadU64LE m (obj + 8)).toNat
  let byteLen := if sz > 0 then sz - 1 else 0
  let mut bs : Array UInt8 := #[]
  for i in [0 : byteLen] do
    bs := bs.push (m.getD (obj + 32 + UInt64.ofNat i) 0)
  return String.fromUTF8! (ByteArray.mk bs)

private def decodeAtFast (m : FastMem) (rip : BitVec 64) : Option (_root_.X86.Instr × Nat) :=
  let rec go (fuel : Nat) (p : Decode.Parser _root_.X86.Instr) (consumed : Nat) :
      Option (_root_.X86.Instr × Nat) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match p with
      | .ret i => some (i, consumed)
      | .next k =>
        let b := fmGet m (UInt64.ofNat (rip.toNat + consumed))
        go fuel' (k b) (consumed + 1)
      | _ => none
  go 32 (_root_.X86.decode targetDialect) 0

private def runProgFast : Prog Regs → FastMem → Option (Regs × FastMem)
  | .ret r, m => some (r, m)
  | .exit _, _ => none
  | .ask q k, m =>
    match q with
    | .any _ => runProgFast (k 0) m
    | .choice _ => runProgFast (k false) m
    | .translate la _ => runProgFast (k (.ok la.toNat)) m
    | .translatePhysical a _ => runProgFast (k (.ok a)) m
    | .fetch loc =>
      let bs := loc.map fun a => fmGet m (UInt64.ofNat a)
      runProgFast (k (some bs)) m
    | .load loc =>
      let bs := loc.map fun a => fmGet m (UInt64.ofNat a)
      let val : loc.Value := Bits.ofBytes (8 * loc.length) bs
      runProgFast (k val) m
    | .store _ bytes =>
      let m' := bytes.foldl (fun acc (a, b) => acc.insert (UInt64.ofNat a) (UInt8.ofNat b.toNat)) m
      runProgFast (k ()) m'
    | .fence _ | .changeTlb _ => runProgFast (k ()) m
    | _ => none

private def stepFast (r : Regs) (m : FastMem) : Option (Regs × FastMem) := do
  let (i, len) ← decodeAtFast m r.rip
  runProgFast ((_root_.X86.Instr.dispatch i).run targetCpu { r with rip := r.rip + BitVec.ofNat 64 len }) m

/-- Linked in-memory image of a compiled `LowIR.Module` with formal Lean heap runtime state. -/
structure SimEnv where
  mem : FastMem
  symAddrs : Std.HashMap String UInt64
  rtStubByAddr : Std.HashMap UInt64 String
  heapPtr : UInt64 := 0x1000000
  liveAllocs : Nat := 0
  totalAllocs : Nat := 0
  totalFrees : Nat := 0
  lastXmm0 : UInt64 := 0
  deriving Inhabited

private def alignU64 (v a : UInt64) : UInt64 :=
  if a <= 1 then v else ((v + a - 1) / a) * a

/-- Link `globals` and `funcs` into a flat 64-bit address space with resolved PC32/PLT32/64 relocs
    and synthetic sentinel addresses for external Lean runtime hooks. -/
def linkForSim (globals : Array GlobalDef) (funcs : Array EmittedFunc) : Except String SimEnv := do
  let mut mem : FastMem := {}
  let mut symAddrs : Std.HashMap String UInt64 := {}
  let mut rtStubByAddr : Std.HashMap UInt64 String := {}
  let mut textCursor : UInt64 := 0x400000
  let mut dataCursor : UInt64 := 0x600000
  let mut stubCursor : UInt64 := 0x800000

  -- 1. Place all globals (.bss, .rodata, .data)
  let mut globalLayouts : Array (GlobalDef × UInt64) := #[]
  for g in globals do
    let a := UInt64.ofNat (max g.align 8)
    dataCursor := alignU64 dataCursor a
    let addr := dataCursor
    symAddrs := symAddrs.insert g.name addr
    if !g.init.isEmpty then
      mem := fmWriteBytes mem addr g.init
    let sz := max g.sizeBytes g.init.size
    dataCursor := dataCursor + UInt64.ofNat (max sz 8)
    globalLayouts := globalLayouts.push (g, addr)

  -- 2. Place interned function `.rodata` string literals
  for f in funcs do
    for (sSym, text) in f.roStrings do
      if !symAddrs.contains sSym then
        dataCursor := alignU64 dataCursor 8
        let addr := dataCursor
        symAddrs := symAddrs.insert sSym addr
        let utf8 := text.toUTF8
        mem := fmWriteBytes mem addr utf8
        mem := mem.insert (addr + UInt64.ofNat utf8.size) 0
        dataCursor := dataCursor + UInt64.ofNat (utf8.size + 1)

  -- 3. Place all function `.text`
  let mut funcLayouts : Array (EmittedFunc × UInt64) := #[]
  for f in funcs do
    textCursor := alignU64 textCursor 16
    let addr := textCursor
    symAddrs := symAddrs.insert f.symbol addr
    mem := fmWriteBytes mem addr f.code
    textCursor := textCursor + UInt64.ofNat f.code.size
    funcLayouts := funcLayouts.push (f, addr)

  -- Helper: get symbol address, allocating an external runtime stub sentinel if undefined
  let ensureSym (sym : String) (sAddrs : Std.HashMap String UInt64)
      (rStubs : Std.HashMap UInt64 String) (sCur : UInt64) :
      UInt64 × Std.HashMap String UInt64 × Std.HashMap UInt64 String × UInt64 :=
    match sAddrs[sym]? with
    | some a => (a, sAddrs, rStubs, sCur)
    | none =>
      let a := sCur
      (a, sAddrs.insert sym a, rStubs.insert a sym, sCur + 16)

  -- 4. Apply `.rela.data` (`R_X86_64_64`) relocations
  for (g, gAddr) in globalLayouts do
    for dr in g.relocs do
      let (tAddr, s', r', sc') := ensureSym dr.symbol symAddrs rtStubByAddr stubCursor
      symAddrs := s'; rtStubByAddr := r'; stubCursor := sc'
      let val := UInt64.ofNat ((Int.ofNat tAddr.toNat + dr.addend).toNat)
      mem := fmWriteU64LE mem (gAddr + UInt64.ofNat dr.offset) val

  -- 5. Apply `.rela.text` (`R_X86_64_PC32` / `R_X86_64_PLT32`) relocations
  for (f, fAddr) in funcLayouts do
    for rel in f.relocs do
      let (tAddr, s', r', sc') := ensureSym rel.symbol symAddrs rtStubByAddr stubCursor
      symAddrs := s'; rtStubByAddr := r'; stubCursor := sc'
      let patchLoc := fAddr + UInt64.ofNat rel.offset
      let diff : Int := Int.ofNat tAddr.toNat + rel.addend - Int.ofNat patchLoc.toNat
      let disp32 := UInt32.ofNat (BitVec.ofInt 32 diff).toNat
      mem := fmWriteU32LE mem patchLoc disp32

  return { mem, symAddrs, rtStubByAddr }

private def simAlloc (se : SimEnv) (sz : Nat) : UInt64 × SimEnv := Id.run do
  let alignedSz := ((max sz 16 + 15) / 16) * 16
  let ptr := se.heapPtr
  let mut m := se.mem
  -- Zero-initialize newly allocated block for determinism
  for i in [0 : alignedSz] do
    m := m.insert (ptr + UInt64.ofNat i) 0
  return (ptr, { se with
    mem := m
    heapPtr := ptr + UInt64.ofNat alignedSz
    liveAllocs := se.liveAllocs + 1
    totalAllocs := se.totalAllocs + 1
  })

private def simFree (se : SimEnv) (_ptr : UInt64) : SimEnv :=
  { se with
    liveAllocs := if se.liveAllocs > 0 then se.liveAllocs - 1 else 0
    totalFrees := se.totalFrees + 1
  }

/-- Recursively decrement a Lean heap object in `SimEnv` (exact `lean_dec_ref_cold` semantics). -/
partial def simDecObj (se : SimEnv) (obj : UInt64) : SimEnv := Id.run do
  if (obj &&& 1) == 1 || obj == 0 then return se
  let rc32 := fmReadU32LE se.mem obj
  if rc32 == 0 then return se -- persistent / stack-local
  else if rc32 > 1 && rc32 < 0x80000000 then
    return { se with mem := fmWriteU32LE se.mem obj (UInt32.ofNat (rc32 - 1)) }
  else
    -- rc == 1 -> release child object pointers & free
    let tag := (se.mem.getD (obj + 7) 0).toNat
    let other := (se.mem.getD (obj + 6) 0).toNat
    let mut cur := se
    if tag <= 243 then
      -- Constructor: `other` object pointers starting at +8
      for i in [0 : other] do
        let child := fmReadU64LE cur.mem (obj + 8 + UInt64.ofNat (8 * i))
        cur := simDecObj cur child
    else if tag == 245 then
      -- Closure: `m_num_fixed` object pointers starting at +24
      let nFixed := fmReadU16LE cur.mem (obj + 18)
      for i in [0 : nFixed] do
        let child := fmReadU64LE cur.mem (obj + 24 + UInt64.ofNat (8 * i))
        cur := simDecObj cur child
    else if tag == 246 then
      -- Array: `m_size` object pointers starting at +24
      let sz := (fmReadU64LE cur.mem (obj + 8)).toNat
      for i in [0 : sz] do
        let child := fmReadU64LE cur.mem (obj + 24 + UInt64.ofNat (8 * i))
        cur := simDecObj cur child
    return simFree cur obj

private def simIncObj (se : SimEnv) (obj : UInt64) : SimEnv :=
  if (obj &&& 1) == 1 || obj == 0 then se
  else
    let rc32 := fmReadU32LE se.mem obj
    if rc32 == 0 then se
    else { se with mem := fmWriteU32LE se.mem obj (UInt32.ofNat (rc32 + 1)) }

private partial def simMarkPersistent (se : SimEnv) (obj : UInt64) : SimEnv := Id.run do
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

private def simMkString (se : SimEnv) (bytes : ByteArray) (charLen : Nat) : UInt64 × SimEnv := Id.run do
  let sz := bytes.size + 1
  let (ptr, se1) := simAlloc se (32 + sz)
  let mut m := se1.mem
  m := fmWriteU32LE m ptr 1 -- m_rc = 1
  m := m.insert (ptr + 6) 0 -- m_other = 0
  m := m.insert (ptr + 7) 249 -- LeanString
  m := fmWriteU64LE m (ptr + 8) (UInt64.ofNat sz)
  m := fmWriteU64LE m (ptr + 16) (UInt64.ofNat sz)
  m := fmWriteU64LE m (ptr + 24) (UInt64.ofNat charLen)
  m := fmWriteBytes m (ptr + 32) bytes
  m := m.insert (ptr + 32 + UInt64.ofNat bytes.size) 0
  return (ptr, { se1 with mem := m })

mutual
/-- Apply a Lean closure object `fObj` to `extraArgs`, handling partial, exact, and over-application. -/
partial def simApplyClosure (se : SimEnv) (fObj : UInt64) (extraArgs : Array UInt64)
    (rspBase : UInt64) (maxSteps : Nat) : Except String (UInt64 × SimEnv × Nat) := do
  let funAddr := fmReadU64LE se.mem (fObj + 8)
  let arity := fmReadU16LE se.mem (fObj + 16)
  let nFixed := fmReadU16LE se.mem (fObj + 18)
  let mut allArgs : Array UInt64 := #[]
  let mut cur := se
  for i in [0 : nFixed] do
    let fx := fmReadU64LE cur.mem (fObj + 24 + UInt64.ofNat (8 * i))
    cur := simIncObj cur fx
    allArgs := allArgs.push fx
  for a in extraArgs do
    allArgs := allArgs.push a
  cur := simDecObj cur fObj
  if allArgs.size == arity then
    callAddrOnX86 cur funAddr allArgs rspBase maxSteps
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
    for h : i in 0...allArgs.size do
      m := fmWriteU64LE m (clo + 24 + UInt64.ofNat (8 * i)) allArgs[i]
    return (clo, { se1 with mem := m }, 0)
  else
    let firstArgs := allArgs.extract 0 arity
    let remArgs := allArgs.extract arity allArgs.size
    let (resClo, se1, st1) ← callAddrOnX86 cur funAddr firstArgs rspBase maxSteps
    let (v, se2, st2) ← simApplyClosure se1 resClo remArgs rspBase maxSteps
    return (v, se2, st1 + st2)

/-- Call an arbitrary x86-64 address `entryAddr` in `SimEnv` under SysV AMD64 ABI, servicing
    re-entrant `lean_*` runtime calls (including closures `lean_apply_*` and `lean_obj_once_cold`). -/
partial def callAddrOnX86 (se : SimEnv) (entryAddr : UInt64) (args : Array UInt64)
    (rspBase : UInt64 := 0x7FFF0000) (maxSteps : Nat := 100000) :
    Except String (UInt64 × SimEnv × Nat) := do
  let retAddr : UInt64 := 0x900000
  let stackArgCount := if args.size > 6 then args.size - 6 else 0
  let pad := if stackArgCount % 2 == 1 then 8 else 0
  let rspAtCall := rspBase - UInt64.ofNat (8 + 8 * stackArgCount + pad)
  let mut curSe := se
  curSe := { curSe with mem := fmWriteU64LE curSe.mem rspAtCall retAddr }
  for i in [0 : stackArgCount] do
    curSe := { curSe with mem := fmWriteU64LE curSe.mem (rspAtCall + UInt64.ofNat (8 * (i + 1))) args[6 + i]! }

  let gprInit : Gpr → Bits 64 := fun g =>
    match g with
    | .rsp => BitVec.ofNat 64 rspAtCall.toNat
    | .rbp => 0x7FFF8888#64
    | .rbx => 0x1111222233334444#64
    | .r12 => 0x5555666677778888#64
    | .r13 => 0x9999AAAABBBBCCCC#64
    | .r14 => 0xDDDDEEEEFFFF0001#64
    | .r15 => 0x123456789ABCDEF0#64
    | .rdi => BitVec.ofNat 64 (args.getD 0 0).toNat
    | .rsi => BitVec.ofNat 64 (args.getD 1 0).toNat
    | .rdx => BitVec.ofNat 64 (args.getD 2 0).toNat
    | .rcx => BitVec.ofNat 64 (args.getD 3 0).toNat
    | .r8  => BitVec.ofNat 64 (args.getD 4 0).toNat
    | .r9  => BitVec.ofNat 64 (args.getD 5 0).toNat
    | _ => 0#64

  let base := makeBareRegs gprInit (BitVec.ofNat 64 entryAddr.toNat)
  let mut regs : Regs := {
    base with
    cr4 := { base.cr4 with osfxsr := true, osxmmexcpt := true }
  }
  let mut steps : Nat := 0

  let getArg (r : Regs) (m : FastMem) (idx : Nat) : UInt64 :=
    match idx with
    | 0 => UInt64.ofNat (r.gpr.get .rdi).toNat
    | 1 => UInt64.ofNat (r.gpr.get .rsi).toNat
    | 2 => UInt64.ofNat (r.gpr.get .rdx).toNat
    | 3 => UInt64.ofNat (r.gpr.get .rcx).toNat
    | 4 => UInt64.ofNat (r.gpr.get .r8).toNat
    | 5 => UInt64.ofNat (r.gpr.get .r9).toNat
    | k =>
      let rsp := UInt64.ofNat (r.gpr.get .rsp).toNat
      fmReadU64LE m (rsp + UInt64.ofNat (8 * (k - 5)))

  for _ in [0 : maxSteps] do
    let ripU64 := UInt64.ofNat regs.rip.toNat
    if ripU64 == retAddr then
      let expectedRsp := BitVec.ofNat 64 (rspAtCall + 8).toNat
      if regs.gpr.get .rsp != expectedRsp then
        throw s!"rsp mismatch after ret (got {regs.gpr.get .rsp}, expected {expectedRsp})"
      for csr in #[Gpr.rbp, .rbx, .r12, .r13, .r14, .r15] do
        if regs.gpr.get csr != gprInit csr then
          throw s!"callee-saved register clobbered!"
      let xmm0Bits := UInt64.ofNat ((regs.vec.get 0#5).truncate 64).toNat
      return (UInt64.ofNat (regs.gpr.get .rax).toNat, { curSe with lastXmm0 := xmm0Bits }, steps)

    -- Check if RIP entered an external Lean runtime stub
    if let some rtName := curSe.rtStubByAddr[ripU64]? then
      let rspNow := UInt64.ofNat (regs.gpr.get .rsp).toNat
      let callerRet := fmReadU64LE curSe.mem rspNow
      let a0 := getArg regs curSe.mem 0
      let a1 := getArg regs curSe.mem 1
      let a2 := getArg regs curSe.mem 2
      let mut fpRetBits? : Option UInt64 := none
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
          let m := fmSet m (p + 6) 1
          let m := fmSet m (p + 7) 0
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
          let ch := Char.ofNat a1.toNat
          let joined := s1.push ch
          let se1 := simDecObj curSe a0
          let (p, se2) := simMkString se1 joined.toUTF8 joined.length
          pure (p, se2, 0)
        | "lean_mk_array" =>
          let n := (a0 >>> 1).toNat
          let (arr, se1) := simAlloc curSe (24 + 8 * n)
          let mut cur := se1
          let mut m := cur.mem
          m := fmWriteU32LE m arr 1
          m := m.insert (arr + 6) 0
          m := m.insert (arr + 7) 246
          m := fmWriteU64LE m (arr + 8) (UInt64.ofNat n)
          m := fmWriteU64LE m (arr + 16) (UInt64.ofNat n)
          cur := { cur with mem := m }
          if n == 0 then
            cur := simDecObj cur a1
          else
            for i in [0 : n] do
              if i > 0 then cur := simIncObj cur a1
              cur := { cur with mem := fmWriteU64LE cur.mem (arr + 24 + UInt64.ofNat (8 * i)) a1 }
          pure (arr, cur, 0)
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
            if rc == 1 then
              cur := simFree cur a0
            else
              cur := simDecObj cur a0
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
        | "l_Float_ofScientific" =>
          let m := (a0 >>> 1).toNat
          let s := a1 != 0
          let e := (a2 >>> 1).toNat
          let fv := (Float.ofScientific m s e).toBits
          fpRetBits? := some fv
          pure (fv, curSe, 0)
        | "lean_obj_once_cold" | "lean_uint64_once_cold" | "lean_usize_once_cold"
        | "lean_uint32_once_cold" | "lean_uint16_once_cold" | "lean_uint8_once_cold" =>
          let state := fmReadU32LE curSe.mem a1
          if state == 1 then
            pure (fmReadU64LE curSe.mem a0, curSe, 0)
          else
            let subRsp := ((rspNow - 256) / 16) * 16
            let (v, se1, st1) ← callAddrOnX86 curSe a2 #[] subRsp maxSteps
            let mut se2 := { se1 with
              mem := fmWriteU32LE (fmWriteU64LE se1.mem a0 v) a1 1
            }
            if rtName == "lean_obj_once_cold" then
              se2 := simMarkPersistent se2 v
            pure (v, se2, st1)
        | "lean_float_once_cold" | "lean_float32_once_cold" =>
          let state := fmReadU32LE curSe.mem a1
          if state == 1 then
            let fv := fmReadU64LE curSe.mem a0
            fpRetBits? := some fv
            pure (fv, curSe, 0)
          else
            -- Execute 0-arg _init_* at `a2` to capture its xmm0 return value
            let subRsp := ((rspNow - 256) / 16) * 16
            let (_, se1, st1) ← callAddrOnX86 curSe a2 #[] subRsp maxSteps
            -- Wait: callAddrOnX86 creates its own `regs`, so read from a small helper or store in se1?
            -- Let's inspect below!
            let fv := se1.lastXmm0
            let se2 := { se1 with mem := fmWriteU32LE (fmWriteU64LE se1.mem a0 fv) a1 1 }
            fpRetBits? := some fv
            pure (fv, se2, st1)
        | s =>
          if s.startsWith "initialize_Init" || s.startsWith "runtime_initialize_Init" || s.startsWith "meta_initialize_Init" then
            let (p, se1) := simAlloc curSe 16
            let m := fmWriteU32LE se1.mem p 1
            let m := fmSet m (p + 6) 1
            let m := fmSet m (p + 7) 0
            let m := fmWriteU64LE m (p + 8) 1
            pure (p, { se1 with mem := m }, 0)
          else if s.startsWith "lean_apply_" then
            let suffix := s.drop 11
            let k := suffix.toNat?.getD 0
            if k == 0 then throw s!"unsupported closure apply stub: {s}"
            let mut extraArgs : Array UInt64 := #[]
            for i in [0 : k] do
              extraArgs := extraArgs.push (getArg regs curSe.mem (i + 1))
            let subRsp := ((rspNow - 256) / 16) * 16
            simApplyClosure curSe a0 extraArgs subRsp maxSteps
          else
            throw s!"unhandled external runtime call in BoxedSim: {rtName}"
      curSe := nextSe
      steps := steps + 1 + extraSteps
      -- Return from stub: rax := retVal, xmm0 := fpRetBits? (if FP), rsp += 8, rip := callerRet
      let nextVec := match fpRetBits? with
        | some fv => regs.vec.set 0#5 (BitVec.ofNat 512 fv.toNat)
        | none => regs.vec
      regs := { regs with
        gpr := (regs.gpr.set .rax (BitVec.ofNat 64 retVal.toNat)).set .rsp (BitVec.ofNat 64 (rspNow + 8).toNat)
        vec := nextVec
        rip := BitVec.ofNat 64 callerRet.toNat
      }
      continue

    match stepFast regs curSe.mem with
    | some (r', m') =>
      regs := r'
      curSe := { curSe with mem := m' }
      steps := steps + 1
    | none =>
      throw s!"BoxedSim: X86 step stuck at rip={regs.rip} after {steps} steps"
  throw s!"BoxedSim: exceeded maxSteps ({maxSteps})"
end

/-- Call a named symbol inside a linked `SimEnv` on Rattle's `X86` model. -/
def callSymOnX86 (se : SimEnv) (sym : String) (args : Array UInt64)
    (maxSteps : Nat := 100000) : Except String (UInt64 × SimEnv × Nat) := do
  let some addr := se.symAddrs[sym]?
    | throw s!"symbol not found in SimEnv: {sym}"
  callAddrOnX86 se addr args 0x7FFF0000 maxSteps

end LeanSilicon.Verify.BoxedSim
