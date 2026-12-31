/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Std.Data.HashMap
import X86
import LeanSilicon.LowIR.AST
import LeanSilicon.LowIR.Opt
import LeanSilicon.RegAlloc.LinearScan
import LeanSilicon.Target.X86.ABI

namespace LeanSilicon.Target.X86_64

open _root_.X86.Insn
open LeanSilicon.LowIR
open LeanSilicon.RegAlloc

private abbrev X86Gpr := _root_.X86.Gpr
private abbrev X86VReg := _root_.X86.VReg
private abbrev X86Instr := _root_.X86.Instr
private abbrev X86Bits := _root_.X86.Bits

/-- Machine-level items emitted by `lowerFunc`, prior to label relaxation and `X86.encode`. -/
inductive MItem where
  | instr (i : _root_.X86.Instr)
  | label (id : Nat)
  | jmpLabel (target : Nat)
  | jccLabel (cond : Cond) (target : Nat)
  | callSym (sym : String)
  | leaSym (dst : X86Gpr) (sym : String)

structure LoweredFunc where
  name : String
  symbol : String
  exported : Bool
  secret : Bool
  items : Array MItem
  /-- Interned NUL-terminated `.rodata` string literals `(symName, text)` referenced by `items`. -/
  roStrings : Array (String × String)

private def i64OfInt (n : Int) : X86Bits 64 :=
  BitVec.ofInt 64 n

private def defaultSegOf (base : X86Gpr) : _root_.X86.Seg :=
  if base == .rbp || base == .rsp then .ss else .ds

private def memBaseDisp (base : X86Gpr) (disp : Int) : Address :=
  { seg := defaultSegOf base, origin := .regs (some base) none, disp := i64OfInt disp, addressSize := .b64 }

private def movRR64 (dst src : X86Gpr) : X86Instr :=
  .move (.mov .b64 (.reg (.low dst) (.reg (.low src))))

private def movRR32 (dst src : X86Gpr) : X86Instr :=
  .move (.mov .b32 (.reg (.low dst) (.reg (.low src))))

private def xorRR64 (dst src : X86Gpr) : X86Instr :=
  .arithmetic (.alu .xor .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set)

private def aluRR64 (op : AluOp) (dst src : X86Gpr) : X86Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set)

private def aluRI64 (op : AluOp) (dst : X86Gpr) (imm : Int) : X86Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.imm (i64OfInt imm)))) .set)

private def movRI64 (dst : X86Gpr) (val : UInt64) : Array MItem :=
  if val == 0 then
    #[.instr (xorRR64 dst dst)]
  else if val.toNat < 0x100000000 then
    -- 32-bit mov immediate zero-extends to full 64-bit GPR (5–6 bytes)
    #[.instr (.move (.mov .b32 (.reg (.low dst) (.imm (BitVec.ofNat 32 val.toNat)))))]
  else
    #[.instr (.move (.mov .b64 (.reg (.low dst) (.imm (BitVec.ofNat 64 val.toNat)))))]

private def loadMem (w : Width) (dst base : X86Gpr) (disp : Int) : X86Instr :=
  let addr := memBaseDisp base disp
  match w with
  | .w8  => .move (.extend .unsigned .b64 dst .b8 (.mem addr))
  | .w16 => .move (.extend .unsigned .b64 dst .b16 (.mem addr))
  | .w32 | .f32 => .move (.mov .b32 (.reg (.low dst) (.mem addr)))
  | .w64 | .f64 => .move (.mov .b64 (.reg (.low dst) (.mem addr)))

private def storeMem (w : Width) (base : X86Gpr) (disp : Int) (src : X86Gpr) : X86Instr :=
  let addr := memBaseDisp base disp
  match w with
  | .w8  => .move (.mov .b8 (.mem addr (.reg (.low src))))
  | .w16 => .move (.mov .b16 (.mem addr (.reg (.low src))))
  | .w32 | .f32 => .move (.mov .b32 (.mem addr (.reg (.low src))))
  | .w64 | .f64 => .move (.mov .b64 (.mem addr (.reg (.low src))))

private def movXmmRR (dst src : X86VReg) : X86Instr :=
  .simdMove (.movScalar .b64 (.legacy dst src))

private def loadXmm (isF32 : Bool) (dst : X86VReg) (base : X86Gpr) (disp : Int) : X86Instr :=
  let lane : _root_.X86.Size16Up := if isF32 then .b32 else .b64
  .simdMove (.movScalarLoad lane .legacy dst (memBaseDisp base disp))

private def storeXmm (isF32 : Bool) (base : X86Gpr) (disp : Int) (src : X86VReg) : X86Instr :=
  let lane : _root_.X86.Size16Up := if isF32 then .b32 else .b64
  .simdMove (.movScalarStore lane .legacy (memBaseDisp base disp) src)

private def movGprToXmm (is32 : Bool) (dst : X86VReg) (src : X86Gpr) : X86Instr :=
  .simdMove (.movFromInt .legacy (if is32 then .b32 else .b64) dst (.reg src))

private def movXmmToGpr (is32 : Bool) (dst : X86Gpr) (src : X86VReg) : X86Instr :=
  .simdMove (.movToInt .legacy (if is32 then .b32 else .b64) (.reg dst) src)

private def push64 (r : X86Gpr) : X86Instr :=
  .stack (.push .b64 (.reg (.low r)))

private def pop64 (r : X86Gpr) : X86Instr :=
  .stack (.pop .b64 (.reg (.low r)))

private def cmpCond : BinOp → Option Cond
  | .eq  => some .equal
  | .ne  => some .notEqual
  | .ult => some .below
  | .ule => some .belowOrEqual
  | .ugt => some .above
  | .uge => some .aboveOrEqual
  | .slt => some .less
  | .sle => some .lessOrEqual
  | .sgt => some .greater
  | .sge => some .greaterOrEqual
  | _    => none

private def invertCond : Cond → Cond
  | .equal          => .notEqual
  | .notEqual       => .equal
  | .below          => .aboveOrEqual
  | .aboveOrEqual   => .below
  | .belowOrEqual   => .above
  | .above          => .belowOrEqual
  | .less           => .greaterOrEqual
  | .greaterOrEqual => .less
  | .lessOrEqual    => .greater
  | .greater        => .lessOrEqual
  | .overflow       => .noOverflow
  | .noOverflow     => .overflow
  | .negative       => .nonNegative
  | .nonNegative    => .negative
  | .parityEven     => .parityOdd
  | .parityOdd      => .parityEven

private def fitsImm32 (v : UInt64) : Option Int :=
  let i := v.toInt64.toInt
  if -2147483648 <= i && i <= 2147483647 then some i else none

private def aluOpOfBin? : BinOp → Option AluOp
  | .add => some .add
  | .sub => some .sub
  | .and => some .and
  | .or  => some .or
  | .xor => some .xor
  | _    => none

private def computeUseCounts (fn : Func) : Array Nat := Id.run do
  let mut maxV : Nat := 0
  for p in fn.params do maxV := max maxV p
  for b in fn.blocks do
    for bp in b.params do maxV := max maxV bp
    for ins in b.instrs do
      if let some d := ins.defReg? then maxV := max maxV d
      for u in ins.useRegs do maxV := max maxV u
    for u in b.term.useRegs do maxV := max maxV u
  let mut cnt : Array Nat := Array.replicate (maxV + 1) 0
  for b in fn.blocks do
    for ins in b.instrs do
      for u in ins.useRegs do
        if u < cnt.size then cnt := cnt.set! u (cnt[u]! + 1)
    for u in b.term.useRegs do
      if u < cnt.size then cnt := cnt.set! u (cnt[u]! + 1)
  return cnt

/-- Frame layout for one lowered function. -/
private structure Frame where
  alloc : AllocResult
  fpAlloc : AllocResult
  fpVRegs : Array Bool
  calleeRegs : Array X86Gpr
  hasFrame : Bool
  /-- Offset subtracted from `rsp` after pushing `rbp` and `calleeRegs`. -/
  localBytes : Nat
  /-- Byte offset `off` such that GPR spill slot `s` is at `[rbp + off]`. -/
  spillDisp : Nat → Int
  /-- Byte offset `off` such that FP spill slot `s` is at `[rbp + off]`. -/
  fpSpillDisp : Nat → Int
  /-- Byte offset `off` such that user stack slot `id` starts at `[rbp + off]`. -/
  userSlotDisp : Array (Nat × Int)
  /-- Optional `[rbp + off]` slot saving hidden SysV `%rdi` `sret` pointer when `sizeBytes > 16`. -/
  sretSaveDisp? : Option Int := none
  /-- Per-call-site `[rbp + off]` buffers `(blockId, instrIdx, disp)` for `ValTy.cStructRet` calls. -/
  structCallRetDisps : Array (Nat × Nat × Int) := #[]

private def Frame.isFp (fr : Frame) (v : VReg) : Bool :=
  fr.fpVRegs.getD v false

private def alignUp (n align : Nat) : Nat :=
  let a := if align == 0 then 1 else align
  ((n + a - 1) / a) * a

private def computeFrame (fn : Func) (alloc fpAlloc : AllocResult) (fpVRegs : Array Bool) : Frame := Id.run do
  let calleeRegs := alloc.usedCalleeRegs.map regOfIdx
  let hasCalls := fn.blocks.any fun b => b.instrs.any Instr.isCall
  let k := calleeRegs.size
  -- GPR spill slots sit below saved callee registers: [rbp - 8*(k + s + 1)]
  -- FP spill slots sit immediately below GPR spill slots: [rbp - 8*(k + numSpills + s + 1)]
  let gprSpills := alloc.numSpills
  let fpSpills := fpAlloc.numSpills
  let mut cursor := 8 * (k + gprSpills + fpSpills)
  let mut userDisps : Array (Nat × Int) := #[]
  for slot in fn.stackSlots do
    let sz := alignUp (max slot.sizeBytes 8) 8
    let a := max slot.align 8
    cursor := alignUp (cursor + sz) a
    userDisps := userDisps.push (slot.id, -(Int.ofNat cursor))
  let mut sretSaveDisp? : Option Int := none
  if let .cStructRet sz _ _ _ _ := fn.retTy then
    if sz > 16 then
      cursor := alignUp (cursor + 8) 8
      sretSaveDisp? := some (-(Int.ofNat cursor))
  let mut structCallRetDisps : Array (Nat × Nat × Int) := #[]
  for b in fn.blocks do
    for ii in [0 : b.instrs.size] do
      let structRetSz? : Option Nat := match b.instrs[ii]! with
        | .call _ _ _ _ (.cStructRet sz _ _ _ _) => some sz
        | .callIndirect _ _ _ _ (.cStructRet sz _ _ _ _) => some sz
        | _ => none
      if let some sz := structRetSz? then
        let slotSz := alignUp (max sz 16) 8
        cursor := alignUp (cursor + slotSz) 8
        structCallRetDisps := structCallRetDisps.push (b.id, ii, -(Int.ofNat cursor))
  let mut intParamCount : Nat := if sretSaveDisp?.isSome then 1 else 0
  let mut fpParamCount : Nat := 0
  for pi in [0 : fn.params.size] do
    if (fn.paramTy pi).isFloat then fpParamCount := fpParamCount + 1
    else intParamCount := intParamCount + 1
  let needFrame := hasCalls || k > 0 || gprSpills > 0 || fpSpills > 0 || !fn.stackSlots.isEmpty ||
    sretSaveDisp?.isSome || !structCallRetDisps.isEmpty ||
    intParamCount > 6 || fpParamCount > 8
  -- Keep `(8 * k + localBytes) % 16 == 0` so `rsp` stays 16-byte aligned after `push rbp` + callee saves
  let paddedTotal := alignUp cursor 16
  let localBytes := if needFrame then paddedTotal - 8 * k else 0
  return {
    alloc
    fpAlloc
    fpVRegs
    calleeRegs
    hasFrame := needFrame
    localBytes
    spillDisp := fun s => -(Int.ofNat (8 * (k + s + 1)))
    fpSpillDisp := fun s => -(Int.ofNat (8 * (k + gprSpills + s + 1)))
    userSlotDisp := userDisps
    sretSaveDisp?
    structCallRetDisps
  }

/-- Physical location used during GPR parallel-move resolution. -/
private inductive PhysLoc where
  | gpr (r : X86Gpr)
  | stack (disp : Int)
  deriving DecidableEq

private instance : Inhabited PhysLoc := ⟨.gpr .rax⟩

/-- Physical location used during XMM/FP parallel-move resolution. -/
private inductive FpPhysLoc where
  | xmm (r : X86VReg)
  | stack (disp : Int)
  deriving DecidableEq

private instance : Inhabited FpPhysLoc := ⟨.xmm 0#5⟩

private def physOfLoc (fr : Frame) : Loc → PhysLoc
  | .reg idx => .gpr (regOfIdx idx)
  | .spill s => .stack (fr.spillDisp s)

private def physOfVReg (fr : Frame) (v : VReg) : PhysLoc :=
  physOfLoc fr (fr.alloc.locOf v)

private def fpPhysOfLoc (fr : Frame) : Loc → FpPhysLoc
  | .reg idx => .xmm (xmmOfIdx idx)
  | .spill s => .stack (fr.fpSpillDisp s)

private def fpPhysOfVReg (fr : Frame) (v : VReg) : FpPhysLoc :=
  fpPhysOfLoc fr (fr.fpAlloc.locOf v)

private def loadPhys (dst : X86Gpr) : PhysLoc → Array MItem
  | .gpr r => if r == dst then #[] else #[.instr (movRR64 dst r)]
  | .stack disp => #[.instr (loadMem .w64 dst .rbp disp)]

private def storePhys (src : X86Gpr) : PhysLoc → Array MItem
  | .gpr r => if r == src then #[] else #[.instr (movRR64 r src)]
  | .stack disp => #[.instr (storeMem .w64 .rbp disp src)]

private def loadFpPhys (dst : X86VReg) : FpPhysLoc → Array MItem
  | .xmm r => if r == dst then #[] else #[.instr (movXmmRR dst r)]
  | .stack disp => #[.instr (loadXmm false dst .rbp disp)]

private def storeFpPhys (src : X86VReg) : FpPhysLoc → Array MItem
  | .xmm r => if r == src then #[] else #[.instr (movXmmRR r src)]
  | .stack disp => #[.instr (storeXmm false .rbp disp src)]

/-- Resolve an arbitrary set of simultaneous assignments `dst := src` using `cycleTmp` to break
    cycles and `copyTmp` (must be distinct from `cycleTmp` whenever stack-to-stack cycles exist,
    such as block-edge arguments) for `.stack -> .stack` copies so a stack cycle never clobbers
    the saved cycle value. -/
private def emitParallelMoves (moves : Array (PhysLoc × PhysLoc))
    (cycleTmp : X86Gpr) (copyTmp : X86Gpr := cycleTmp) : Array MItem := Id.run do
  -- Remove identity moves
  let mut pending : Array (PhysLoc × PhysLoc) := moves.filter fun (d, s) => d != s
  let mut out : Array MItem := #[]
  -- Bounded loop: each step shrinks `pending` or breaks one cycle using `cycleTmp`
  for _ in [0 : pending.size * 3 + 4] do
    if pending.isEmpty then break
    -- Find a move `(d, s)` whose destination `d` is NOT currently read as a source by any pending move
    match pending.findIdx? fun (d, _) => !(pending.any fun (_, s') => s' == d) with
    | some idx =>
      let (d, s) := pending[idx]!
      pending := pending.eraseIdx! idx
      match d, s with
      | .gpr dr, .gpr sr => out := out.push (.instr (movRR64 dr sr))
      | .gpr dr, .stack disp => out := out.push (.instr (loadMem .w64 dr .rbp disp))
      | .stack disp, .gpr sr => out := out.push (.instr (storeMem .w64 .rbp disp sr))
      | .stack dDisp, .stack sDisp =>
        out := out.push (.instr (loadMem .w64 copyTmp .rbp sDisp))
        out := out.push (.instr (storeMem .w64 .rbp dDisp copyTmp))
    | none =>
      -- All remaining moves form disjoint cycles! Save the first move's `dst` into `cycleTmp`
      -- and redirect any pending reads of that `dst` to `cycleTmp`.
      let (cycleDst, _) := pending[0]!
      out := out ++ loadPhys cycleTmp cycleDst
      pending := pending.map fun (d, s) =>
        (d, if s == cycleDst then .gpr cycleTmp else s)
  return out

private def emitFpParallelMoves (moves : Array (FpPhysLoc × FpPhysLoc))
    (cycleTmp : X86VReg) (copyTmp : X86VReg := fpScratch1) : Array MItem := Id.run do
  let mut pending : Array (FpPhysLoc × FpPhysLoc) := moves.filter fun (d, s) => d != s
  let mut out : Array MItem := #[]
  for _ in [0 : pending.size * 3 + 4] do
    if pending.isEmpty then break
    match pending.findIdx? fun (d, _) => !(pending.any fun (_, s') => s' == d) with
    | some idx =>
      let (d, s) := pending[idx]!
      pending := pending.eraseIdx! idx
      match d, s with
      | .xmm dr, .xmm sr => out := out.push (.instr (movXmmRR dr sr))
      | .xmm dr, .stack disp => out := out.push (.instr (loadXmm false dr .rbp disp))
      | .stack disp, .xmm sr => out := out.push (.instr (storeXmm false .rbp disp sr))
      | .stack dDisp, .stack sDisp =>
        out := out.push (.instr (loadXmm false copyTmp .rbp sDisp))
        out := out.push (.instr (storeXmm false .rbp dDisp copyTmp))
    | none =>
      let (cycleDst, _) := pending[0]!
      out := out ++ loadFpPhys cycleTmp cycleDst
      pending := pending.map fun (d, s) =>
        (d, if s == cycleDst then .xmm cycleTmp else s)
  return out

private def emitEdgeArgs (fr : Frame) (targetParams : Array VReg) (args : Array VReg) : Array MItem := Id.run do
  let mut gprMoves : Array (PhysLoc × PhysLoc) := #[]
  let mut fpMoves : Array (FpPhysLoc × FpPhysLoc) := #[]
  for (p, a) in targetParams.zip args do
    if fr.isFp p || fr.isFp a then
      fpMoves := fpMoves.push (fpPhysOfVReg fr p, fpPhysOfVReg fr a)
    else
      gprMoves := gprMoves.push (physOfVReg fr p, physOfVReg fr a)
  return emitParallelMoves gprMoves scratch0 scratch1 ++ emitFpParallelMoves fpMoves fpScratch0 fpScratch1

private def emitSecretEpilogue (fr : Frame) (fn : Func) : Array MItem := Id.run do
  let mut out : Array MItem := #[]
  -- Zero entire local stack frame (spills + user stack slots) if present
  if fr.hasFrame && fr.localBytes > 0 then
    out := out.push (.instr (xorRR64 scratch1 scratch1))
    let k := fr.calleeRegs.size
    let words := fr.localBytes / 8
    for i in [0:words] do
      let disp := -(Int.ofNat (8 * (k + i + 1)))
      out := out.push (.instr (storeMem .w64 .rbp disp scratch1))
  -- Zero all caller-saved registers except `rax` (the return register)
  if fn.secret then
    for r in secretClobberRegs do
      out := out.push (.instr (xorRR64 r r))
  return out

private def emitEpilogue (fr : Frame) (fn : Func) : Array MItem := Id.run do
  let mut out : Array MItem := #[]
  if fn.secret then
    out := out ++ emitSecretEpilogue fr fn
  if fr.hasFrame then
    if fr.localBytes > 0 then
      out := out.push (.instr (aluRI64 .add .rsp (Int.ofNat fr.localBytes)))
    for i in [0 : fr.calleeRegs.size] do
      let r := fr.calleeRegs[fr.calleeRegs.size - 1 - i]!
      out := out.push (.instr (pop64 r))
    out := out.push (.instr (pop64 .rbp))
  out := out.push (.instr (.branch (.ret .b64 0#16)))
  return out

private def Frame.slotDispOf (fr : Frame) (slotId : Nat) : Int :=
  match fr.userSlotDisp.find? (·.1 == slotId) with
  | some (_, disp) => disp
  | none =>
    match fr.userSlotDisp[slotId]? with
    | some (_, disp) => disp
    | none => fr.spillDisp 0

private def Frame.structCallDispOf (fr : Frame) (bid ii : Nat) : Int :=
  match fr.structCallRetDisps.find? (fun e => e.1 == bid && e.2.1 == ii) with
  | some (_, _, disp) => disp
  | none => fr.spillDisp 0

private def lowerInstr (fr : Frame) (fnName : String) (ins : Instr)
    (roStrings : Array (String × String)) (nextAux : Nat)
    (fastOpt : Bool := false) (blkConsts : Std.HashMap VReg UInt64 := {})
    (isSecret : Bool := false) (bid : Nat := 0) (ii : Nat := 0) :
    Array MItem × Array (String × String) × Nat := Id.run do
  let mut out : Array MItem := #[]
  let mut strs := roStrings
  let mut aux := nextAux
  let gprOrLoad (v : VReg) (tmp : X86Gpr) : X86Gpr × Array MItem :=
    match physOfVReg fr v with
    | .gpr r => (r, #[])
    | .stack disp => (tmp, #[.instr (loadMem .w64 tmp .rbp disp)])
  match ins with
  | .const dst val =>
    match physOfVReg fr dst with
    | .gpr r => out := out ++ movRI64 r val
    | .stack disp =>
      out := out ++ movRI64 scratch0 val
      out := out.push (.instr (storeMem .w64 .rbp disp scratch0))
  | .fconst dst bits isF32 =>
    let raw := if isF32 then bits &&& 0xFFFFFFFF else bits
    out := out ++ movRI64 scratch0 raw
    out := out.push (.instr (movGprToXmm isF32 fpScratch0 scratch0))
    out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
  | .copy dst src =>
    if fr.isFp dst || fr.isFp src then
      out := out ++ emitFpParallelMoves #[(fpPhysOfVReg fr dst, fpPhysOfVReg fr src)] fpScratch0
    else
      out := out ++ emitParallelMoves #[(physOfVReg fr dst, physOfVReg fr src)] scratch0
  | .ctBarrier dst src =>
    -- In our native backend, masks are never folded into branches; copy preserves the value.
    if fr.isFp dst || fr.isFp src then
      out := out ++ emitFpParallelMoves #[(fpPhysOfVReg fr dst, fpPhysOfVReg fr src)] fpScratch0
    else
      out := out ++ emitParallelMoves #[(physOfVReg fr dst, physOfVReg fr src)] scratch0
  | .bin dst op lhs rhs =>
    if op.isFloatOp then
      out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr lhs)
      out := out ++ loadFpPhys fpScratch1 (fpPhysOfVReg fr rhs)
      let emitFpArith (fop : FloatOp) (prec : IeeePrecision) : Array MItem :=
        #[.instr (.simdFloat (.scalar fop prec (.legacy fpScratch0 (.reg fpScratch1))))]
      let emitFpCmp (prec : Precision) (opKind : BinOp) : Array MItem :=
        let comis (a b : X86VReg) : MItem :=
          .instr (.simdFloat (.comis .quiet prec a (.legacy (.reg b))))
        let setB (c : Cond) (r : X86Gpr) : MItem :=
          .instr (.bitOps (.setcc c (.reg (.low r))))
        let zextB (d s : X86Gpr) : MItem :=
          .instr (.move (.extend .unsigned .b64 d .b8 (.reg (.low s))))
        match opKind with
        | .feq64 | .feq32 =>
          -- ZF=1 && PF=0
          #[comis fpScratch0 fpScratch1,
            setB .equal scratch0, setB .parityOdd scratch2,
            .instr (.arithmetic (.alu .and .b8 (.inPlace (.reg (.low scratch0) (.reg (.low scratch2)))) .set)),
            zextB scratch0 scratch0]
        | .fne64 | .fne32 =>
          -- ZF=0 || PF=1
          #[comis fpScratch0 fpScratch1,
            setB .notEqual scratch0, setB .parityEven scratch2,
            .instr (.arithmetic (.alu .or .b8 (.inPlace (.reg (.low scratch0) (.reg (.low scratch2)))) .set)),
            zextB scratch0 scratch0]
        | .fgt64 | .fgt32 =>
          -- CF=0 && ZF=0 (false on NaN)
          #[comis fpScratch0 fpScratch1, setB .above scratch2, zextB scratch0 scratch2]
        | .fge64 | .fge32 =>
          -- CF=0 (false on NaN)
          #[comis fpScratch0 fpScratch1, setB .aboveOrEqual scratch2, zextB scratch0 scratch2]
        | .flt64 | .flt32 =>
          -- Swap operands: rhs > lhs (false on NaN)
          #[comis fpScratch1 fpScratch0, setB .above scratch2, zextB scratch0 scratch2]
        | .fle64 | .fle32 =>
          -- Swap operands: rhs >= lhs (false on NaN)
          #[comis fpScratch1 fpScratch0, setB .aboveOrEqual scratch2, zextB scratch0 scratch2]
        | _ => #[]
      match op with
      | .fadd64 => out := out ++ emitFpArith .add .double ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fsub64 => out := out ++ emitFpArith .sub .double ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fmul64 => out := out ++ emitFpArith .mul .double ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fdiv64 => out := out ++ emitFpArith .div .double ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fadd32 => out := out ++ emitFpArith .add .single ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fsub32 => out := out ++ emitFpArith .sub .single ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fmul32 => out := out ++ emitFpArith .mul .single ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fdiv32 => out := out ++ emitFpArith .div .single ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .feq64 | .fne64 | .flt64 | .fle64 | .fgt64 | .fge64 =>
        out := out ++ emitFpCmp .double op ++ storePhys scratch0 (physOfVReg fr dst)
      | .feq32 | .fne32 | .flt32 | .fle32 | .fgt32 | .fge32 =>
        out := out ++ emitFpCmp .single op ++ storePhys scratch0 (physOfVReg fr dst)
      | _ => pure ()
    else if fastOpt then
      -- Direct-register + immediate-folding x86-64 lowering for non-secret functions
      let dstLoc := physOfVReg fr dst
      let rDst := match dstLoc with | .gpr r => r | .stack _ => scratch0
      let storeBack (r : X86Gpr) : Array MItem :=
        match dstLoc with
        | .gpr dr => if dr == r then #[] else #[.instr (movRR64 dr r)]
        | .stack disp => #[.instr (storeMem .w64 .rbp disp r)]
      match aluOpOfBin? op with
      | some aop =>
        match blkConsts[rhs]? >>= fitsImm32 with
        | some imm =>
          let (rL, ldL) := gprOrLoad lhs rDst
          out := out ++ ldL
          if rL != rDst then out := out.push (.instr (movRR64 rDst rL))
          out := out.push (.instr (aluRI64 aop rDst imm))
          out := out ++ storeBack rDst
        | none =>
          let rhsLoc := physOfVReg fr rhs
          let lhsLoc := physOfVReg fr lhs
          match dstLoc, lhsLoc, rhsLoc with
          | .gpr dr, .gpr lr, .gpr rr =>
            if dr == lr then
              out := out.push (.instr (aluRR64 aop dr rr))
            else if dr != rr then
              out := out.push (.instr (movRR64 dr lr))
              out := out.push (.instr (aluRR64 aop dr rr))
            else if aop == .add || aop == .and || aop == .or || aop == .xor then
              -- Commutative op where dr == rr: `op dr, lr` directly!
              out := out.push (.instr (aluRR64 aop dr lr))
            else
              out := out.push (.instr (movRR64 scratch0 lr))
              out := out.push (.instr (aluRR64 aop scratch0 rr))
              out := out.push (.instr (movRR64 dr scratch0))
          | _, _, _ =>
            out := out ++ loadPhys scratch0 lhsLoc
            let (rR, ldR) := gprOrLoad rhs scratch1
            out := out ++ ldR
            out := out.push (.instr (aluRR64 aop scratch0 rR))
            out := out ++ storePhys scratch0 dstLoc
      | none =>
        match op with
        | .shl | .lshr | .ashr =>
          let sop : ShiftOp := match op with | .shl => .shl | .lshr => .shr | _ => .sar
          match blkConsts[rhs]? with
          | some c =>
            let sh8 := BitVec.ofNat 8 (c.toNat &&& 63)
            let (rL, ldL) := gprOrLoad lhs rDst
            out := out ++ ldL
            if rL != rDst then out := out.push (.instr (movRR64 rDst rL))
            out := out.push (.instr (.shift (.shift sop .b64 (.inPlace (.reg (.low rDst))) (.imm sh8) .set)))
            out := out ++ storeBack rDst
          | none =>
            out := out ++ loadPhys scratch0 (physOfVReg fr lhs)
            out := out ++ loadPhys scratch1 (physOfVReg fr rhs)
            out := out.push (.instr (.shift (.shift sop .b64 (.inPlace (.reg (.low scratch0))) .cl .set)))
            out := out ++ storePhys scratch0 dstLoc
        | .mul =>
          let (rR, ldR) := gprOrLoad rhs scratch1
          match dstLoc, physOfVReg fr lhs with
          | .gpr dr, .gpr lr =>
            if dr == lr then
              out := out ++ ldR
              out := out.push (.instr (.arithmetic (.imul .b64 (.inPlace dr) (.reg (.low rR)) .set)))
            else if dr != rR then
              out := out ++ ldR
              out := out.push (.instr (movRR64 dr lr))
              out := out.push (.instr (.arithmetic (.imul .b64 (.inPlace dr) (.reg (.low rR)) .set)))
            else
              out := out ++ loadPhys scratch0 (.gpr lr) ++ ldR
              out := out.push (.instr (.arithmetic (.imul .b64 (.inPlace scratch0) (.reg (.low rR)) .set)))
              out := out.push (.instr (movRR64 dr scratch0))
          | _, _ =>
            out := out ++ loadPhys scratch0 (physOfVReg fr lhs) ++ ldR
            out := out.push (.instr (.arithmetic (.imul .b64 (.inPlace scratch0) (.reg (.low rR)) .set)))
            out := out ++ storePhys scratch0 dstLoc
        | .udiv =>
          out := out ++ loadPhys scratch0 (physOfVReg fr lhs)
          let (rR, ldR) := gprOrLoad rhs scratch1
          out := out ++ ldR
          out := out.push (.instr (xorRR64 scratch2 scratch2))
          out := out.push (.instr (.arithmetic (.div .unsigned .b64 (.reg (.low rR)) .set)))
          out := out ++ storePhys scratch0 dstLoc
        | .urem =>
          out := out ++ loadPhys scratch0 (physOfVReg fr lhs)
          let (rR, ldR) := gprOrLoad rhs scratch1
          out := out ++ ldR
          out := out.push (.instr (xorRR64 scratch2 scratch2))
          out := out.push (.instr (.arithmetic (.div .unsigned .b64 (.reg (.low rR)) .set)))
          out := out ++ storePhys scratch2 dstLoc
        | .sdiv =>
          out := out ++ loadPhys scratch0 (physOfVReg fr lhs)
          let (rR, ldR) := gprOrLoad rhs scratch1
          out := out ++ ldR
          out := out.push (.instr (.move (.cwd .b64)))
          out := out.push (.instr (.arithmetic (.div .signed .b64 (.reg (.low rR)) .set)))
          out := out ++ storePhys scratch0 dstLoc
        | .srem =>
          out := out ++ loadPhys scratch0 (physOfVReg fr lhs)
          let (rR, ldR) := gprOrLoad rhs scratch1
          out := out ++ ldR
          out := out.push (.instr (.move (.cwd .b64)))
          out := out.push (.instr (.arithmetic (.div .signed .b64 (.reg (.low rR)) .set)))
          out := out ++ storePhys scratch2 dstLoc
        | _ =>
          if let some cond := cmpCond op then
            let (rL, ldL) := gprOrLoad lhs scratch0
            out := out ++ ldL
            match blkConsts[rhs]? >>= fitsImm32 with
            | some imm =>
              out := out.push (.instr (.arithmetic (.cmp .b64 (.reg (.low rL) (.imm (i64OfInt imm))))))
            | none =>
              let (rR, ldR) := gprOrLoad rhs scratch1
              out := out ++ ldR
              out := out.push (.instr (.arithmetic (.cmp .b64 (.reg (.low rL) (.reg (.low rR))))))
            out := out.push (.instr (.bitOps (.setcc cond (.reg (.low scratch2)))))
            out := out.push (.instr (.move (.extend .unsigned .b64 rDst .b8 (.reg (.low scratch2)))))
            out := out ++ storeBack rDst
    else
      -- Canonical DOIT-safe lowering (for `secret = true`)
      -- Load lhs -> rax, rhs -> rcx (safe because rax/rcx/rdx are never in alloc pool)
      out := out ++ loadPhys scratch0 (physOfVReg fr lhs)
      out := out ++ loadPhys scratch1 (physOfVReg fr rhs)
      match op with
      | .add => out := out.push (.instr (aluRR64 .add scratch0 scratch1))
      | .sub => out := out.push (.instr (aluRR64 .sub scratch0 scratch1))
      | .and => out := out.push (.instr (aluRR64 .and scratch0 scratch1))
      | .or  => out := out.push (.instr (aluRR64 .or scratch0 scratch1))
      | .xor => out := out.push (.instr (aluRR64 .xor scratch0 scratch1))
      | .mul => out := out.push (.instr (.arithmetic (.imul .b64 (.inPlace scratch0) (.reg (.low scratch1)) .set)))
      | .udiv =>
        out := out.push (.instr (xorRR64 scratch2 scratch2))
        out := out.push (.instr (.arithmetic (.div .unsigned .b64 (.reg (.low scratch1)) .set)))
      | .urem =>
        out := out.push (.instr (xorRR64 scratch2 scratch2))
        out := out.push (.instr (.arithmetic (.div .unsigned .b64 (.reg (.low scratch1)) .set)))
        out := out.push (.instr (movRR64 scratch0 scratch2))
      | .sdiv =>
        out := out.push (.instr (.move (.cwd .b64)))
        out := out.push (.instr (.arithmetic (.div .signed .b64 (.reg (.low scratch1)) .set)))
      | .srem =>
        out := out.push (.instr (.move (.cwd .b64)))
        out := out.push (.instr (.arithmetic (.div .signed .b64 (.reg (.low scratch1)) .set)))
        out := out.push (.instr (movRR64 scratch0 scratch2))
      | .shl =>
        out := out.push (.instr (.shift (.shift .shl .b64 (.inPlace (.reg (.low scratch0))) .cl .set)))
      | .lshr =>
        out := out.push (.instr (.shift (.shift .shr .b64 (.inPlace (.reg (.low scratch0))) .cl .set)))
      | .ashr =>
        out := out.push (.instr (.shift (.shift .sar .b64 (.inPlace (.reg (.low scratch0))) .cl .set)))
      | _ =>
        if let some cond := cmpCond op then
          -- Clear full 64-bit `scratch2` (`rdx`, which is SysV `arg2`) before `cmp`+`setcc %dl`
          -- so partial-register `%dl` write never retains secret taint from `arg2` or triggers
          -- partial-register stalls in `@[secret]` functions with public loop conditions.
          out := out.push (.instr (xorRR64 scratch2 scratch2))
          out := out.push (.instr (.arithmetic (.cmp .b64 (.reg (.low scratch0) (.reg (.low scratch1))))))
          out := out.push (.instr (.bitOps (.setcc cond (.reg (.low scratch2)))))
          out := out.push (.instr (.move (.extend .unsigned .b64 scratch0 .b8 (.reg (.low scratch2)))))
      out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .un dst op src =>
    if op.srcIsFloat || op.dstIsFloat then
      match op with
      | .fneg64 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (movXmmToGpr false scratch0 fpScratch0))
        out := out ++ movRI64 scratch1 0x8000000000000000
        out := out.push (.instr (aluRR64 .xor scratch0 scratch1))
        out := out.push (.instr (movGprToXmm false fpScratch0 scratch0))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fabs64 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (movXmmToGpr false scratch0 fpScratch0))
        out := out ++ movRI64 scratch1 0x7FFFFFFFFFFFFFFF
        out := out.push (.instr (aluRR64 .and scratch0 scratch1))
        out := out.push (.instr (movGprToXmm false fpScratch0 scratch0))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fsqrt64 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (.simdFloat (.sqrtScalar .double (.legacy fpScratch0 (.reg fpScratch0)))))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fneg32 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (movXmmToGpr true scratch0 fpScratch0))
        out := out ++ movRI64 scratch1 0x80000000
        out := out.push (.instr (aluRR64 .xor scratch0 scratch1))
        out := out.push (.instr (movGprToXmm true fpScratch0 scratch0))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fabs32 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (movXmmToGpr true scratch0 fpScratch0))
        out := out ++ movRI64 scratch1 0x7FFFFFFF
        out := out.push (.instr (aluRR64 .and scratch0 scratch1))
        out := out.push (.instr (movGprToXmm true fpScratch0 scratch0))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .fsqrt32 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (.simdFloat (.sqrtScalar .single (.legacy fpScratch0 (.reg fpScratch0)))))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .f64ToF32 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (.simdConvert (.scalar .double .single (.legacy fpScratch0 (.reg fpScratch0)))))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .f32ToF64 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (.simdConvert (.scalar .single .double (.legacy fpScratch0 (.reg fpScratch0)))))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .i64ToF64 =>
        out := out ++ loadPhys scratch0 (physOfVReg fr src)
        out := out.push (.instr (.simdConvert (.fromGpr .signed .b64 .double (.legacy fpScratch0 (.reg scratch0)))))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .i64ToF32 =>
        out := out ++ loadPhys scratch0 (physOfVReg fr src)
        out := out.push (.instr (.simdConvert (.fromGpr .signed .b64 .single (.legacy fpScratch0 (.reg scratch0)))))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .u64ToF64 | .u64ToF32 =>
        let prec : IeeePrecision := if op == .u64ToF64 then .double else .single
        let negLbl := aux; let doneLbl := aux + 1; aux := aux + 2
        out := out ++ loadPhys scratch0 (physOfVReg fr src)
        out := out.push (.instr (.arithmetic (.test .b64 (.reg (.low scratch0)) (.reg (.low scratch0)))))
        out := out.push (.jccLabel .negative negLbl)
        out := out.push (.instr (.simdConvert (.fromGpr .signed .b64 prec (.legacy fpScratch0 (.reg scratch0)))))
        out := out.push (.jmpLabel doneLbl)
        out := out.push (.label negLbl)
        out := out.push (.instr (movRR64 scratch2 scratch0))
        out := out.push (.instr (.shift (.shift .shr .b64 (.inPlace (.reg (.low scratch2))) (.imm 1#8) .set)))
        out := out.push (.instr (aluRI64 .and scratch0 1))
        out := out.push (.instr (aluRR64 .or scratch2 scratch0))
        out := out.push (.instr (.simdConvert (.fromGpr .signed .b64 prec (.legacy fpScratch0 (.reg scratch2)))))
        out := out.push (.instr (.simdFloat (.scalar .add prec (.legacy fpScratch0 (.reg fpScratch0)))))
        out := out.push (.label doneLbl)
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .f64ToI64 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (.simdConvert (.toGpr .truncated .double .signed .b64 scratch0 (.legacy (.reg fpScratch0)))))
        out := out ++ storePhys scratch0 (physOfVReg fr dst)
      | .f32ToI64 =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (.simdConvert (.toGpr .truncated .single .signed .b64 scratch0 (.legacy (.reg fpScratch0)))))
        out := out ++ storePhys scratch0 (physOfVReg fr dst)
      | .f64ToU64 | .f32ToU64 =>
        let is64 := op == .f64ToU64
        let prec : IeeePrecision := if is64 then .double else .single
        let pPrec : Precision := if is64 then .double else .single
        let bigLbl := aux; let doneLbl := aux + 1; aux := aux + 2
        let two63Bits : UInt64 := if is64 then 0x43E0000000000000 else 0x5F000000
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out ++ movRI64 scratch1 two63Bits
        out := out.push (.instr (movGprToXmm (!is64) fpScratch1 scratch1))
        out := out.push (.instr (.simdFloat (.comis .quiet pPrec fpScratch0 (.legacy (.reg fpScratch1)))))
        out := out.push (.jccLabel .aboveOrEqual bigLbl)
        out := out.push (.instr (.simdConvert (.toGpr .truncated prec .signed .b64 scratch0 (.legacy (.reg fpScratch0)))))
        out := out.push (.jmpLabel doneLbl)
        out := out.push (.label bigLbl)
        out := out.push (.instr (.simdFloat (.scalar .sub prec (.legacy fpScratch0 (.reg fpScratch1)))))
        out := out.push (.instr (.simdConvert (.toGpr .truncated prec .signed .b64 scratch0 (.legacy (.reg fpScratch0)))))
        out := out ++ movRI64 scratch1 0x8000000000000000
        out := out.push (.instr (aluRR64 .xor scratch0 scratch1))
        out := out.push (.label doneLbl)
        out := out ++ storePhys scratch0 (physOfVReg fr dst)
      | .bitsToF64 =>
        out := out ++ loadPhys scratch0 (physOfVReg fr src)
        out := out.push (.instr (movGprToXmm false fpScratch0 scratch0))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .bitsToF32 =>
        out := out ++ loadPhys scratch0 (physOfVReg fr src)
        out := out.push (.instr (movGprToXmm true fpScratch0 scratch0))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      | .f64ToBits =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (movXmmToGpr false scratch0 fpScratch0))
        out := out ++ storePhys scratch0 (physOfVReg fr dst)
      | .f32ToBits =>
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr src)
        out := out.push (.instr (movXmmToGpr true scratch0 fpScratch0))
        out := out ++ storePhys scratch0 (physOfVReg fr dst)
      | _ => pure ()
    else
      out := out ++ loadPhys scratch0 (physOfVReg fr src)
      match op with
      | .not => out := out.push (.instr (.arithmetic (.not .b64 (.inPlace (.reg (.low scratch0))))))
      | .neg => out := out.push (.instr (.arithmetic (.unary .neg .b64 (.inPlace (.reg (.low scratch0))) .set)))
      | .zext .w8  => out := out.push (.instr (.move (.extend .unsigned .b64 scratch0 .b8 (.reg (.low scratch0)))))
      | .zext .w16 => out := out.push (.instr (.move (.extend .unsigned .b64 scratch0 .b16 (.reg (.low scratch0)))))
      | .zext .w32 | .zext .f32 => out := out.push (.instr (movRR32 scratch0 scratch0))
      | .zext .w64 | .zext .f64 => pure ()
      | .sext .w8  => out := out.push (.instr (.move (.extend .signed .b64 scratch0 .b8 (.reg (.low scratch0)))))
      | .sext .w16 => out := out.push (.instr (.move (.extend .signed .b64 scratch0 .b16 (.reg (.low scratch0)))))
      | .sext .w32 | .sext .f32 => out := out.push (.instr (.move (.extend .signed .b64 scratch0 .b32 (.reg (.low scratch0)))))
      | .sext .w64 | .sext .f64 => pure ()
      | .trunc .w8  => out := out.push (.instr (.move (.extend .unsigned .b64 scratch0 .b8 (.reg (.low scratch0)))))
      | .trunc .w16 => out := out.push (.instr (.move (.extend .unsigned .b64 scratch0 .b16 (.reg (.low scratch0)))))
      | .trunc .w32 | .trunc .f32 => out := out.push (.instr (movRR32 scratch0 scratch0))
      | .trunc .w64 | .trunc .f64 => pure ()
      | .bswap16 =>
        out := out.push (.instr (.move (.bswap .b32 scratch0)))
        out := out.push (.instr (.shift (.shift .shr .b32 (.inPlace (.reg (.low scratch0))) (.imm 16#8) .set)))
      | .bswap32 =>
        out := out.push (.instr (.move (.bswap .b32 scratch0)))
      | .bswap64 =>
        out := out.push (.instr (.move (.bswap .b64 scratch0)))
      | _ => pure ()
      out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .select dst cond ifTrue ifFalse =>
    if fr.isFp dst || fr.isFp ifTrue || fr.isFp ifFalse then
      out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr ifFalse)
      out := out.push (.instr (movXmmToGpr false scratch0 fpScratch0))
      out := out ++ loadFpPhys fpScratch1 (fpPhysOfVReg fr ifTrue)
      out := out.push (.instr (movXmmToGpr false scratch2 fpScratch1))
      out := out ++ loadPhys scratch1 (physOfVReg fr cond)
      out := out.push (.instr (.arithmetic (.test .b64 (.reg (.low scratch1)) (.reg (.low scratch1)))))
      out := out.push (.instr (.move (.cmovcc .notEqual .b64 (.inPlace scratch0) (.reg (.low scratch2)))))
      out := out.push (.instr (movGprToXmm false fpScratch0 scratch0))
      out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
    else
      -- Constant-time DOIT select: rax := ifFalse; rdx := ifTrue; test rcx, rcx; cmovne rax, rdx
      out := out ++ loadPhys scratch0 (physOfVReg fr ifFalse)
      out := out ++ loadPhys scratch2 (physOfVReg fr ifTrue)
      out := out ++ loadPhys scratch1 (physOfVReg fr cond)
      out := out.push (.instr (.arithmetic (.test .b64 (.reg (.low scratch1)) (.reg (.low scratch1)))))
      out := out.push (.instr (.move (.cmovcc .notEqual .b64 (.inPlace scratch0) (.reg (.low scratch2)))))
      out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .load dst w addr off =>
    if fastOpt && !w.isFloat then
      let (rAddr, ldA) := gprOrLoad addr scratch1
      let dstLoc := physOfVReg fr dst
      let rDst := match dstLoc with | .gpr r => r | .stack _ => scratch0
      out := out ++ ldA
      out := out.push (.instr (loadMem w rDst rAddr off.toInt))
      if let .stack disp := dstLoc then
        out := out.push (.instr (storeMem .w64 .rbp disp rDst))
    else
      out := out ++ loadPhys scratch1 (physOfVReg fr addr)
      if w.isFloat then
        out := out.push (.instr (loadXmm (w == .f32) fpScratch0 scratch1 off.toInt))
        out := out ++ storeFpPhys fpScratch0 (fpPhysOfVReg fr dst)
      else
        out := out.push (.instr (loadMem w scratch0 scratch1 off.toInt))
        out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .store w addr off val =>
    if fastOpt && !w.isFloat then
      let (rAddr, ldA) := gprOrLoad addr scratch1
      let (rVal, ldV) := gprOrLoad val scratch0
      out := out ++ ldA ++ ldV
      out := out.push (.instr (storeMem w rAddr off.toInt rVal))
    else
      out := out ++ loadPhys scratch1 (physOfVReg fr addr)
      if w.isFloat then
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr val)
        out := out.push (.instr (storeXmm (w == .f32) scratch1 off.toInt fpScratch0))
      else
        out := out ++ loadPhys scratch0 (physOfVReg fr val)
        out := out.push (.instr (storeMem w scratch1 off.toInt scratch0))
  | .stackAddr dst slot =>
    let disp := fr.slotDispOf slot
    out := out.push (.instr (.move (.lea .b64 scratch0 (memBaseDisp .rbp disp))))
    out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .globalAddr dst sym =>
    out := out.push (.leaSym scratch0 sym)
    out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .strAddr dst text =>
    let sym :=
      match strs.find? (·.2 == text) with
      | some (s, _) => s
      | none => s!".Lstr_{fnName}_{strs.size}"
    if !(strs.any (·.1 == sym)) then
      strs := strs.push (sym, text)
    out := out.push (.leaSym scratch0 sym)
    out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .call dst sym args argTys retTy =>
    let hasHiddenSret : Bool := match retTy with | .cStructRet sz _ _ _ _ => decide (sz > 16) | _ => false
    let retDisp := fr.structCallDispOf bid ii
    let mut gprMoves : Array (PhysLoc × PhysLoc) := #[]
    let mut fpMoves : Array (FpPhysLoc × FpPhysLoc) := #[]
    let mut overflow : Array (VReg × Bool) := #[]
    let mut intIdx : Nat := if hasHiddenSret then 1 else 0
    let mut fpIdx : Nat := 0
    for i in [0 : args.size] do
      let a := args[i]!
      let isF := (argTys.getD i (if fr.isFp a then .f64 else .int)).isFloat
      if isF then
        if fpIdx < 8 then
          fpMoves := fpMoves.push (.xmm (sysvFpArgRegs.getD fpIdx 0#5), fpPhysOfVReg fr a)
          fpIdx := fpIdx + 1
        else
          overflow := overflow.push (a, true)
      else
        if intIdx < 6 then
          gprMoves := gprMoves.push (.gpr (sysvArgRegs.getD intIdx .rdi), physOfVReg fr a)
          intIdx := intIdx + 1
        else
          overflow := overflow.push (a, false)
    let padBytes := if overflow.size % 2 == 1 then 8 else 0
    let pushBytes := padBytes + 8 * overflow.size
    if padBytes > 0 then
      out := out.push (.instr (aluRI64 .sub .rsp (Int.ofNat padBytes)))
    for i in [0 : overflow.size] do
      let (a, isF) := overflow[overflow.size - 1 - i]!
      if isF then
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr a)
        out := out.push (.instr (movXmmToGpr false scratch0 fpScratch0))
      else
        out := out ++ loadPhys scratch0 (physOfVReg fr a)
      out := out.push (.instr (push64 scratch0))
    out := out ++ emitParallelMoves gprMoves scratch0
    out := out ++ emitFpParallelMoves fpMoves fpScratch0
    if hasHiddenSret then
      out := out.push (.instr (.move (.lea .b64 .rdi (memBaseDisp .rbp retDisp))))
    if fpIdx > 0 then
      out := out ++ movRI64 scratch0 (UInt64.ofNat fpIdx)
    out := out.push (.callSym sym)
    if pushBytes > 0 then
      if isSecret then
        out := out.push (.instr (xorRR64 scratch1 scratch1))
        for i in [0 : overflow.size] do
          out := out.push (.instr (storeMem .w64 .rsp (Int.ofNat (8 * i)) scratch1))
      out := out.push (.instr (aluRI64 .add .rsp (Int.ofNat pushBytes)))
    if let some d := dst then
      match retTy with
      | .cStructRet sz _ _ eb0Sse eb1Sse =>
        out := out.push (.instr (.move (.lea .b64 scratch1 (memBaseDisp .rbp retDisp))))
        if sz <= 16 then
          if eb0Sse then
            out := out.push (.instr (storeXmm (sz == 4) scratch1 0 0#5))
          else
            out := out.push (.instr (storeMem .w64 scratch1 0 .rax))
          if sz > 8 then
            let sse1 : X86VReg := if eb0Sse then 1#5 else 0#5
            let gpr1 : X86Gpr := if eb0Sse then .rax else .rdx
            if eb1Sse then
              out := out.push (.instr (storeXmm (sz - 8 == 4) scratch1 8 sse1))
            else
              out := out.push (.instr (storeMem .w64 scratch1 8 gpr1))
        out := out ++ storePhys scratch1 (physOfVReg fr d)
      | _ =>
        if retTy.isFloat then
          out := out ++ storeFpPhys 0#5 (fpPhysOfVReg fr d)
        else
          out := out ++ storePhys scratch0 (physOfVReg fr d)
  | .callIndirect dst fnPtr args argTys retTy =>
    let hasHiddenSret : Bool := match retTy with | .cStructRet sz _ _ _ _ => decide (sz > 16) | _ => false
    let retDisp := fr.structCallDispOf bid ii
    let mut gprMoves : Array (PhysLoc × PhysLoc) := #[]
    let mut fpMoves : Array (FpPhysLoc × FpPhysLoc) := #[]
    let mut overflow : Array (VReg × Bool) := #[]
    let mut intIdx : Nat := if hasHiddenSret then 1 else 0
    let mut fpIdx : Nat := 0
    for i in [0 : args.size] do
      let a := args[i]!
      let isF := (argTys.getD i (if fr.isFp a then .f64 else .int)).isFloat
      if isF then
        if fpIdx < 8 then
          fpMoves := fpMoves.push (.xmm (sysvFpArgRegs.getD fpIdx 0#5), fpPhysOfVReg fr a)
          fpIdx := fpIdx + 1
        else
          overflow := overflow.push (a, true)
      else
        if intIdx < 6 then
          gprMoves := gprMoves.push (.gpr (sysvArgRegs.getD intIdx .rdi), physOfVReg fr a)
          intIdx := intIdx + 1
        else
          overflow := overflow.push (a, false)
    let padBytes := if overflow.size % 2 == 1 then 8 else 0
    let saveSlot := 16
    out := out ++ loadPhys scratch0 (physOfVReg fr fnPtr)
    out := out.push (.instr (aluRI64 .sub .rsp (Int.ofNat saveSlot)))
    out := out.push (.instr (storeMem .w64 .rsp 0 scratch0))
    if padBytes > 0 then
      out := out.push (.instr (aluRI64 .sub .rsp (Int.ofNat padBytes)))
    for i in [0 : overflow.size] do
      let (a, isF) := overflow[overflow.size - 1 - i]!
      if isF then
        out := out ++ loadFpPhys fpScratch0 (fpPhysOfVReg fr a)
        out := out.push (.instr (movXmmToGpr false scratch0 fpScratch0))
      else
        out := out ++ loadPhys scratch0 (physOfVReg fr a)
      out := out.push (.instr (push64 scratch0))
    out := out ++ emitParallelMoves gprMoves scratch0
    out := out ++ emitFpParallelMoves fpMoves fpScratch0
    if hasHiddenSret then
      out := out.push (.instr (.move (.lea .b64 .rdi (memBaseDisp .rbp retDisp))))
    let fnPtrOff := Int.ofNat (padBytes + 8 * overflow.size)
    out := out.push (.instr (loadMem .w64 scratch0 .rsp fnPtrOff))
    out := out.push (.instr (.branch (.callIndirect .tracked .b64 (.reg (.low scratch0)))))
    out := out.push (.instr (aluRI64 .add .rsp (Int.ofNat (padBytes + 8 * overflow.size + saveSlot))))
    if let some d := dst then
      match retTy with
      | .cStructRet sz _ _ eb0Sse eb1Sse =>
        out := out.push (.instr (.move (.lea .b64 scratch1 (memBaseDisp .rbp retDisp))))
        if sz <= 16 then
          if eb0Sse then
            out := out.push (.instr (storeXmm (sz == 4) scratch1 0 0#5))
          else
            out := out.push (.instr (storeMem .w64 scratch1 0 .rax))
          if sz > 8 then
            let sse1 : X86VReg := if eb0Sse then 1#5 else 0#5
            let gpr1 : X86Gpr := if eb0Sse then .rax else .rdx
            if eb1Sse then
              out := out.push (.instr (storeXmm (sz - 8 == 4) scratch1 8 sse1))
            else
              out := out.push (.instr (storeMem .w64 scratch1 8 gpr1))
        out := out ++ storePhys scratch1 (physOfVReg fr d)
      | _ =>
        if retTy.isFloat then
          out := out ++ storeFpPhys 0#5 (fpPhysOfVReg fr d)
        else
          out := out ++ storePhys scratch0 (physOfVReg fr d)
  | .memZero addr bytes baseOff =>
    out := out ++ loadPhys scratch1 (physOfVReg fr addr)
    out := out.push (.instr (xorRR64 scratch0 scratch0))
    let baseI := baseOff.toInt
    let mut off : Nat := 0
    while off + 8 <= bytes do
      out := out.push (.instr (storeMem .w64 scratch1 (baseI + Int.ofNat off) scratch0))
      off := off + 8
    while off + 4 <= bytes do
      out := out.push (.instr (storeMem .w32 scratch1 (baseI + Int.ofNat off) scratch0))
      off := off + 4
    while off + 2 <= bytes do
      out := out.push (.instr (storeMem .w16 scratch1 (baseI + Int.ofNat off) scratch0))
      off := off + 2
    while off < bytes do
      out := out.push (.instr (storeMem .w8 scratch1 (baseI + Int.ofNat off) scratch0))
      off := off + 1
  | .atomicSub32 addr val =>
    out := out ++ loadPhys scratch1 (physOfVReg fr addr)
    out := out ++ loadPhys scratch0 (physOfVReg fr val)
    out := out.push (.instr (.arithmetic (.alu .sub .b32 (.inPlace (.mem .locked (memBaseDisp scratch1 0) (.reg (.low scratch0)))) .set)))
  | .atomicFetchAdd32 dst addr val =>
    out := out ++ loadPhys scratch1 (physOfVReg fr addr)
    out := out ++ loadPhys scratch0 (physOfVReg fr val)
    out := out.push (.instr (.exchange (.xadd .b32 (.mem .locked (memBaseDisp scratch1 0)) (.low scratch0))))
    out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .atomicXchg32 dst addr val =>
    out := out ++ loadPhys scratch1 (physOfVReg fr addr)
    out := out ++ loadPhys scratch0 (physOfVReg fr val)
    out := out.push (.instr (.exchange (.xchg .b32 (.mem (memBaseDisp scratch1 0)) (.low scratch0))))
    out := out ++ storePhys scratch0 (physOfVReg fr dst)
  | .volatileLoad dst w addr off =>
    let (aReg, ldA) := gprOrLoad addr scratch1
    out := out ++ ldA
    let dstPhys := physOfVReg fr dst
    match dstPhys with
    | .gpr dReg =>
      out := out.push (.instr (loadMem w dReg aReg off.toInt))
    | .stack _ =>
      out := out.push (.instr (loadMem w scratch0 aReg off.toInt))
      out := out ++ storePhys scratch0 dstPhys
  | .volatileStore w addr off val =>
    let (aReg, ldA) := gprOrLoad addr scratch1
    let (vReg, ldV) := gprOrLoad val scratch0
    out := out ++ ldA ++ ldV
    out := out.push (.instr (storeMem w aReg off.toInt vReg))
  | .memBarrier kind =>
    let ci : _root_.X86.Insn.CacheInstr := match kind with
      | .full | .dsb => .mfence
      | .isb => .lfence
    out := out.push (.instr (.cache ci))
  | .hwPause | .hwWfi | .hwWfe | .hwSev =>
    out := out.push (.instr (.cache .pause))
  | .hwTimer dst =>
    -- RDTSC returns edx:eax (zero-extended into rdx, rax). Both rax/rdx are scratch regs (not allocated).
    out := out.push (.instr (.system .rdtsc))
    out := out.push (.instr (.shift (.shift .shl .b64 (.inPlace (.reg (.low .rdx))) (.imm 32#8) .set)))
    out := out.push (.instr (.arithmetic (.alu .or .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rdx)))) .set)))
    out := out ++ storePhys .rax (physOfVReg fr dst)
  | .armSysRegRead _ _ | .armSysRegWrite _ _ =>
    out := out.push (.instr (.move .ud2))
  | .x86HasRdrand dst =>
    -- CPUID leaf 1, subleaf 0: ECX bit 30 reports RDRAND support. Save/restore rbx (callee-saved).
    out := out.push (.instr (push64 .rbx))
    out := out ++ movRI64 .rax 1
    out := out.push (.instr (xorRR64 .rcx .rcx))
    out := out.push (.instr (.system .cpuid))
    out := out.push (.instr (pop64 .rbx))
    out := out.push (.instr (.shift (.shift .shr .b64 (.inPlace (.reg (.low .rcx))) (.imm 30#8) .set)))
    out := out.push (.instr (aluRI64 .and .rcx 1))
    out := out ++ storePhys .rcx (physOfVReg fr dst)
  | .x86RdrandTry dst outPtr =>
    -- Execute 64-bit RDRAND into rax, capture CF into rdx (0/1), store rax to [outPtr].
    out := out ++ loadPhys scratch1 (physOfVReg fr outPtr)
    out := out.push (.instr (.system (.random .rdrand .b64 .rax)))
    out := out.push (.instr (.bitOps (.setcc .below (.reg (.low scratch2)))))
    out := out.push (.instr (.move (.extend .unsigned .b64 scratch2 .b8 (.reg (.low scratch2)))))
    out := out.push (.instr (storeMem .w64 scratch1 0 scratch0))
    out := out ++ storePhys scratch2 (physOfVReg fr dst)
  | .trap _ =>
    out := out.push (.instr (.move .ud2))
  return (out, strs, aux)

/-- Lower a `LowIR.Func` into x86-64 `MItem`s using linear-scan allocation and SysV AMD64 ABI. -/
def lowerFunc (fn : Func) : LoweredFunc := Id.run do
  let fn := LowIR.Opt.optFunc fn
  let fastOpt := !fn.secret
  let useCounts := if fastOpt then computeUseCounts fn else #[]
  let fpVRegs := fn.computeFpVRegs
  let (alloc, fpAlloc) := linearScanSplit sysvPoolConfig sysvFpPoolConfig fn fpVRegs
  let fr := computeFrame fn alloc fpAlloc fpVRegs
  let mut out : Array MItem := #[]
  let mut strs : Array (String × String) := #[]

  -- Prologue
  if fr.hasFrame then
    out := out.push (.instr (push64 .rbp))
    out := out.push (.instr (movRR64 .rbp .rsp))
    for r in fr.calleeRegs do
      out := out.push (.instr (push64 r))
    if fr.localBytes > 0 then
      out := out.push (.instr (aluRI64 .sub .rsp (Int.ofNat fr.localBytes)))

  -- Move incoming ABI argument registers (GPR 0..5, XMM 0..7) and stack args (`[rbp + 16 + 8*k]`)
  -- to allocated parameter locations simultaneously.
  if let some sretDisp := fr.sretSaveDisp? then
    out := out.push (.instr (storeMem .w64 .rbp sretDisp .rdi))
  let mut gprParamMoves : Array (PhysLoc × PhysLoc) := #[]
  let mut fpParamMoves : Array (FpPhysLoc × FpPhysLoc) := #[]
  let mut intIdx : Nat := if fr.sretSaveDisp?.isSome then 1 else 0
  let mut fpIdx : Nat := 0
  let mut stackIdx : Nat := 0
  for i in [0 : fn.params.size] do
    let pv := fn.params[i]!
    if (fn.paramTy i).isFloat then
      let srcLoc : FpPhysLoc :=
        if fpIdx < 8 then .xmm (sysvFpArgRegs.getD fpIdx 0#5)
        else .stack (Int.ofNat (16 + 8 * stackIdx))
      if fpIdx < 8 then fpIdx := fpIdx + 1 else stackIdx := stackIdx + 1
      fpParamMoves := fpParamMoves.push (fpPhysOfVReg fr pv, srcLoc)
    else
      let srcLoc : PhysLoc :=
        if intIdx < 6 then .gpr (sysvArgRegs.getD intIdx .rdi)
        else .stack (Int.ofNat (16 + 8 * stackIdx))
      if intIdx < 6 then intIdx := intIdx + 1 else stackIdx := stackIdx + 1
      gprParamMoves := gprParamMoves.push (physOfVReg fr pv, srcLoc)
  out := out ++ emitParallelMoves gprParamMoves scratch0
  out := out ++ emitFpParallelMoves fpParamMoves fpScratch0

  let blockParams (bid : BlockId) : Array VReg :=
    (fn.blocks.find? (·.id == bid)).map (·.params) |>.getD #[]

  -- Lower each basic block in order
  let mut nextAuxLabel : Nat :=
    (fn.blocks.foldl (fun acc b => max acc b.id) 0) + 1

  for bi in [0 : fn.blocks.size] do
    let b := fn.blocks[bi]!
    let nextBlockId? := fn.blocks[bi + 1]?.map (·.id)
    out := out.push (.label b.id)

    -- Collect block-local constants (safe without SSA check because updated in program order)
    -- and detect single-use compare-and-branch fusion on the final instruction.
    let mut fusedCmp? : Option (Cond × VReg × VReg) := none
    let mut insLimit := b.instrs.size
    if fastOpt && b.instrs.size > 0 then
      if let .br cond _ _ _ _ _ := b.term then
        if useCounts.getD cond 0 == 1 then
          if let .bin d op lhs rhs := b.instrs[b.instrs.size - 1]! then
            if d == cond then
              if let some cc := cmpCond op then
                fusedCmp? := some (cc, lhs, rhs)
                insLimit := b.instrs.size - 1

    let mut blkConsts : Std.HashMap VReg UInt64 := {}
    for ii in [0 : insLimit] do
      let ins := b.instrs[ii]!
      let (insItems, strs', aux') := lowerInstr fr fn.symbol ins strs nextAuxLabel fastOpt blkConsts fn.secret b.id ii
      out := out ++ insItems
      strs := strs'
      nextAuxLabel := aux'
      if fastOpt then
        match ins with
        | .const d v => blkConsts := blkConsts.insert d v
        | _ =>
          if let some d := ins.defReg? then
            blkConsts := blkConsts.erase d

    match b.term with
    | .ret none =>
      out := out.push (.instr (xorRR64 scratch0 scratch0))
      out := out ++ emitEpilogue fr fn
    | .ret (some v) =>
      match fn.retTy with
      | .cStructRet sz _ _ eb0Sse eb1Sse =>
        out := out ++ loadPhys scratch1 (physOfVReg fr v)
        if sz > 16 then
          let sretDisp := fr.sretSaveDisp?.getD (fr.spillDisp 0)
          out := out.push (.instr (loadMem .w64 scratch2 .rbp sretDisp))
          let mut off : Nat := 0
          while off + 8 <= sz do
            out := out.push (.instr (loadMem .w64 scratch0 scratch1 (Int.ofNat off)))
            out := out.push (.instr (storeMem .w64 scratch2 (Int.ofNat off) scratch0))
            off := off + 8
          if off + 4 <= sz then
            out := out.push (.instr (loadMem .w32 scratch0 scratch1 (Int.ofNat off)))
            out := out.push (.instr (storeMem .w32 scratch2 (Int.ofNat off) scratch0))
            off := off + 4
          if off + 2 <= sz then
            out := out.push (.instr (loadMem .w16 scratch0 scratch1 (Int.ofNat off)))
            out := out.push (.instr (storeMem .w16 scratch2 (Int.ofNat off) scratch0))
            off := off + 2
          if off < sz then
            out := out.push (.instr (loadMem .w8 scratch0 scratch1 (Int.ofNat off)))
            out := out.push (.instr (storeMem .w8 scratch2 (Int.ofNat off) scratch0))
          out := out.push (.instr (movRR64 .rax scratch2))
        else
          if eb0Sse then
            out := out.push (.instr (loadXmm (sz == 4) 0#5 scratch1 0))
          else
            out := out.push (.instr (loadMem .w64 .rax scratch1 0))
          if sz > 8 then
            let sse1 : X86VReg := if eb0Sse then 1#5 else 0#5
            let gpr1 : X86Gpr := if eb0Sse then .rax else .rdx
            if eb1Sse then
              out := out.push (.instr (loadXmm (sz - 8 == 4) sse1 scratch1 8))
            else
              out := out.push (.instr (loadMem .w64 gpr1 scratch1 8))
      | _ =>
        if fn.retTy.isFloat || fr.isFp v then
          out := out ++ loadFpPhys 0#5 (fpPhysOfVReg fr v)
        else
          out := out ++ loadPhys scratch0 (physOfVReg fr v)
      out := out ++ emitEpilogue fr fn
    | .jmp target args =>
      out := out ++ emitEdgeArgs fr (blockParams target) args
      if nextBlockId? != some target then
        out := out.push (.jmpLabel target)
    | .br cond tBlock tArgs fBlock fArgs _ =>
      let trueCond : Cond ←
        match fusedCmp? with
        | some (cc, lhs, rhs) =>
          let (rL, ldL) :=
            match physOfVReg fr lhs with
            | .gpr r => (r, #[])
            | .stack disp => (scratch0, #[MItem.instr (loadMem .w64 scratch0 .rbp disp)])
          out := out ++ ldL
          match blkConsts[rhs]? >>= fitsImm32 with
          | some imm =>
            out := out.push (.instr (.arithmetic (.cmp .b64 (.reg (.low rL) (.imm (i64OfInt imm))))))
          | none =>
            let (rR, ldR) :=
              match physOfVReg fr rhs with
              | .gpr r => (r, #[])
              | .stack disp => (scratch1, #[MItem.instr (loadMem .w64 scratch1 .rbp disp)])
            out := out ++ ldR
            out := out.push (.instr (.arithmetic (.cmp .b64 (.reg (.low rL) (.reg (.low rR))))))
          pure cc
        | none =>
          if fastOpt then
            match physOfVReg fr cond with
            | .gpr r =>
              out := out.push (.instr (.arithmetic (.test .b64 (.reg (.low r)) (.reg (.low r)))))
            | .stack disp =>
              out := out.push (.instr (loadMem .w64 scratch1 .rbp disp))
              out := out.push (.instr (.arithmetic (.test .b64 (.reg (.low scratch1)) (.reg (.low scratch1)))))
          else
            out := out ++ loadPhys scratch1 (physOfVReg fr cond)
            out := out.push (.instr (.arithmetic (.test .b64 (.reg (.low scratch1)) (.reg (.low scratch1)))))
          pure .notEqual
      let falseCond := invertCond trueCond
      if tArgs.isEmpty && fArgs.isEmpty then
        if nextBlockId? == some fBlock then
          out := out.push (.jccLabel trueCond tBlock)
        else if nextBlockId? == some tBlock then
          out := out.push (.jccLabel falseCond fBlock)
        else
          out := out.push (.jccLabel trueCond tBlock)
          out := out.push (.jmpLabel fBlock)
      else
        -- Split edge blocks for parallel block-arg moves
        let trueEdge := nextAuxLabel
        nextAuxLabel := nextAuxLabel + 1
        out := out.push (.jccLabel trueCond trueEdge)
        out := out ++ emitEdgeArgs fr (blockParams fBlock) fArgs
        out := out.push (.jmpLabel fBlock)
        out := out.push (.label trueEdge)
        out := out ++ emitEdgeArgs fr (blockParams tBlock) tArgs
        if nextBlockId? != some tBlock then
          out := out.push (.jmpLabel tBlock)

  return {
    name := fn.name
    symbol := fn.symbol
    exported := fn.exported
    secret := fn.secret
    items := out
    roStrings := strs
  }

end LeanSilicon.Target.X86_64
