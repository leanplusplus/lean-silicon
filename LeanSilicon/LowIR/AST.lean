/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
namespace LeanSilicon.LowIR

abbrev VReg := Nat
abbrev BlockId := Nat

inductive ValTy where
  | int
  | f64
  | f32
  /-- AAPCS64 Homogeneous Floating-point Aggregate of `count` `f64` lanes in `d0..d3`
      (`count = 2` for `CGPoint`/`CGSize`, `count = 4` for `CGRect`/`UIEdgeInsets`),
      represented in LowIR as a GPR pointer to `count * 8` bytes of `f64`s. -/
  | hfaF64 (count : Nat)
  /-- C99 unboxed scalar struct return (`_lean_ur_*`, `sizeBytes` bytes, align <= 8):
      - `hfaKind = 1`: AAPCS64 HFA of `hfaCount` (`1..4`) `f32` lanes (`s0..s3`)
      - `hfaKind = 2`: AAPCS64 HFA of `hfaCount` (`1..4`) `f64` lanes (`d0..d3`)
      - `hfaKind = 0`: non-HFA composite (`x0`/`x1` if `sizeBytes <= 16`, `x8` indirect on ARM64 if `> 16`)
      - `eb0Sse`, `eb1Sse`: SysV AMD64 eightbyte SSE classification when `sizeBytes <= 16`
        (`%rdi` hidden `sret` + `%rax = %rdi` on x86-64 when `sizeBytes > 16`).
      Represented in LowIR as a GPR pointer VReg to `sizeBytes` bytes of struct memory. -/
  | cStructRet (sizeBytes : Nat) (hfaKind : UInt8) (hfaCount : Nat)
      (eb0Sse : Bool) (eb1Sse : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq

def ValTy.isFloat : ValTy → Bool
  | .int | .hfaF64 _ | .cStructRet .. => false
  | .f64 | .f32 => true

def ValTy.hfaCount : ValTy → Nat
  | .hfaF64 n => n
  | _ => 0

inductive Width where
  | w8
  | w16
  | w32
  | w64
  | f32
  | f64
  deriving DecidableEq, Repr, Inhabited, BEq

def Width.bytes : Width → Nat
  | .w8 => 1
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8
  | .f32 => 4
  | .f64 => 8

def Width.isFloat : Width → Bool
  | .f32 | .f64 => true
  | _ => false

inductive BinOp where
  | add | sub | mul
  | udiv | sdiv | urem | srem
  | shl | lshr | ashr
  | and | or | xor
  | eq | ne
  | ult | ule | ugt | uge
  | slt | sle | sgt | sge
  | fadd64 | fsub64 | fmul64 | fdiv64
  | feq64 | fne64 | flt64 | fle64 | fgt64 | fge64
  | fadd32 | fsub32 | fmul32 | fdiv32
  | feq32 | fne32 | flt32 | fle32 | fgt32 | fge32
  deriving DecidableEq, Repr, Inhabited, BEq

def BinOp.isFloatOp : BinOp → Bool
  | .fadd64 | .fsub64 | .fmul64 | .fdiv64
  | .feq64 | .fne64 | .flt64 | .fle64 | .fgt64 | .fge64
  | .fadd32 | .fsub32 | .fmul32 | .fdiv32
  | .feq32 | .fne32 | .flt32 | .fle32 | .fgt32 | .fge32 => true
  | _ => false

def BinOp.resultIsFloat : BinOp → Bool
  | .fadd64 | .fsub64 | .fmul64 | .fdiv64
  | .fadd32 | .fsub32 | .fmul32 | .fdiv32 => true
  | _ => false

def BinOp.isDoit : BinOp → Bool
  | .udiv | .sdiv | .urem | .srem => false
  | op => !op.isFloatOp

def BinOp.isCompare : BinOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge | .slt | .sle | .sgt | .sge
  | .feq64 | .fne64 | .flt64 | .fle64 | .fgt64 | .fge64
  | .feq32 | .fne32 | .flt32 | .fle32 | .fgt32 | .fge32 => true
  | _ => false

inductive UnOp where
  | not
  | neg
  | zext (fromW : Width)
  | sext (fromW : Width)
  | trunc (toW : Width)
  | bswap16
  | bswap32
  | bswap64
  | fneg64 | fabs64 | fsqrt64
  | fneg32 | fabs32 | fsqrt32
  | f64ToF32 | f32ToF64
  | i64ToF64 | u64ToF64 | i64ToF32 | u64ToF32
  | f64ToI64 | f64ToU64 | f32ToI64 | f32ToU64
  | bitsToF64 | bitsToF32
  | f64ToBits | f32ToBits
  deriving DecidableEq, Repr, Inhabited, BEq

def UnOp.srcIsFloat : UnOp → Bool
  | .fneg64 | .fabs64 | .fsqrt64 | .fneg32 | .fabs32 | .fsqrt32
  | .f64ToF32 | .f32ToF64
  | .f64ToI64 | .f64ToU64 | .f32ToI64 | .f32ToU64
  | .f64ToBits | .f32ToBits => true
  | _ => false

def UnOp.dstIsFloat : UnOp → Bool
  | .fneg64 | .fabs64 | .fsqrt64 | .fneg32 | .fabs32 | .fsqrt32
  | .f64ToF32 | .f32ToF64
  | .i64ToF64 | .u64ToF64 | .i64ToF32 | .u64ToF32
  | .bitsToF64 | .bitsToF32 => true
  | _ => false

def UnOp.isDoit : UnOp → Bool
  | op => !op.srcIsFloat && !op.dstIsFloat

/-- Hardware memory barrier / synchronization fence kind. -/
inductive BarrierKind where
  /-- Full data memory barrier (`mfence` on x86-64, `dmb sy` on ARM64). -/
  | full
  /-- Full data synchronization barrier (`mfence` on x86-64, `dsb sy` on ARM64). -/
  | dsb
  /-- Instruction / speculation barrier (`lfence` on x86-64, `isb` on ARM64). -/
  | isb
  deriving DecidableEq, Repr, Inhabited

inductive Instr where
  | const (dst : VReg) (val : UInt64)
  /-- IEEE-754 floating-point constant (`f64` when `isF32 = false`, `f32` in low 32 bits when `isF32 = true`). -/
  | fconst (dst : VReg) (bits : UInt64) (isF32 : Bool := false)
  | copy (dst src : VReg)
  | bin (dst : VReg) (op : BinOp) (lhs rhs : VReg)
  | un (dst : VReg) (op : UnOp) (src : VReg)
  /-- Constant-time select: if `cond != 0` then `ifTrue` else `ifFalse`. -/
  | select (dst cond ifTrue ifFalse : VReg)
  | load (dst : VReg) (w : Width) (addr : VReg) (offset : Int32 := 0)
  | store (w : Width) (addr : VReg) (offset : Int32 := 0) (val : VReg)
  /-- Address of a local stack slot (`fn.stackSlots[slot]`). -/
  | stackAddr (dst : VReg) (slot : Nat)
  /-- Address of a module-level or external symbol (PC-relative / RIP-relative). -/
  | globalAddr (dst : VReg) (sym : String)
  /-- Address of a NUL-terminated string literal placed in `.rodata`. -/
  | strAddr (dst : VReg) (text : String)
  | call (dst : Option VReg) (sym : String) (args : Array VReg)
      (argTys : Array ValTy := #[]) (retTy : ValTy := .int)
  | callIndirect (dst : Option VReg) (fnPtr : VReg) (args : Array VReg)
      (argTys : Array ValTy := #[]) (retTy : ValTy := .int)
  /-- Constant-time value barrier: semantic identity, opaque to optimizers. -/
  | ctBarrier (dst src : VReg)
  /-- Explicit zeroization of `bytes` bytes at `addr + offset` (never dead-store eliminated). -/
  | memZero (addr : VReg) (bytes : Nat) (offset : Int32 := 0)
  /-- Atomic 32-bit memory subtract `*(uint32_t*)addr -= (uint32_t)val` (for MT Lean RC inc). -/
  | atomicSub32 (addr : VReg) (val : VReg)
  /-- Atomic 32-bit fetch-add: `old = *(uint32_t*)addr; *(uint32_t*)addr = old + (uint32_t)val; dst = zext(old)`. -/
  | atomicFetchAdd32 (dst : VReg) (addr : VReg) (val : VReg)
  /-- Atomic 32-bit exchange: `old = *(uint32_t*)addr; *(uint32_t*)addr = (uint32_t)val; dst = zext(old)`. -/
  | atomicXchg32 (dst : VReg) (addr : VReg) (val : VReg)
  /-- Volatile MMIO load (never CSE'd, DCE'd, or reordered by `LowIR.Opt`). -/
  | volatileLoad (dst : VReg) (w : Width) (addr : VReg) (offset : Int32 := 0)
  /-- Volatile MMIO store (never DCE'd or reordered by `LowIR.Opt`). -/
  | volatileStore (w : Width) (addr : VReg) (offset : Int32 := 0) (val : VReg)
  /-- Hardware memory barrier (`mfence`/`lfence` on x86-64, `dmb sy`/`dsb sy`/`isb` on ARM64). -/
  | memBarrier (kind : BarrierKind := .full)
  /-- Spin-loop CPU hint (`pause` on x86-64, `yield` on ARM64). -/
  | hwPause
  /-- Low-power wait-for-interrupt (`wfi` on ARM64, `pause` on x86-64). -/
  | hwWfi
  /-- Low-power wait-for-event (`wfe` on ARM64, `pause` on x86-64). -/
  | hwWfe
  /-- Send-event wakeup hint (`sev` on ARM64, `pause` on x86-64). -/
  | hwSev
  /-- Monotonic hardware cycle/counter read (`rdtsc` on x86-64, `mrs CNTPCT_EL0` on ARM64). -/
  | hwTimer (dst : VReg)
  /-- ARM64 system register read (`mrs dst, <15-bit sysreg>`). -/
  | armSysRegRead (dst : VReg) (sysreg : UInt16)
  /-- ARM64 system register write (`msr <15-bit sysreg>, src`). -/
  | armSysRegWrite (sysreg : UInt16) (src : VReg)
  /-- x86-64 CPUID leaf 1 ECX bit 30 check (1 if hardware RDRAND is present, else 0). -/
  | x86HasRdrand (dst : VReg)
  /-- x86-64 hardware `rdrand` draw: writes 64-bit word to `*(uint64_t*)outPtr` and sets `dst` to CF (1=ok, 0=retry). -/
  | x86RdrandTry (dst : VReg) (outPtr : VReg)
  /-- Unrecoverable trap (`ud2` / `brk`). -/
  | trap (reason : String)
  deriving Repr, Inhabited, BEq

def Instr.defReg? : Instr → Option VReg
  | .const d _ | .fconst d _ _ | .copy d _ | .bin d _ _ _ | .un d _ _ | .select d _ _ _
  | .load d _ _ _ | .volatileLoad d _ _ _ | .stackAddr d _ | .globalAddr d _ | .strAddr d _
  | .ctBarrier d _ | .atomicFetchAdd32 d _ _ | .atomicXchg32 d _ _
  | .hwTimer d | .armSysRegRead d _ | .x86HasRdrand d | .x86RdrandTry d _ => some d
  | .call d _ _ _ _ | .callIndirect d _ _ _ _ => d
  | .store .. | .volatileStore .. | .memZero .. | .atomicSub32 .. | .memBarrier ..
  | .hwPause | .hwWfi | .hwWfe | .hwSev | .armSysRegWrite .. | .trap .. => none

def Instr.useRegs : Instr → Array VReg
  | .const .. | .fconst .. | .stackAddr .. | .globalAddr .. | .strAddr ..
  | .memBarrier .. | .hwPause | .hwWfi | .hwWfe | .hwSev | .hwTimer .. | .armSysRegRead .. | .x86HasRdrand .. | .trap .. => #[]
  | .copy _ s | .un _ _ s | .ctBarrier _ s | .armSysRegWrite _ s => #[s]
  | .load _ _ a _ | .volatileLoad _ _ a _ | .memZero a _ _ | .x86RdrandTry _ a => #[a]
  | .bin _ _ l r | .atomicSub32 l r | .atomicFetchAdd32 _ l r | .atomicXchg32 _ l r => #[l, r]
  | .select _ c t f => #[c, t, f]
  | .store _ a _ v | .volatileStore _ a _ v => #[a, v]
  | .call _ _ args _ _ => args
  | .callIndirect _ fn args _ _ => #[fn] ++ args

def Instr.isCall : Instr → Bool
  | .call .. | .callIndirect .. => true
  | _ => false

inductive Term where
  | ret (val : Option VReg)
  | jmp (target : BlockId) (args : Array VReg)
  /-- Conditional branch on `cond != 0`. In `secret` functions, only branches explicitly
      marked `publicCond := true` (e.g., public buffer length loops) pass `Check`. -/
  | br (cond : VReg) (tBlock : BlockId) (tArgs : Array VReg)
       (fBlock : BlockId) (fArgs : Array VReg) (publicCond : Bool := false)
  deriving Repr, Inhabited, BEq

def Term.useRegs : Term → Array VReg
  | .ret none => #[]
  | .ret (some v) => #[v]
  | .jmp _ args => args
  | .br c _ ta _ fa _ => #[c] ++ ta ++ fa

def Term.succs : Term → Array BlockId
  | .ret _ => #[]
  | .jmp t _ => #[t]
  | .br _ t _ f _ _ => #[t, f]

structure Block where
  id : BlockId
  params : Array VReg := #[]
  instrs : Array Instr := #[]
  term : Term
  deriving Repr, Inhabited, BEq

structure StackSlot where
  id : Nat
  sizeBytes : Nat
  align : Nat := 8
  secret : Bool := false
  deriving Repr, Inhabited, BEq

/-- 64-bit absolute pointer relocation (`R_X86_64_64`) inside a static global's `init` bytes. -/
structure DataReloc where
  offset : Nat
  symbol : String
  addend : Int := 0
  deriving Repr, Inhabited, BEq

structure GlobalDef where
  name : String
  sizeBytes : Nat
  /-- If true, visible to the linker as a global symbol; otherwise local (`STB_LOCAL`). -/
  exported : Bool := false
  /-- If non-empty, placed in `.rodata` (if `readOnly` and no relocs) or `.data`; if empty, placed in `.bss`. -/
  init : ByteArray := ByteArray.empty
  readOnly : Bool := false
  align : Nat := 8
  /-- 64-bit pointer relocations inside `init` (e.g., static Lean ground objects / closures). -/
  relocs : Array DataReloc := #[]
  /-- Optional explicit Mach-O `(segName, sectName, flags)` placement (e.g. `__DATA,__mod_init_func`,
      `__DATA,__objc_data`, `__DATA,__objc_const`, `__DATA,__objc_classlist`, `__DATA,__objc_imageinfo`). -/
  section? : Option (String × String × Nat) := none
  deriving Inhabited

structure Func where
  name : String
  /-- External linker symbol name (defaults to `name`). -/
  symbol : String := name
  exported : Bool := true
  /-- Emit with `STB_WEAK` linkage in ELF64 so strong Lean `@[export]` definitions override cleanly. -/
  weak : Bool := false
  params : Array VReg := #[]
  /-- ABI value types for `params` (missing entries default to `.int`). -/
  paramTys : Array ValTy := #[]
  /-- ABI return value type (defaults to `.int`). -/
  retTy : ValTy := .int
  stackSlots : Array StackSlot := #[]
  blocks : Array Block
  secret : Bool := false
  /-- Parameter VRegs known to carry secret scalar values (seeded into `secretTaint` in `LowIR.Check`). -/
  secretParams : Array VReg := #[]
  /-- Parameter VRegs pointing to secret structs/buffers (`@&`; loads taint derived values). -/
  secretPtrParams : Array VReg := #[]
  noAlloc : Bool := false
  deriving Repr, Inhabited, BEq

def Func.paramTy (fn : Func) (i : Nat) : ValTy :=
  fn.paramTys.getD i .int

/-- Classify every `VReg` in `fn` as floating-point (`true`) or general-purpose integer (`false`).
    Fast-exits with all-`false` when the function contains no floating-point params, ops, or calls. -/
def Func.computeFpVRegs (fn : Func) : Array Bool := Id.run do
  let mut maxV : Nat := 0
  for p in fn.params do maxV := max maxV p
  for b in fn.blocks do
    for bp in b.params do maxV := max maxV bp
    for ins in b.instrs do
      if let some d := ins.defReg? then maxV := max maxV d
      for u in ins.useRegs do maxV := max maxV u
    for u in b.term.useRegs do maxV := max maxV u
  let n := maxV + 1
  let mut isFp : Array Bool := Array.replicate n false
  let mut anyFp := false
  let mark (arr : Array Bool) (v : VReg) : Array Bool × Bool :=
    if h : v < arr.size then
      if arr[v] then (arr, false) else (arr.set v true, true)
    else (arr, false)
  for pi in [0 : fn.params.size] do
    if (fn.paramTy pi).isFloat then
      let (a, c) := mark isFp fn.params[pi]!
      isFp := a; if c then anyFp := true
  for b in fn.blocks do
    for ins in b.instrs do
      let seed : Option VReg :=
        match ins with
        | .fconst d _ _ => some d
        | .bin d op _ _ => if op.resultIsFloat then some d else none
        | .un d op _ => if op.dstIsFloat then some d else none
        | .load d w _ _ => if w.isFloat then some d else none
        | .call (some d) _ _ _ rt => if rt.isFloat then some d else none
        | .callIndirect (some d) _ _ _ rt => if rt.isFloat then some d else none
        | _ => none
      if let some d := seed then
        let (a, c) := mark isFp d
        isFp := a; if c then anyFp := true
      -- Also seed from FP operand uses (e.g. store .f64/.f32, call argTys, bin/un FP uses)
      match ins with
      | .store w _ _ val =>
        if w.isFloat then
          let (a, c) := mark isFp val; isFp := a; if c then anyFp := true
      | .bin _ op l r =>
        if op.isFloatOp then
          let (a1, c1) := mark isFp l; isFp := a1; if c1 then anyFp := true
          let (a2, c2) := mark isFp r; isFp := a2; if c2 then anyFp := true
      | .un _ op s =>
        if op.srcIsFloat then
          let (a, c) := mark isFp s; isFp := a; if c then anyFp := true
      | .call _ _ args argTys _ =>
        for i in [0 : min args.size argTys.size] do
          if argTys[i]!.isFloat then
            let (a, c) := mark isFp args[i]!; isFp := a; if c then anyFp := true
      | .callIndirect _ _ args argTys _ =>
        for i in [0 : min args.size argTys.size] do
          if argTys[i]!.isFloat then
            let (a, c) := mark isFp args[i]!; isFp := a; if c then anyFp := true
      | _ => pure ()
    if fn.retTy.isFloat then
      if let .ret (some v) := b.term then
        let (a, c) := mark isFp v; isFp := a; if c then anyFp := true
  if !anyFp then return isFp
  -- Build dense blockId -> params lookup for edge propagation
  let mut maxBid : Nat := 0
  for b in fn.blocks do maxBid := max maxBid b.id
  let mut bParams : Array (Array VReg) := Array.replicate (maxBid + 1) #[]
  for b in fn.blocks do bParams := bParams.set! b.id b.params
  -- Fixed-point propagate FP class through copy, ctBarrier, select, and block-arg edges
  let mut changed := true
  for _ in [0 : 32] do
    if !changed then break
    changed := false
    for b in fn.blocks do
      for ins in b.instrs do
        match ins with
        | .copy d s | .ctBarrier d s =>
          if isFp.getD s false || isFp.getD d false then
            let (a1, c1) := mark isFp d; isFp := a1; if c1 then changed := true
            let (a2, c2) := mark isFp s; isFp := a2; if c2 then changed := true
        | .select d _ t f =>
          if isFp.getD d false || isFp.getD t false || isFp.getD f false then
            let (a1, c1) := mark isFp d; isFp := a1; if c1 then changed := true
            let (a2, c2) := mark isFp t; isFp := a2; if c2 then changed := true
            let (a3, c3) := mark isFp f; isFp := a3; if c3 then changed := true
        | _ => pure ()
      let propEdge (bid : BlockId) (args : Array VReg) (arr : Array Bool) : Array Bool × Bool := Id.run do
        let ps := bParams.getD bid #[]
        let mut a := arr
        let mut ch := false
        for i in [0 : min ps.size args.size] do
          let p := ps[i]!
          let x := args[i]!
          if a.getD p false || a.getD x false then
            let (a1, c1) := mark a p; a := a1; if c1 then ch := true
            let (a2, c2) := mark a x; a := a2; if c2 then ch := true
        return (a, ch)
      match b.term with
      | .jmp t args =>
        let (a, c) := propEdge t args isFp; isFp := a; if c then changed := true
      | .br _ tb ta fb fa _ =>
        let (a1, c1) := propEdge tb ta isFp; isFp := a1; if c1 then changed := true
        let (a2, c2) := propEdge fb fa isFp; isFp := a2; if c2 then changed := true
      | .ret _ => pure ()
  return isFp

structure Module where
  name : String
  globals : Array GlobalDef := #[]
  funcs : Array Func := #[]
  /-- Linker symbols of imported `@[secret]` declarations referenced by functions in this module. -/
  importedSecretCallees : Array String := #[]
  deriving Inhabited

end LeanSilicon.LowIR
