/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import Std.Data.HashMap
import LeanSilicon.LowIR.AST

/-!
  Direct `Mini.Program` JSON → `LeanSilicon.LowIR.Module` frontend.

  Compiles verified `Mini/` runtime programs (`alloc`, `free`, `number`, `array`,
  `small`, `hash`, `string`, `secret`, `map`, and platform shims) straight into `LowIR.Module`
  with ZERO C emission and ZERO Clang, supporting both x86-64 ELF64 and ARM64 ELF64/Mach-O64 backends.

  Features:
  - All 13 `Mini.Op`s (`add`, `sub`, `mul`, `div`, `shl`, `shr`, `and`, `or`, `xor`, `eq`, `ne`, `lt`, `le`)
  - All 7 `Mini.Expr`s (`lit`, `var`, `global`, `item`, `load`, `part`, `op`)
  - All 14 `Mini.Stmt`s (`set`, `setGlobal`, `setItem`, `store`, `storePart`, `branch`, `loop`,
    `call`, `callOther`, `outside`, `hide`, `keep`, `stop`, `give`)
  - Module globals & arrays lowered to local `.bss` `GlobalDef`s
  - Strict SSA construction with block parameters for `branch`/`loop` joins so `LowIR.Opt`
    optimizes all non-secret functions cleanly
  - `.hide` → `Instr.ctBarrier`, `.keep` → `Instr.ctBarrier` + `Instr.memBarrier .full`
  - Secret programs compiled with `Func.secret := true` (DOIT-only, caller-saved reg + frame zeroing)
  - Generic `.outside` lowering: C-string literals (`mini_cstr`), extern symbol addresses
    (`mini_extern_addr`), stack buffers (`mini_stack_alloc`), indirect calls (`mini_call`),
    hardware pause/timer/RNG intrinsics (`mini_hw_*`), trap (`mini_trap`), global-address
    out-param calls (`<fn>((size_t *)&<gvar>)`), plus standard Lean panic/finalizer patterns
  - Direct inlining of `<lean/lean.h>` `static inline` helpers invoked via `callOther`
    (`lean_inc`, `lean_inc_n`, `lean_dec`, `lean_dec_ref`, `lean_alloc_ctor`, `lean_alloc_sarray`,
    `lean_nat_add`, `lean_usize_to_nat`) so compiled objects link cleanly with zero C header glue
  - Exact C ABI narrow-width parameter/result casts derived from `seen` / `others` signatures
-/

namespace LeanSilicon.Frontend.MiniLower

open Lean (Json)
open LeanSilicon.LowIR

/-! ## 1. Mini AST Mirror & JSON Deserializer -/

inductive MiniOp where
  | add | sub | mul | div | shl | shr | and | or | xor
  | eq | ne | lt | le
  deriving Repr, DecidableEq, BEq

inductive MiniExpr where
  | lit (value : UInt64)
  | var (name : String)
  | global (name : String)
  | item (array : String) (i : MiniExpr)
  | load (address : MiniExpr)
  | part (bytes : Nat) (address : MiniExpr)
  | op (o : MiniOp) (a b : MiniExpr)
  deriving Repr

inductive MiniStmt where
  | set (name : String) (value : MiniExpr)
  | setGlobal (name : String) (value : MiniExpr)
  | setItem (array : String) (i value : MiniExpr)
  | store (address value : MiniExpr)
  | storePart (bytes : Nat) (address value : MiniExpr)
  | branch (condition : MiniExpr) (yes no : Array MiniStmt)
  | loop (condition : MiniExpr) (body : Array MiniStmt)
  | call (result : Option String) (function : String) (arguments : Array MiniExpr)
  | callOther (result : Option String) (function : String) (arguments : Array MiniExpr)
  | outside (result : Option String) (c : String)
  | hide (name : String)
  | keep (address : MiniExpr)
  | stop (why : String)
  | give (value : MiniExpr)
  deriving Repr

structure MiniSeen where
  result : String
  parameters : Array String
  deriving Repr

structure MiniFunction where
  name : String
  parameters : Array String
  body : Array MiniStmt
  seen : Option MiniSeen := none
  deriving Repr

structure MiniProgram where
  source : String
  isSecret : Bool := false
  globals : Array String := #[]
  arrays : Array (String × Nat) := #[]
  others : Array (String × MiniSeen) := #[]
  functions : Array MiniFunction := #[]
  deriving Repr

private def jGetField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

private def jGetStr (j : Json) (k : String) : Except String String := do
  let v ← jGetField j k
  v.getStr?

private def jGetOptStr (j : Json) (k : String) : Except String (Option String) := do
  let v ← jGetField j k
  if v.isNull then return none
  else return some (← v.getStr?)

private def jGetNat (j : Json) (k : String) : Except String Nat := do
  let v ← jGetField j k
  v.getNat?

private def jGetBool (j : Json) (k : String) : Except String Bool := do
  let v ← jGetField j k
  v.getBool?

private def jGetArr (j : Json) (k : String) : Except String (Array Json) := do
  let v ← jGetField j k
  v.getArr?

private def parseOp (s : String) : Except String MiniOp :=
  match s with
  | "add" => .ok .add | "sub" => .ok .sub | "mul" => .ok .mul | "div" => .ok .div
  | "shl" => .ok .shl | "shr" => .ok .shr | "and" => .ok .and | "or"  => .ok .or  | "xor" => .ok .xor
  | "eq"  => .ok .eq  | "ne"  => .ok .ne  | "lt"  => .ok .lt  | "le"  => .ok .le
  | other => .error s!"unknown Mini.Op: {other}"

private partial def parseExpr (j : Json) : Except String MiniExpr := do
  let k ← jGetStr j "k"
  match k with
  | "lit" =>
    let v ← jGetField j "v"
    let n ←
      match v.getStr? with
      | .ok s =>
        match s.toNat? with
        | some n => .ok n
        | none => .error s!"invalid Mini.Expr.lit uint64 string: {s}"
      | .error _ => v.getNat?
    return .lit (UInt64.ofNat n)
  | "var" => return .var (← jGetStr j "name")
  | "global" => return .global (← jGetStr j "name")
  | "item" =>
    let arr ← jGetStr j "array"
    let i ← parseExpr (← jGetField j "i")
    return .item arr i
  | "load" =>
    let addr ← parseExpr (← jGetField j "addr")
    return .load addr
  | "part" =>
    let bytes ← jGetNat j "bytes"
    let addr ← parseExpr (← jGetField j "addr")
    return .part bytes addr
  | "op" =>
    let o ← parseOp (← jGetStr j "o")
    let a ← parseExpr (← jGetField j "a")
    let b ← parseExpr (← jGetField j "b")
    return .op o a b
  | other => .error s!"unknown Mini.Expr kind: {other}"

private partial def parseStmt (j : Json) : Except String MiniStmt := do
  let k ← jGetStr j "k"
  match k with
  | "set" =>
    return .set (← jGetStr j "name") (← parseExpr (← jGetField j "val"))
  | "setGlobal" =>
    return .setGlobal (← jGetStr j "name") (← parseExpr (← jGetField j "val"))
  | "setItem" =>
    return .setItem (← jGetStr j "array") (← parseExpr (← jGetField j "i")) (← parseExpr (← jGetField j "val"))
  | "store" =>
    return .store (← parseExpr (← jGetField j "addr")) (← parseExpr (← jGetField j "val"))
  | "storePart" =>
    return .storePart (← jGetNat j "bytes") (← parseExpr (← jGetField j "addr")) (← parseExpr (← jGetField j "val"))
  | "branch" =>
    let cond ← parseExpr (← jGetField j "cond")
    let yes ← (← jGetArr j "yes").mapM parseStmt
    let no ← (← jGetArr j "no").mapM parseStmt
    return .branch cond yes no
  | "loop" =>
    let cond ← parseExpr (← jGetField j "cond")
    let body ← (← jGetArr j "body").mapM parseStmt
    return .loop cond body
  | "call" =>
    let res ← jGetOptStr j "res"
    let fn ← jGetStr j "fn"
    let args ← (← jGetArr j "args").mapM parseExpr
    return .call res fn args
  | "callOther" =>
    let res ← jGetOptStr j "res"
    let fn ← jGetStr j "fn"
    let args ← (← jGetArr j "args").mapM parseExpr
    return .callOther res fn args
  | "outside" =>
    let res ← jGetOptStr j "res"
    let c ← jGetStr j "c"
    return .outside res c
  | "hide" =>
    return .hide (← jGetStr j "name")
  | "keep" =>
    return .keep (← parseExpr (← jGetField j "addr"))
  | "stop" =>
    return .stop (← jGetStr j "why")
  | "give" =>
    return .give (← parseExpr (← jGetField j "val"))
  | other => .error s!"unknown Mini.Stmt kind: {other}"

private def parseSeen (j : Json) : Except String MiniSeen := do
  let result ← jGetStr j "result"
  let params ← (← jGetArr j "parameters").mapM Json.getStr?
  return { result, parameters := params }

private def parseFunction (j : Json) : Except String MiniFunction := do
  let name ← jGetStr j "name"
  let parameters ← (← jGetArr j "parameters").mapM Json.getStr?
  let body ← (← jGetArr j "body").mapM parseStmt
  let seenVal ← jGetField j "seen"
  let seen ← if seenVal.isNull then pure none else pure (some (← parseSeen seenVal))
  return { name, parameters, body, seen }

def parseProgramJson (text : String) : Except String MiniProgram := do
  let j ← Json.parse text
  let source ← jGetStr j "source"
  let isSecret ← match j.getObjVal? "secret" with
    | .ok v => v.getBool?
    | .error _ => pure false
  let globals ← (← jGetArr j "globals").mapM Json.getStr?
  let arrays ← (← jGetArr j "arrays").mapM fun item => do
    let pair ← item.getArr?
    if pair.size != 2 then throw "Mini.Program.arrays entry must be [name, size]"
    return (← pair[0]!.getStr?, ← pair[1]!.getNat?)
  let others ← (← jGetArr j "others").mapM fun item => do
    let pair ← item.getArr?
    if pair.size != 2 then throw "Mini.Program.others entry must be [name, seen]"
    return (← pair[0]!.getStr?, ← parseSeen pair[1]!)
  let functions ← (← jGetArr j "functions").mapM parseFunction
  return { source, isSecret, globals, arrays, others, functions }

/-! ## 2. SSA Lowering Engine (`MiniProgram` → `LowIR.Module`) -/

private structure LowerCtx where
  modPrefix : String
  isSecret : Bool
  fnSymMap : Std.HashMap String String
  globalSymMap : Std.HashMap String String
  othersMap : Std.HashMap String MiniSeen
  retType : Option String

private structure LowerState where
  nextReg : VReg := 0
  nextBid : BlockId := 0
  curBid : BlockId := 0
  curParams : Array VReg := #[]
  curInstrs : Array Instr := #[]
  blocks : Array Block := #[]
  stackSlots : Array StackSlot := #[]
  terminated : Bool := false
  env : Std.HashMap String VReg := {}

private abbrev LowerM := ReaderT LowerCtx (StateT LowerState (Except String))

private def freshReg : LowerM VReg := do
  let s ← get
  set { s with nextReg := s.nextReg + 1 }
  return s.nextReg

private def freshBid : LowerM BlockId := do
  let s ← get
  set { s with nextBid := s.nextBid + 1 }
  return s.nextBid

private def pushIns (ins : Instr) : LowerM Unit := do
  let s ← get
  if !s.terminated then
    set { s with curInstrs := s.curInstrs.push ins }

private def emitTerm (t : Term) : LowerM Unit := do
  let s ← get
  if !s.terminated then
    let blk : Block := { id := s.curBid, params := s.curParams, instrs := s.curInstrs, term := t }
    set { s with blocks := s.blocks.push blk, curInstrs := #[], curParams := #[], terminated := true }

private def startBlock (bid : BlockId) (params : Array VReg := #[]) : LowerM Unit := do
  let s ← get
  set { s with curBid := bid, curParams := params, curInstrs := #[], terminated := false }

private def emitConst (v : UInt64) : LowerM VReg := do
  let r ← freshReg; pushIns (.const r v); return r

private def emitBin (op : BinOp) (l r : VReg) : LowerM VReg := do
  let d ← freshReg; pushIns (.bin d op l r); return d

private def emitUn (op : UnOp) (x : VReg) : LowerM VReg := do
  let d ← freshReg; pushIns (.un d op x); return d

private def emitLoad (w : Width) (addr : VReg) (off : Int32 := 0) : LowerM VReg := do
  let d ← freshReg; pushIns (.load d w addr off); return d

private def emitStore (w : Width) (addr : VReg) (off : Int32) (val : VReg) : LowerM Unit :=
  pushIns (.store w addr off val)

private def emitGlobalAddr (sym : String) : LowerM VReg := do
  let d ← freshReg; pushIns (.globalAddr d sym); return d

private def emitStrAddr (text : String) : LowerM VReg := do
  let d ← freshReg; pushIns (.strAddr d text); return d

private def emitStackAlloc (sizeBytes : Nat) (align : Nat := 8) : LowerM VReg := do
  let s ← get
  let id := s.stackSlots.size
  set { s with stackSlots := s.stackSlots.push { id, sizeBytes, align, secret := false } }
  let d ← freshReg
  pushIns (.stackAddr d id)
  return d

private def emitCallR (sym : String) (args : Array VReg) : LowerM VReg := do
  let d ← freshReg; pushIns (.call (some d) sym args); return d

private def emitCallV (sym : String) (args : Array VReg) : LowerM Unit :=
  pushIns (.call none sym args)

private def lookupVar (name : String) : LowerM VReg := do
  let s ← get
  match s.env[name]? with
  | some v => return v
  | none => throw s!"MiniLower: undefined local variable '{name}'"

private def bindVar (name : String) (v : VReg) : LowerM Unit := do
  modify fun s => { s with env := s.env.insert name v }

private def lookupGlobalSym (name : String) : LowerM String := do
  let ctx ← read
  match ctx.globalSymMap[name]? with
  | some sym => return sym
  | none => throw s!"MiniLower: unknown global/array '{name}'"

private def widthOfBytes : Nat → Except String Width
  | 1 => .ok .w8
  | 2 => .ok .w16
  | 4 => .ok .w32
  | 8 => .ok .w64
  | n => .error s!"MiniLower: unsupported part width {n}"

private def binOpOfMini : MiniOp → BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .udiv
  | .shl => .shl | .shr => .lshr | .and => .and | .or  => .or | .xor => .xor
  | .eq  => .eq  | .ne  => .ne  | .lt  => .ult | .le  => .ule

private def narrowParamCast? (cTy : String) : Option UnOp :=
  match cTy.trimAscii.toString with
  | "uint8_t" | "unsigned char" | "bool" => some (.zext .w8)
  | "uint16_t" => some (.zext .w16)
  | "uint32_t" | "unsigned" => some (.zext .w32)
  | "int" => some (.sext .w32)
  | _ => none

private def narrowRetCast? (cTy : String) : Option UnOp :=
  match cTy.trimAscii.toString with
  | "uint8_t" | "unsigned char" | "bool" => some (.zext .w8)
  | "uint16_t" => some (.zext .w16)
  | "uint32_t" | "unsigned" => some (.zext .w32)
  | "int" => some (.sext .w32)
  | _ => none

private def narrowArgCast? (cTy : String) : Option UnOp :=
  match cTy.trimAscii.toString with
  | "uint8_t" | "unsigned char" | "bool" => some (.trunc .w8)
  | "uint16_t" => some (.trunc .w16)
  | "uint32_t" | "unsigned" => some (.trunc .w32)
  | "int" => some (.sext .w32)
  | _ => none

/-- Collect all local variable names modified anywhere in `stmts` (including `.hide`), deduplicated in order. -/
private partial def collectAssigned (stmts : Array MiniStmt) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let add (acc : Array String × Std.HashSet String) (n : String) : Array String × Std.HashSet String :=
    if acc.2.contains n then acc else (acc.1.push n, acc.2.insert n)
  let rec go (acc : Array String × Std.HashSet String) (ss : Array MiniStmt) :
      Array String × Std.HashSet String :=
    ss.foldl (fun a st =>
      match st with
      | .set n _ | .hide n => add a n
      | .call (some n) _ _ | .callOther (some n) _ _ | .outside (some n) _ => add a n
      | .branch _ y n => go (go a y) n
      | .loop _ b => go a b
      | _ => a) acc
  let (res, _) := go (out, seen) stmts
  return res

/-! ### Helper control-flow combinators for inlined `<lean/lean.h>` runtime primitives -/

private def emitIfDo (cond : VReg) (body : LowerM Unit) : LowerM Unit := do
  let bThen ← freshBid
  let bDone ← freshBid
  emitTerm (.br cond bThen #[] bDone #[] true)
  startBlock bThen
  body
  if !(← get).terminated then
    emitTerm (.jmp bDone #[])
  startBlock bDone

private def emitIfElseVoid (cond : VReg) (tBody eBody : LowerM Unit) : LowerM Unit := do
  let bThen ← freshBid
  let bElse ← freshBid
  let bDone ← freshBid
  emitTerm (.br cond bThen #[] bElse #[] true)
  startBlock bThen
  tBody
  if !(← get).terminated then emitTerm (.jmp bDone #[])
  startBlock bElse
  eBody
  if !(← get).terminated then emitTerm (.jmp bDone #[])
  startBlock bDone

private def emitIfElseVal (cond : VReg) (tBody eBody : LowerM VReg) : LowerM VReg := do
  let bThen ← freshBid
  let bElse ← freshBid
  let bDone ← freshBid
  let res ← freshReg
  emitTerm (.br cond bThen #[] bElse #[] true)
  startBlock bThen
  let tv ← tBody
  if !(← get).terminated then emitTerm (.jmp bDone #[tv])
  startBlock bElse
  let ev ← eBody
  if !(← get).terminated then emitTerm (.jmp bDone #[ev])
  startBlock bDone #[res]
  return res

private def emitInlineIsPtr (o : VReg) : LowerM VReg := do
  let bit ← emitBin .and o (← emitConst 1)
  emitBin .eq bit (← emitConst 0)

private def emitInlineIncRefN (o n : VReg) (checkHuge : Bool) : LowerM Unit := do
  let doFast : LowerM Unit := do
    let rcRaw ← emitLoad .w32 o 0
    let rc ← emitUn (.sext .w32) rcRaw
    let isSt ← emitBin .sgt rc (← emitConst 0)
    emitIfElseVoid isSt
      (do
        let rcNew ← emitBin .add rcRaw n
        emitStore .w32 o 0 rcNew)
      (do
        -- Unstuck multi-threaded: `(unsigned)rc > (unsigned)LEAN_RC_STICKY` (`0x90000000`)
        let isMt ← emitBin .ugt rcRaw (← emitConst 0x90000000)
        emitIfDo isMt do
          pushIns (.atomicSub32 o n))
  if checkHuge then
    let isHuge ← emitBin .ugt n (← emitConst 0x10000)
    emitIfElseVoid isHuge
      (emitCallV "lean_inc_ref_huge_n" #[o, n])
      doFast
  else
    doFast

private def emitInlineDecRef (o : VReg) (checkScalar : Bool) : LowerM Unit := do
  let body : LowerM Unit := do
    let rcRaw ← emitLoad .w32 o 0
    let rc ← emitUn (.sext .w32) rcRaw
    let gt1 ← emitBin .sgt rc (← emitConst 1)
    emitIfElseVoid gt1
      (do
        let rc1 ← emitBin .sub rc (← emitConst 1)
        emitStore .w32 o 0 rc1)
      (do
        let nz ← emitBin .ne rc (← emitConst 0)
        emitIfDo nz do
          emitCallV "lean_dec_ref_cold" #[o])
  if checkScalar then
    let isPtr ← emitInlineIsPtr o
    emitIfDo isPtr body
  else
    body

private def emitCheckedAdd (a b : VReg) : LowerM VReg := do
  let r ← emitBin .add a b
  let wrap ← emitBin .ult r a
  emitIfDo wrap do
    emitCallV "lean_internal_panic_overflow" #[]
    pushIns (.trap "add_overflow")
  return r

private def emitCheckedMul (a b : VReg) : LowerM VReg := do
  let r ← emitBin .mul a b
  let aNz ← emitBin .ne a (← emitConst 0)
  emitIfDo aNz do
    let q ← emitBin .udiv r a
    let bad ← emitBin .ne q b
    emitIfDo bad do
      emitCallV "lean_internal_panic_overflow" #[]
      pushIns (.trap "mul_overflow")
  return r

private def emitInlineUsizeToNat (n : VReg) : LowerM VReg := do
  let fits ← emitBin .ule n (← emitConst 0x7FFFFFFFFFFFFFFF)
  emitIfElseVal fits
    (do
      let sh ← emitBin .shl n (← emitConst 1)
      emitBin .or sh (← emitConst 1))
    (emitCallR "lean_big_usize_to_nat" #[n])

/-- Lower one `MiniExpr` to a `VReg`. -/
private partial def lowerExpr (e : MiniExpr) : LowerM VReg := do
  match e with
  | .lit v => emitConst v
  | .var name => lookupVar name
  | .global name =>
    let sym ← lookupGlobalSym name
    let addr ← emitGlobalAddr sym
    emitLoad .w64 addr 0
  | .item arr idx =>
    let i ← lowerExpr idx
    let sym ← lookupGlobalSym arr
    let base ← emitGlobalAddr sym
    let off ← emitBin .shl i (← emitConst 3)
    let addr ← emitBin .add base off
    emitLoad .w64 addr 0
  | .load addrExpr =>
    let addr ← lowerExpr addrExpr
    emitLoad .w64 addr 0
  | .part bytes addrExpr =>
    let w ← match widthOfBytes bytes with
      | .ok w => pure w
      | .error err => throw err
    let addr ← lowerExpr addrExpr
    emitLoad w addr 0
  | .op o a b =>
    let va ← lowerExpr a
    let vb ← lowerExpr b
    emitBin (binOpOfMini o) va vb

/-- Emit a noreturn terminator (`ret none` for void functions, `ret (some 0)` otherwise). -/
private def emitUnreachableRet : LowerM Unit := do
  let ctx ← read
  match ctx.retType with
  | some "void" => emitTerm (.ret none)
  | _ => emitTerm (.ret (some (← emitConst 0)))

/-- Parse a C string literal inside `"..."` handling standard escapes (`\"`, `\\`, `\n`, `\t`, `\r`). -/
private def unescapeCString (s : String) : String := Id.run do
  let chars := s.toList
  let mut out : List Char := []
  let mut i : Nat := 0
  while i < chars.length do
    let c := chars[i]!
    if c == '\\' && i + 1 < chars.length then
      let nxt := chars[i + 1]!
      let decoded := match nxt with
        | '"'  => '"'
        | '\\' => '\\'
        | 'n'  => '\n'
        | 'r'  => '\r'
        | 't'  => '\t'
        | _    => nxt
      out := decoded :: out
      i := i + 2
    else
      out := c :: out
      i := i + 1
  return String.ofList out.reverse

/-- Extract the content between the first `"` and last `"` of `s`. -/
private def extractQuoted? (s : String) : Option String :=
  let chars := s.toList
  let first? := chars.findIdx? (· == '"')
  let revLast? := chars.reverse.findIdx? (· == '"')
  match first?, revLast? with
  | some f, some rl =>
    let last := chars.length - 1 - rl
    if f < last then
      let inner := (chars.drop (f + 1)).take (last - f - 1)
      some (unescapeCString (String.ofList inner))
    else none
  | _, _ => none

/-- Lower a `MiniStmt.outside` snippet (generic runtime/ISA intrinsics + standard Lean patterns). -/
private def lowerOutside (res : Option String) (rawC : String) : LowerM Unit := do
  let c := rawC.trimAscii.toString
  if c == "lean_internal_panic_out_of_memory()" then
    emitCallV "lean_internal_panic_out_of_memory" #[]
    pushIns (.trap "oom")
    emitUnreachableRet
  else if c == "rt_free((void *)o)" then
    let o ← lookupVar "o"
    emitCallV "rt_free" #[o]
  else if c == "((void (*)(void *))mini_load(mini_load(o + 8)))((void *)mini_load(o + 16))" then
    let o ← lookupVar "o"
    let clsPtr ← emitLoad .w64 o 8
    let finFn ← emitLoad .w64 clsPtr 0
    let dataPtr ← emitLoad .w64 o 16
    pushIns (.callIndirect none finFn #[dataPtr])
  else if c == "mini_trap()" then
    pushIns (.trap "mini_trap")
    emitUnreachableRet
  else if c == "mini_hw_pause()" then
    pushIns .hwPause
  else if c == "mini_hw_ticks()" then
    pushIns (.memBarrier .isb)
    let t ← freshReg
    pushIns (.hwTimer t)
    if let some name := res then bindVar name t
  else if c == "mini_hw_has_rdrand()" then
    let r ← freshReg
    pushIns (.x86HasRdrand r)
    if let some name := res then bindVar name r
  else if c.startsWith "mini_hw_rdrand_try(" && c.endsWith ")" then
    let ptrVar := ((c.drop "mini_hw_rdrand_try(".length).dropEnd 1).toString.trimAscii.toString
    let ptrReg ← lookupVar ptrVar
    let cf ← freshReg
    pushIns (.x86RdrandTry cf ptrReg)
    if let some name := res then bindVar name cf
  else if c.startsWith "mini_cstr(" && c.endsWith ")" then
    match extractQuoted? c with
    | some msg =>
      let s ← emitStrAddr msg
      if let some name := res then bindVar name s
    | none => throw s!"MiniLower: malformed mini_cstr outside snippet: {c}"
  else if c.startsWith "mini_extern_addr(" && c.endsWith ")" then
    let sym := ((c.drop "mini_extern_addr(".length).dropEnd 1).toString.trimAscii.toString
    if sym.isEmpty then throw s!"MiniLower: empty symbol in mini_extern_addr: {c}"
    let a ← emitGlobalAddr sym
    if let some name := res then bindVar name a
  else if c.startsWith "mini_stack_alloc(" && c.endsWith ")" then
    let szStr := ((c.drop "mini_stack_alloc(".length).dropEnd 1).toString.trimAscii.toString
    match szStr.toNat? with
    | some n =>
      let a ← emitStackAlloc (max n 1) 8
      if let some name := res then bindVar name a
    | none => throw s!"MiniLower: invalid byte size in mini_stack_alloc: {c}"
  else if c.startsWith "mini_call(" && c.endsWith ")" then
    let inner := ((c.drop "mini_call(".length).dropEnd 1).toString.trimAscii.toString
    let parts := (inner.splitOn ",").map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
    match parts with
    | fnVar :: argVars =>
      let fnReg ← lookupVar fnVar
      let argRegs ← argVars.toArray.mapM lookupVar
      match res with
      | some name =>
        let d ← freshReg
        pushIns (.callIndirect (some d) fnReg argRegs)
        bindVar name d
      | none =>
        pushIns (.callIndirect none fnReg argRegs)
    | [] => throw s!"MiniLower: empty mini_call outside snippet: {c}"
  else if c.startsWith "lean_internal_panic(" && c.endsWith ")" then
    match extractQuoted? c with
    | some msg =>
      let s ← emitStrAddr msg
      emitCallV "lean_internal_panic" #[s]
      pushIns (.trap "panic")
      emitUnreachableRet
    | none => throw s!"MiniLower: malformed lean_internal_panic outside snippet: {c}"
  else if c.startsWith "lean_panic_fn((lean_object *)" && c.endsWith ")" then
    -- Pattern: `lean_panic_fn((lean_object *)<var>, lean_mk_string("<msg>"))`
    let afterPrefix := (c.drop "lean_panic_fn((lean_object *)".length).toString
    match afterPrefix.splitOn "," with
    | varPart :: restParts =>
      let varName := varPart.trimAscii.toString
      let msgPart := ",".intercalate restParts
      match extractQuoted? msgPart with
      | some msg =>
        let defVal ← lookupVar varName
        let cstr ← emitStrAddr msg
        let lstr ← emitCallR "lean_mk_string" #[cstr]
        let r ← emitCallR "lean_panic_fn" #[defVal, lstr]
        if let some name := res then bindVar name r
      | none => throw s!"MiniLower: malformed lean_panic_fn message in outside snippet: {c}"
    | [] => throw s!"MiniLower: malformed lean_panic_fn outside snippet: {c}"
  else if let [fnPart, rest] := c.splitOn "((size_t *)&" then
    -- Generic pattern: `<fn>((size_t *)&<gvar>)` passing address of a module global
    let fnName := fnPart.trimAscii.toString
    if !fnName.isEmpty && rest.endsWith ")" then
      let gname := (rest.dropEnd 1).toString.trimAscii.toString
      let gsym ← lookupGlobalSym gname
      let gaddr ← emitGlobalAddr gsym
      match res with
      | some name =>
        let r ← emitCallR fnName #[gaddr]
        bindVar name r
      | none =>
        emitCallV fnName #[gaddr]
    else
      throw s!"MiniLower: malformed global-address call outside snippet: {c}"
  else
    throw s!"MiniLower: unsupported Mini.Stmt.outside snippet: {c}"

/-- Lower a `MiniStmt.callOther`, inlining `<lean/lean.h>` `static inline` helpers and
    calling true external symbols with exact C ABI narrow-width casts. -/
private def lowerCallOther (res : Option String) (fnName : String) (args : Array MiniExpr) : LowerM Unit := do
  let argRegs ← args.mapM lowerExpr
  match fnName with
  | "lean_inc" =>
    if argRegs.size != 1 then throw "MiniLower: lean_inc expects 1 arg"
    let o := argRegs[0]!
    let isPtr ← emitInlineIsPtr o
    emitIfDo isPtr do
      emitInlineIncRefN o (← emitConst 1) false
  | "lean_inc_n" =>
    if argRegs.size != 2 then throw "MiniLower: lean_inc_n expects 2 args"
    let o := argRegs[0]!; let n := argRegs[1]!
    let isPtr ← emitInlineIsPtr o
    emitIfDo isPtr do
      emitInlineIncRefN o n true
  | "lean_dec" =>
    if argRegs.size != 1 then throw "MiniLower: lean_dec expects 1 arg"
    emitInlineDecRef argRegs[0]! true
  | "lean_dec_ref" =>
    if argRegs.size != 1 then throw "MiniLower: lean_dec_ref expects 1 arg"
    emitInlineDecRef argRegs[0]! false
  | "lean_alloc_ctor" =>
    if argRegs.size != 3 then throw "MiniLower: lean_alloc_ctor expects 3 args"
    let tag := argRegs[0]!; let numObjs := argRegs[1]!; let scalarSz := argRegs[2]!
    let objBytes ← emitCheckedMul (← emitConst 8) numObjs
    let sz0 ← emitCheckedAdd (← emitConst 8) objBytes
    let sz ← emitCheckedAdd sz0 scalarSz
    let szPlus7 ← emitBin .add sz (← emitConst 7)
    let sz1 ← emitBin .and szPlus7 (← emitConst 0xFFFFFFFFFFFFFFF8)
    let o ← emitCallR "lean_alloc_small_object_core" #[sz1]
    let needZeroPad ← emitBin .ugt sz1 sz
    emitIfDo needZeroPad do
      let lastOff ← emitBin .sub sz1 (← emitConst 8)
      let lastPtr ← emitBin .add o lastOff
      emitStore .w64 lastPtr 0 (← emitConst 0)
    emitStore .w32 o 0 (← emitConst 1)
    emitStore .w8 o 6 numObjs
    emitStore .w8 o 7 tag
    if let some name := res then bindVar name o
  | "lean_alloc_sarray" =>
    if argRegs.size != 3 then throw "MiniLower: lean_alloc_sarray expects 3 args"
    let elemSz := argRegs[0]!; let sz := argRegs[1]!; let cap := argRegs[2]!
    let tooBig ← emitBin .uge elemSz (← emitConst 128)
    emitIfDo tooBig do
      emitCallV "lean_internal_panic" #[← emitStrAddr "scalar array element size is larger than 2^7"]
      pushIns (.trap "sarray_elem_sz")
    let dataBytes ← emitCheckedMul elemSz cap
    let total ← emitCheckedAdd (← emitConst 24) dataBytes
    let o ← emitCallR "lean_alloc_object" #[total]
    emitStore .w32 o 0 (← emitConst 1)
    emitStore .w8 o 6 elemSz
    emitStore .w8 o 7 (← emitConst 248) -- LeanScalarArray
    emitStore .w64 o 8 sz
    emitStore .w64 o 16 cap
    if let some name := res then bindVar name o
  | "lean_usize_to_nat" =>
    if argRegs.size != 1 then throw "MiniLower: lean_usize_to_nat expects 1 arg"
    let r ← emitInlineUsizeToNat argRegs[0]!
    if let some name := res then bindVar name r
  | "lean_nat_add" =>
    if argRegs.size != 2 then throw "MiniLower: lean_nat_add expects 2 args"
    let a1 := argRegs[0]!; let a2 := argRegs[1]!
    let bothScalar ← emitBin .and (← emitBin .and a1 a2) (← emitConst 1)
    let r ← emitIfElseVal bothScalar
      (do
        let n1 ← emitBin .lshr a1 (← emitConst 1)
        let n2 ← emitBin .lshr a2 (← emitConst 1)
        let sum ← emitBin .add n1 n2
        emitInlineUsizeToNat sum)
      (emitCallR "lean_nat_big_add" #[a1, a2])
    if let some name := res then bindVar name r
  | _ =>
    let ctx ← read
    let seen? := ctx.othersMap[fnName]?
    let mut castArgs : Array VReg := #[]
    for i in [0 : argRegs.size] do
      let a := argRegs[i]!
      let castA ←
        match seen?.bind (fun s => s.parameters[i]? >>= narrowArgCast?) with
        | some op => emitUn op a
        | none => pure a
      castArgs := castArgs.push castA
    match res with
    | none => emitCallV fnName castArgs
    | some name =>
      let raw ← emitCallR fnName castArgs
      let final ←
        match seen?.bind (fun s => narrowRetCast? s.result) with
        | some op => emitUn op raw
        | none => pure raw
      bindVar name final

/-- Snapshot current SSA `VReg`s for an ordered list of variable names. -/
private def snapshotVars (names : Array String) : LowerM (Array VReg) := do
  let s ← get
  let mut out : Array VReg := Array.mkEmpty names.size
  for n in names do
    match s.env[n]? with
    | some v => out := out.push v
    | none => throw s!"MiniLower: variable '{n}' missing from SSA env"
  return out

private partial def lowerStmt (st : MiniStmt) : LowerM Unit := do
  if (← get).terminated then return
  match st with
  | .set name val =>
    let v ← lowerExpr val
    bindVar name v
  | .setGlobal name val =>
    let v ← lowerExpr val
    let sym ← lookupGlobalSym name
    let addr ← emitGlobalAddr sym
    emitStore .w64 addr 0 v
  | .setItem arr idx val =>
    let i ← lowerExpr idx
    let v ← lowerExpr val
    let sym ← lookupGlobalSym arr
    let base ← emitGlobalAddr sym
    let off ← emitBin .shl i (← emitConst 3)
    let addr ← emitBin .add base off
    emitStore .w64 addr 0 v
  | .store addrExpr valExpr =>
    let addr ← lowerExpr addrExpr
    let val ← lowerExpr valExpr
    emitStore .w64 addr 0 val
  | .storePart bytes addrExpr valExpr =>
    let w ← match widthOfBytes bytes with
      | .ok w => pure w
      | .error err => throw err
    let addr ← lowerExpr addrExpr
    let val ← lowerExpr valExpr
    emitStore w addr 0 val
  | .branch condExpr yesStmts noStmts =>
    let ctx ← read
    let cond ← lowerExpr condExpr
    let entryEnv := (← get).env
    let modified := (collectAssigned (yesStmts ++ noStmts)).filter (entryEnv.contains ·)
    let bYes ← freshBid
    let bNo ← freshBid
    let bJoin ← freshBid
    -- In `secret` functions, conditional `.branch` is forbidden (publicCond := false),
    -- so `LowIR.Check` rejects any secret-dependent branch automatically.
    let pubCond := !ctx.isSecret
    emitTerm (.br cond bYes #[] bNo #[] pubCond)

    startBlock bYes
    modify fun s => { s with env := entryEnv }
    for s in yesStmts do lowerStmt s
    let yesTerm := (← get).terminated
    if !yesTerm then
      let args ← snapshotVars modified
      emitTerm (.jmp bJoin args)

    startBlock bNo
    modify fun s => { s with env := entryEnv }
    for s in noStmts do lowerStmt s
    let noTerm := (← get).terminated
    if !noTerm then
      let args ← snapshotVars modified
      emitTerm (.jmp bJoin args)

    if yesTerm && noTerm then
      modify fun s => { s with terminated := true }
    else
      let mut joinParams : Array VReg := Array.mkEmpty modified.size
      let mut joinEnv := entryEnv
      for n in modified do
        let pv ← freshReg
        joinParams := joinParams.push pv
        joinEnv := joinEnv.insert n pv
      startBlock bJoin joinParams
      modify fun s => { s with env := joinEnv }
  | .loop condExpr bodyStmts =>
    let entryEnv := (← get).env
    let modified := (collectAssigned bodyStmts).filter (entryEnv.contains ·)
    let bHead ← freshBid
    let bBody ← freshBid
    let bExit ← freshBid
    let initArgs ← snapshotVars modified
    emitTerm (.jmp bHead initArgs)

    let mut headParams : Array VReg := Array.mkEmpty modified.size
    let mut headEnv := entryEnv
    for n in modified do
      let pv ← freshReg
      headParams := headParams.push pv
      headEnv := headEnv.insert n pv

    startBlock bHead headParams
    modify fun s => { s with env := headEnv }
    let cond ← lowerExpr condExpr
    -- In `Mini/Secret`, loops iterate strictly over public bounds (`Mini/Constant.lean` checked).
    emitTerm (.br cond bBody #[] bExit #[] true)

    startBlock bBody
    modify fun s => { s with env := headEnv }
    for s in bodyStmts do lowerStmt s
    if !(← get).terminated then
      let backArgs ← snapshotVars modified
      emitTerm (.jmp bHead backArgs)

    startBlock bExit
    modify fun s => { s with env := headEnv }
  | .call res fnName args =>
    let ctx ← read
    let sym ← match ctx.fnSymMap[fnName]? with
      | some s => pure s
      | none => throw s!"MiniLower: unknown internal Mini function '{fnName}'"
    let argRegs ← args.mapM lowerExpr
    match res with
    | none => emitCallV sym argRegs
    | some name =>
      let r ← emitCallR sym argRegs
      bindVar name r
  | .callOther res fnName args =>
    lowerCallOther res fnName args
  | .outside res c =>
    lowerOutside res c
  | .hide name =>
    let v ← lookupVar name
    let d ← freshReg
    pushIns (.ctBarrier d v)
    bindVar name d
  | .keep addrExpr =>
    let a ← lowerExpr addrExpr
    let keepReg ← freshReg
    pushIns (.ctBarrier keepReg a)
    pushIns (.memBarrier .full)
  | .stop why =>
    let s ← emitStrAddr why
    emitCallV "rt_stop" #[s]
    pushIns (.trap why)
    emitUnreachableRet
  | .give valExpr =>
    let ctx ← read
    let v ← lowerExpr valExpr
    match ctx.retType with
    | some "void" => emitTerm (.ret none)
    | some rty =>
      let out ← match narrowRetCast? rty with
        | some op => emitUn op v
        | none => pure v
      emitTerm (.ret (some out))
    | none => emitTerm (.ret (some v))

private def sanitizePrefix (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if c.isAlphanum then c else '_'

private def lowerFunction (prog : MiniProgram) (modPrefix : String)
    (fnSymMap globalSymMap : Std.HashMap String String)
    (othersMap : Std.HashMap String MiniSeen)
    (f : MiniFunction) : Except String LowIR.Func := do
  let sym := fnSymMap[f.name]?.getD f.name
  let exported := f.seen.isSome
  let nParams := f.parameters.size
  let paramVRegs := Array.range nParams
  let retType := f.seen.map (·.result)
  let ctx : LowerCtx := {
    modPrefix, isSecret := prog.isSecret, fnSymMap, globalSymMap, othersMap, retType
  }
  let initSt : LowerState := { nextReg := nParams, nextBid := 1, curBid := 0 }
  let build : LowerM Unit := do
    -- Bind incoming parameters (zero-/sign-extending narrow C ABI types on exported entrypoints)
    for i in [0 : nParams] do
      let pName := f.parameters[i]!
      let rawV := paramVRegs[i]!
      let v ←
        match f.seen.bind (fun s => s.parameters[i]? >>= narrowParamCast?) with
        | some op => emitUn op rawV
        | none => pure rawV
      bindVar pName v
    -- Initialize all non-parameter locals to a single shared `0` constant (matches `uint64_t x = 0;`)
    let allAssigned := collectAssigned f.body
    let extraLocals := allAssigned.filter (!f.parameters.contains ·)
    if !extraLocals.isEmpty then
      let z ← emitConst 0
      for loc in extraLocals do
        bindVar loc z
    for st in f.body do
      lowerStmt st
    if !(← get).terminated then
      match retType with
      | some "void" => emitTerm (.ret none)
      | _ => emitTerm (.ret (some (← emitConst 0)))
  let (_, finalSt) ← (build.run ctx).run initSt
  return {
    name := sym
    symbol := sym
    exported
    params := paramVRegs
    stackSlots := finalSt.stackSlots
    blocks := finalSt.blocks
    secret := prog.isSecret
    noAlloc := prog.isSecret
  }

/-- Lower a parsed `MiniProgram` into a `LeanSilicon.LowIR.Module` (target-independent:
    emits cleanly on both x86-64 ELF64 and ARM64 ELF64/Mach-O64).
    - `forceSecret`: overrides `prog.isSecret := true` (e.g. CLI `--secret`)
    - `renames`: optional symbol rename table for exported functions (e.g.
      `lean_nat_shiftl -> lean_nat_big_shiftl`, `lean_string_push -> lean_string_push_cold`
      for Lean 4.38+ compatibility). -/
def lowerMiniProgram (prog : MiniProgram) (forceSecret : Bool := false)
    (renames : Array (String × String) := #[]) : Except String LowIR.Module := do
  let prog := if forceSecret then { prog with isSecret := true } else prog
  let modPrefix := sanitizePrefix prog.source
  let mut renameMap : Std.HashMap String String := {}
  for (oldN, newN) in renames do
    renameMap := renameMap.insert oldN newN

  let mut globals : Array GlobalDef := #[]
  let mut globalSymMap : Std.HashMap String String := {}
  for g in prog.globals do
    let sym := s!"__mini_{modPrefix}_{g}"
    globalSymMap := globalSymMap.insert g sym
    globals := globals.push { name := sym, sizeBytes := 8, exported := false, align := 8 }
  for (arrName, count) in prog.arrays do
    let sym := s!"__mini_{modPrefix}_{arrName}"
    globalSymMap := globalSymMap.insert arrName sym
    globals := globals.push { name := sym, sizeBytes := count * 8, exported := false, align := 8 }

  let mut fnSymMap : Std.HashMap String String := {}
  for f in prog.functions do
    let sym :=
      if f.seen.isSome then renameMap[f.name]?.getD f.name
      else s!"__mini_{modPrefix}_{f.name}"
    fnSymMap := fnSymMap.insert f.name sym

  let mut othersMap : Std.HashMap String MiniSeen := {}
  for (nm, seen) in prog.others do
    othersMap := othersMap.insert nm seen

  let mut funcs : Array LowIR.Func := Array.mkEmpty prog.functions.size
  for f in prog.functions do
    let lf ← lowerFunction prog modPrefix fnSymMap globalSymMap othersMap f
    funcs := funcs.push lf

  return { name := s!"MiniLower.{modPrefix}", globals, funcs }

def compileMiniJsonToLowIR (jsonText : String) (forceSecret : Bool := false)
    (renames : Array (String × String) := #[]) : Except String LowIR.Module := do
  let prog ← parseProgramJson jsonText
  lowerMiniProgram prog forceSecret renames

end LeanSilicon.Frontend.MiniLower
