/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Lean
import LeanSilicon.LowIR.AST
import LeanSilicon.LowIR.Check
import LeanSilicon.Target.X86.ABI
import LeanSilicon.Target.X86.Lower
import LeanSilicon.Target.X86.Emit
import LeanSilicon.Target.ARM64.ABI
import LeanSilicon.Target.ARM64.Lower
import LeanSilicon.Target.ARM64.Emit
import LeanSilicon.Object.ELF64
import LeanSilicon.Object.MachO64
import LeanSilicon.Frontend.ImpureBridge
import LeanSilicon.Frontend.MiniLower
import LeanSilicon.Runtime.MiniRt
import LeanSilicon.Verify.X86Sim
import LeanSilicon.Verify.BoxedSim
import LeanSilicon.Verify.Arm64Sim
import LeanSilicon.Verify.CtEq4Proof
import LeanSilicon.Verify.Arm64CtEq4Proof
import LeanSilicon.Verify.Arm64ExclAtomicsProof
import LeanSilicon.Test.SecretFixtures
import LeanSilicon.Test.BoxedFixtures
import LeanSilicon.Test.FloatFixtures

namespace LeanSilicon.Test.Main

open Lean
open LeanSilicon.LowIR
open LeanSilicon.Target.X86_64
open LeanSilicon.Target.ARM64
open LeanSilicon.Object.ELF64
open LeanSilicon.Object.MachO64
open LeanSilicon.Frontend.ImpureBridge
open LeanSilicon.Frontend.MiniLower
open LeanSilicon.Runtime.MiniRt
open LeanSilicon.Verify.X86Sim
open LeanSilicon.Verify.BoxedSim
open LeanSilicon.Verify.Arm64Sim
open LeanSilicon.Test.Fixtures
open LeanSilicon.Test.BoxedFixtures
open LeanSilicon.Test.FloatFixtures

private def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<lean-silicon>"
    fileMap := FileMap.ofString ""
  }
  let state : Core.State := { env }
  match ← (x.run ctx state).toIO' with
  | .ok (a, _) => return a
  | .error e =>
    let msg ← e.toMessageData.toString
    throw <| IO.userError s!"CoreM error: {msg}"

private def assertEq (label : String) (got expected : UInt64) : IO Unit := do
  if got != expected then
    throw <| IO.userError s!"MISMATCH in {label}: got 0x{String.ofList (Nat.toDigits 16 got.toNat)}, expected 0x{String.ofList (Nat.toDigits 16 expected.toNat)}"

private def checkSecretRegsZeroed (label : String) (regs : _root_.X86.Regs) : IO Unit := do
  for r in LeanSilicon.Target.X86_64.secretClobberRegs do
    let v := regs.gpr.get r
    if v != 0#64 then
      throw <| IO.userError s!"SECRET REG LEAK in {label}: clobber register not zeroed (val={v})"

private def ctMemEqualLowIRFunc : LowIR.Func := {
  name := "silicon_ct_mem_eq"
  symbol := "silicon_ct_mem_eq"
  exported := true
  params := #[0, 1, 2]
  stackSlots := #[]
  secret := true
  noAlloc := true
  blocks := #[
    { id := 0, params := #[]
      instrs := #[.const 3 0, .const 4 0]
      term := .jmp 1 #[3, 4] },
    { id := 1, params := #[5, 6]
      instrs := #[.bin 7 .ult 5 2]
      term := .br 7 2 #[] 3 #[] true },
    { id := 2, params := #[]
      instrs := #[
        .bin 8 .add 0 5,
        .load 9 .w8 8 0,
        .bin 10 .add 1 5,
        .load 11 .w8 10 0,
        .bin 12 .xor 9 11,
        .bin 13 .or 6 12,
        .ctBarrier 14 13,
        .const 15 1,
        .bin 16 .add 5 15
      ]
      term := .jmp 1 #[16, 14] },
    { id := 3, params := #[]
      instrs := #[.const 17 0, .bin 18 .eq 6 17]
      term := .ret (some 18) }
  ]
}

private def secretStackWipeFunc : LowIR.Func := {
  name := "silicon_secret_stack_wipe"
  symbol := "silicon_secret_stack_wipe"
  exported := true
  params := #[0, 1, 2, 3]
  stackSlots := #[{ id := 0, sizeBytes := 32, align := 8, secret := true }]
  secret := true
  noAlloc := true
  blocks := #[{
    id := 0
    params := #[]
    instrs := #[
      .stackAddr 4 0,
      .store .w64 4 0 0,
      .store .w64 4 8 1,
      .store .w64 4 16 2,
      .store .w64 4 24 3,
      .load 5 .w64 4 0,
      .load 6 .w64 4 8,
      .load 7 .w64 4 16,
      .load 8 .w64 4 24,
      .bin 9 .xor 5 6,
      .bin 10 .xor 7 8,
      .bin 11 .xor 9 10,
      .ctBarrier 12 11,
      .memZero 4 32
    ]
    term := .ret (some 12)
  }]
}

private def compileCheckedEnvDecl (env : Environment) (dn : Name) : IO EmittedFunc := do
  let fn ← runCore env do
    match ← compileEnvDeclToLowIR dn with
    | .ok f => return f
    | .error e => throwError "ImpureBridge failed on {dn}: {e}"
  if dn == ``LeanSilicon.Test.Fixtures.ctEq4 then
    if reprStr fn != reprStr LeanSilicon.Verify.CtEq4Proof.ctEq4LowIR then
      throw <| IO.userError "DRIFT: live ImpureBridge LowIR for ctEq4 diverged from CtEq4Proof.ctEq4LowIR!"
    match compileFunc LeanSilicon.Verify.CtEq4Proof.ctEq4LowIR with
    | .error e => throw <| IO.userError s!"CtEq4Proof.ctEq4LowIR compile failed: {e}"
    | .ok provedEf =>
      let liveEf ← match compileFunc fn with
        | .ok e => pure e
        | .error e => throw <| IO.userError s!"compileFunc failed on {dn}: {e}"
      if liveEf.code != provedEf.code then
        throw <| IO.userError "DRIFT: live ctEq4 emitted bytes diverged from CtEq4Proof!"
    IO.println "  [PROOF-LOCK] live ImpureBridge ctEq4 LowIR & 222-byte .text == CtEq4Proof.ctEq4_compiled_bytes_correct"
  let errs := checkFunc fn
  if !errs.isEmpty then
    throw <| IO.userError s!"LowIR.Check failed on {dn}: {errs.map toString}"
  let ef ← match compileFunc fn with
    | .ok e => pure e
    | .error e => throw <| IO.userError s!"compileFunc failed on {dn}: {e}"
  let nInsns ← match checkEncodeRoundTrip ef with
    | .ok n => pure n
    | .error e => throw <| IO.userError e
  IO.println s!"  [LCNF->X86] {dn} ({ef.symbol}): {nInsns} insns, {ef.code.size} bytes, secret={ef.secret} -> X86.encodeDecodes OK"
  return ef

private def simCtEq4 (ef : EmittedFunc) : IO Unit := do
  let cases : Array (Array UInt64) := #[
    #[0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 2, 3, 4, 1, 2, 3, 4],
    #[0xdeadbeefcafebabe, 0x0123456789abcdef, 0xffffffffffffffff, 42,
      0xdeadbeefcafebabe, 0x0123456789abcdef, 0xffffffffffffffff, 42],
    #[1, 2, 3, 4, 1, 2, 3, 5],
    #[1, 2, 3, 4, 1, 2, 9, 4],
    #[0, 2, 3, 4, 1, 2, 3, 4],
    #[0xffffffffffffffff, 0, 0, 0, 0x7fffffffffffffff, 0, 0, 0]
  ]
  for args in cases do
    let expected := ctEq4 args[0]! args[1]! args[2]! args[3]! args[4]! args[5]! args[6]! args[7]!
    let (got, regs, _, _) ← match runFuncOnX86 ef args with
      | .ok r => pure r | .error e => throw <| IO.userError e
    assertEq "ctEq4" got expected
    checkSecretRegsZeroed "ctEq4" regs
  IO.println s!"  [RATTLE-SIM] ctEq4 (8 args incl. 2 SysV stack args): {cases.size}/{cases.size} PASS + caller-saved regs zeroed"

private def simSelectBit (ef : EmittedFunc) : IO Unit := do
  let cases : Array (UInt64 × UInt64 × UInt64) := #[
    (0, 0x1111, 0x2222),
    (1, 0x1111, 0x2222),
    (7, 0xdeadbeefcafebabe, 0x0123456789abcdef),
    (0, 0, 0xffffffffffffffff)
  ]
  for (b, x, y) in cases do
    let (got, regs, _, _) ← match runFuncOnX86 ef #[b, x, y] with
      | .ok r => pure r | .error e => throw <| IO.userError e
    assertEq "selectBit" got (selectBit b x y)
    checkSecretRegsZeroed "selectBit" regs
  IO.println "  [RATTLE-SIM] selectBit: 4/4 PASS + caller-saved regs zeroed"

private def simSelectMask (ef : EmittedFunc) : IO Unit := do
  let cases : Array (UInt64 × UInt64 × UInt64) := #[
    (0, 0xaaaabbbbccccdddd, 0x1234567890abcdef),
    (0xffffffffffffffff, 0xaaaabbbbccccdddd, 0x1234567890abcdef)
  ]
  for (m, x, y) in cases do
    let (got, regs, _, _) ← match runFuncOnX86 ef #[m, x, y] with
      | .ok r => pure r | .error e => throw <| IO.userError e
    assertEq "selectMask" got (selectMask m x y)
    checkSecretRegsZeroed "selectMask" regs
  IO.println "  [RATTLE-SIM] selectMask: 2/2 PASS + caller-saved regs zeroed"

private def simCarryOf (ef : EmittedFunc) : IO Unit := do
  let cases : Array (UInt64 × UInt64) := #[
    (0, 0), (0xffffffffffffffff, 1),
    (0x8000000000000000, 0x8000000000000000),
    (0x123456789abcdef0, 0xfedcba9876543210)
  ]
  for (a, b) in cases do
    let s := a + b
    let (got, regs, _, _) ← match runFuncOnX86 ef #[a, b, s] with
      | .ok r => pure r | .error e => throw <| IO.userError e
    assertEq "carryOf" got (carryOf a b s)
    checkSecretRegsZeroed "carryOf" regs
  IO.println "  [RATTLE-SIM] carryOf: 4/4 PASS + caller-saved regs zeroed"

private def simMix64 (ef : EmittedFunc) : IO Unit := do
  let cases : Array (UInt64 × UInt64 × UInt64) := #[
    (0, 0, 0), (1, 2, 3), (0xdeadbeef, 0xcafebabe, 0x1337),
    (0xffffffffffffffff, 0x8000000000000001, 42)
  ]
  for (a, b, c) in cases do
    let (got, _, _, _) ← match runFuncOnX86 ef #[a, b, c] with
      | .ok r => pure r | .error e => throw <| IO.userError e
    assertEq "mix64" got (mix64 a b c)
  IO.println "  [RATTLE-SIM] mix64: 4/4 PASS"

private def testStackWipe : IO EmittedFunc := do
  let wipeErrs := checkFunc secretStackWipeFunc
  if !wipeErrs.isEmpty then throw <| IO.userError s!"wipe check failed: {wipeErrs.map toString}"
  let wipeEf ← match compileFunc secretStackWipeFunc with
    | .ok e => pure e | .error e => throw <| IO.userError e
  let _ ← match checkEncodeRoundTrip wipeEf with | .ok n => pure n | .error e => throw <| IO.userError e
  IO.println s!"  [LOWIR->X86] {wipeEf.name}: {wipeEf.insns.size} insns, {wipeEf.code.size} bytes, secret=true -> X86.encodeDecodes OK"
  let (gotWipe1, wipeRegs1, wipeMem1, _) ← match runFuncOnX86 wipeEf #[0x1111222233334444, 0x5555666677778888, 0x9999aaaabbbbcccc, 0xddddeeeeffff0001] with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "secretStackWipe(S1)" gotWipe1 (0x1111222233334444 ^^^ 0x5555666677778888 ^^^ 0x9999aaaabbbbcccc ^^^ 0xddddeeeeffff0001)
  checkSecretRegsZeroed "secretStackWipe(S1)" wipeRegs1
  let (gotWipe2, wipeRegs2, wipeMem2, _) ← match runFuncOnX86 wipeEf #[0xfedcba9876543210, 0x0123456789abcdef, 0xa5a5a5a55a5a5a5a, 0x3c3c3c3cc3c3c3c3] with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "secretStackWipe(S2)" gotWipe2 (0xfedcba9876543210 ^^^ 0x0123456789abcdef ^^^ 0xa5a5a5a55a5a5a5a ^^^ 0x3c3c3c3cc3c3c3c3)
  checkSecretRegsZeroed "secretStackWipe(S2)" wipeRegs2
  let rspRet := wipeRegs1.gpr.get .rsp
  -- Full stack non-interference: every byte below rspRet must be byte-for-byte identical across S1 vs S2
  for off in [8:512] do
    let a := rspRet - BitVec.ofNat 64 off
    let b1 := wipeMem1 a
    let b2 := wipeMem2 a
    if b1 != b2 then
      throw <| IO.userError s!"SECRET STACK RESIDUE LEAK in secretStackWipe at [rsp-{off}]: S1={b1}, S2={b2}"
  -- Also verify the local secret buffer region below saved rbp/callee-saved slots is explicitly all-zero
  for off in [40:128] do
    let b := wipeMem1 (rspRet - BitVec.ofNat 64 off)
    if b != 0#8 then
      throw <| IO.userError s!"NON-ZERO LOCAL FRAME BYTE in secretStackWipe at [rsp-{off}]: byte={b}"
  IO.println "  [RATTLE-SIM] secretStackWipe: PASS + 0 secret stack residue (non-interference + all-zero local frame) + caller-saved regs zeroed"
  return wipeEf

private def simIterMix (ef : EmittedFunc) : IO Unit := do
  let cases : Array (UInt64 × UInt64) := #[
    (0xcbf29ce484222325, 0),
    (0xcbf29ce484222325, 1),
    (0xcbf29ce484222325, 8),
    (0x123456789abcdef0, 16)
  ]
  for (acc, n) in cases do
    let (got, _, _, _) ← match runFuncOnX86 ef #[acc, n] with
      | .ok r => pure r | .error e => throw <| IO.userError e
    assertEq "iterMix" got (iterMix acc n)
  IO.println s!"  [RATTLE-SIM] iterMix (Lean LCNF loop): {cases.size}/{cases.size} PASS"

private def testCtMemEq : IO EmittedFunc := do
  let errs := checkFunc ctMemEqualLowIRFunc
  if !errs.isEmpty then throw <| IO.userError s!"ctMemEq check failed: {errs.map toString}"
  let ctMemEqEf ← match compileFunc ctMemEqualLowIRFunc with
    | .ok e => pure e | .error e => throw <| IO.userError e
  let _ ← match checkEncodeRoundTrip ctMemEqEf with | .ok n => pure n | .error e => throw <| IO.userError e
  IO.println s!"  [LOWIR->X86] {ctMemEqEf.name}: {ctMemEqEf.insns.size} insns, {ctMemEqEf.code.size} bytes, secret=true -> X86.encodeDecodes OK"
  let bufA : BitVec 64 := 0x500000#64
  let bufB : BitVec 64 := 0x501000#64
  let data1 := ByteArray.mk #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  let data2 := ByteArray.mk #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,99]
  let memEq := writeBytesAt (writeBytesAt (fun _ => 0#8) bufA data1) bufB data1
  let (rEq, regsEq, _, stepsEq) ← match runFuncOnX86 ctMemEqEf #[bufA.toNat.toUInt64, bufB.toNat.toUInt64, 16] memEq with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "ct_mem_eq (equal)" rEq 1
  checkSecretRegsZeroed "ct_mem_eq" regsEq
  let memNe := writeBytesAt (writeBytesAt (fun _ => 0#8) bufA data1) bufB data2
  let (rNe, regsNe, _, stepsNe) ← match runFuncOnX86 ctMemEqEf #[bufA.toNat.toUInt64, bufB.toNat.toUInt64, 16] memNe with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "ct_mem_eq (unequal)" rNe 0
  checkSecretRegsZeroed "ct_mem_eq" regsNe
  if stepsEq != stepsNe then
    throw <| IO.userError s!"TIMING LEAK in ct_mem_eq: equal={stepsEq} steps, unequal={stepsNe} steps"
  IO.println s!"  [RATTLE-SIM] silicon_ct_mem_eq: PASS (equal={stepsEq} steps, unequal={stepsNe} steps — exact constant step count!)"
  return ctMemEqEf

private def testLeakyGate (env : Environment) : IO EmittedFunc := do
  let leakyFn ← runCore env do
    match ← compileEnvDeclToLowIR ``LeanSilicon.Test.Fixtures.leakyBranch with
    | .ok f => return f
    | .error e => throwError "ImpureBridge failed on leakyBranch: {e}"
  let leakyErrs := checkFunc { leakyFn with secret := true }
  if leakyErrs.isEmpty then
    throw <| IO.userError "FAIL: LowIR.Check failed to reject secret-dependent branch in leakyBranch!"
  IO.println s!"  [CT-GATE]   leakyBranch marked secret -> REJECTED cleanly ({leakyErrs[0]!})"
  match compileFunc leakyFn with
  | .ok e => return e
  | .error e => throw <| IO.userError e

private def testBoxedModule (boxedEnv : Environment) : IO Unit := do
  IO.println "=== lean-silicon Phase 2: General Boxed Lean 4 Suite ==="
  let lowMod ← runCore boxedEnv do
    match ← compileModuleToLowIR `LeanSilicon.Test.BoxedFixtures #[] with
    | .ok m => return m
    | .error e => throwError "compileModuleToLowIR failed: {e}"
  let modErrs := checkModule lowMod
  if !modErrs.isEmpty then
    throw <| IO.userError s!"LowIR.Check failed on BoxedFixtures: {modErrs.map toString}"
  let mut emitted : Array EmittedFunc := #[]
  for fn in lowMod.funcs do
    let ef ← match compileFunc fn with
      | .ok e => pure e
      | .error e => throw <| IO.userError s!"compileFunc failed on {fn.name}: {e}"
    let _ ← match checkEncodeRoundTrip ef with
      | .ok n => pure n
      | .error e => throw <| IO.userError s!"round-trip failed on {fn.name}: {e}"
    emitted := emitted.push ef
  let boxedObj := emitObject lowMod.globals emitted
  IO.FS.writeBinFile "build/lean_silicon_boxed.o" boxedObj
  IO.println s!"  [MOD->ELF64] LeanSilicon.Test.BoxedFixtures: {emitted.size} funcs, {lowMod.globals.size} globals -> build/lean_silicon_boxed.o ({boxedObj.size} bytes, all X86.encodeDecodes OK)"

  let se0 ← match linkForSim lowMod.globals emitted with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"linkForSim failed: {e}"
  let initSym := LeanSilicon.Frontend.LeanCompat.moduleInitFnName boxedEnv `LeanSilicon.Test.BoxedFixtures
  let (initRes, se1, initSteps) ← match callSymOnX86 se0 initSym #[1] with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"BoxedSim init failed: {e}"
  -- Release the returned IO.Result.ok(Unit) object
  let seInit := LeanSilicon.Verify.BoxedSim.simDecObj se1 initRes
  if seInit.liveAllocs != 0 then
    throw <| IO.userError s!"MEMORY LEAK after {initSym}: liveAllocs={seInit.liveAllocs}"
  IO.println s!"  [BOXED-SIM]  {initSym}(1): OK ({initSteps} steps, liveAllocs=0)"

  let symOf (dn : Name) : String := LeanSilicon.Frontend.LeanCompat.symbolNameOf boxedEnv dn
  let mut se := seInit
  let mut totalSteps : Nat := initSteps

  let runCase (label : String) (dn : Name) (args : Array UInt64) (expected : UInt64)
      (curSe : SimEnv) (maxSteps : Nat := 200000) : IO (SimEnv × Nat) := do
    let sym := symOf dn
    let (got, se', st) ← match callSymOnX86 curSe sym args maxSteps with
      | .ok r => pure r
      | .error e => throw <| IO.userError s!"BoxedSim failed on {label} ({sym}): {e}"
    assertEq label got expected
    if se'.liveAllocs != 0 then
      throw <| IO.userError s!"MEMORY LEAK after {label}: liveAllocs={se'.liveAllocs} (allocs={se'.totalAllocs}, frees={se'.totalFrees})"
    return (se', st)

  -- 1. List + FBIP reset/reuse
  for n in #[0, 1, 10, 25] do
    let (se', st) ← runCase s!"testListFbip({n})" ``LeanSilicon.Test.BoxedFixtures.testListFbip #[n] (testListFbip n) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testListFbip (List build + FBIP reverse + sum): 4/4 PASS, liveAllocs=0"

  -- 2. Recursive BST IntTree ADT
  for n in #[0, 1, 7, 15] do
    let (se', st) ← runCase s!"testTree({n})" ``LeanSilicon.Test.BoxedFixtures.testTree #[n] (testTree n) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testTree (recursive IntTree BST + FBIP + sum): 4/4 PASS, liveAllocs=0"

  -- 3. Higher-order closures (pap, lean_apply_1/2, lambdas)
  for n in #[0, 5, 10] do
    let (se', st) ← runCase s!"testClosures({n})" ``LeanSilicon.Test.BoxedFixtures.testClosures #[n] (testClosures n) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testClosures (pap + lean_apply_1/2 + listMap + foldl1): 3/3 PASS, liveAllocs=0"

  -- 4. Heap-boxed UInt64 + Option (UInt64 × UInt64)
  for (a, b) in #[(100, 0), (12345, 67), (0xffffffffffffffff, 1000)] do
    let (se', st) ← runCase s!"testBoxedOption({a},{b})" ``LeanSilicon.Test.BoxedFixtures.testBoxedOption #[a, b] (testBoxedOption a b) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testBoxedOption (heap-boxed UInt64 + Option Prod): 3/3 PASS, liveAllocs=0"

  -- 5. Nat arithmetic & recursion
  for (a, b) in #[(100, 7), (42, 42), (5, 12)] do
    let (se', st) ← runCase s!"testNatOps({a},{b})" ``LeanSilicon.Test.BoxedFixtures.testNatOps #[a, b] (testNatOps a b) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testNatOps (fibNat + factNat + div/mod/cmp/bitwise): 3/3 PASS, liveAllocs=0"

  -- 6. Dynamic Array (push, growth, uget, shared COW set)
  for n in #[0, 1, 8, 12] do
    let (se', st) ← runCase s!"testArrayOps({n})" ``LeanSilicon.Test.BoxedFixtures.testArrayOps #[n] (testArrayOps n) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testArrayOps (Array push + growth + uget + shared COW set): 4/4 PASS, liveAllocs=0"

  -- 7. String (SimpleGroundExpr literals, append, eq, push, length, utf8ByteSize)
  for flag in #[0, 1] do
    let (se', st) ← runCase s!"testStringOps({flag})" ``LeanSilicon.Test.BoxedFixtures.testStringOps #[flag] (testStringOps flag) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testStringOps (SimpleGroundExpr String + append/eq/push/len): 2/2 PASS, liveAllocs=0"

  -- 8. ByteArray (empty, push, growth, size, uget)
  for n in #[0, 12, 32] do
    let (se', st) ← runCase s!"testByteArray({n})" ``LeanSilicon.Test.BoxedFixtures.testByteArray #[n] (testByteArray n) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  testByteArray (ByteArray push + growth + uget): 3/3 PASS, liveAllocs=0"

  -- 9. Persistent globals + IO monad (void RealWorld stripping)
  for x in #[0, 100] do
    let (se', st) ← runCase s!"testGlobalsFn({x})" ``LeanSilicon.Test.BoxedFixtures.testGlobalsFn #[x] (testGlobalsFn x) se
    se := se'; totalSteps := totalSteps + st
  -- 10. Stack-allocated `PackedPair` (0 heap allocs!) & `for`/`let mut` loop tuples (`lean-silicon#9`)
  for fn in lowMod.funcs do
    if fn.name == "LeanSilicon.Test.BoxedFixtures.testPackedPair" ||
       fn.name == "LeanSilicon.Test.BoxedFixtures.testPackedPairFlag" then
      if LeanSilicon.Frontend.LeanCompat.hasStackLocalSupport then
        if fn.stackSlots.isEmpty then
          throw <| IO.userError s!"EXPECTED stackSlots > 0 for {fn.name}, got 0"
        let hasHeapAlloc := fn.blocks.any fun b => b.instrs.any fun i =>
          match i with | .call _ "lean_alloc_object" _ _ _ => true | _ => false
        if hasHeapAlloc then
          throw <| IO.userError s!"EXPECTED 0 lean_alloc_object calls in {fn.name}"
  for (x, y) in #[(10, 7), (0x12345678, 0x9abcdef0)] do
    let allocs0 := se.totalAllocs
    let (se', st) ← runCase s!"testPackedPair({x},{y})" ``LeanSilicon.Test.BoxedFixtures.testPackedPair #[x, y] (testPackedPair x y) se
    if LeanSilicon.Frontend.LeanCompat.hasStackLocalSupport && se'.totalAllocs != allocs0 then
      throw <| IO.userError s!"EXPECTED 0 heap allocs for testPackedPair({x},{y}), got {se'.totalAllocs - allocs0}"
    se := se'; totalSteps := totalSteps + st
    let allocsF0 := se.totalAllocs
    let (seF, stF) ← runCase s!"testPackedPairFlag({x},{y})" ``LeanSilicon.Test.BoxedFixtures.testPackedPairFlag #[x, y] (testPackedPairFlag x y) se
    if LeanSilicon.Frontend.LeanCompat.hasStackLocalSupport && seF.totalAllocs != allocsF0 then
      throw <| IO.userError s!"EXPECTED 0 heap allocs for testPackedPairFlag({x},{y}), got {seF.totalAllocs - allocsF0}"
    se := seF; totalSteps := totalSteps + stF
  for n in #[0, 1, 10] do
    let (se', st) ← runCase s!"testTupleLoopBoxes({n})" ``LeanSilicon.Test.BoxedFixtures.testTupleLoopBoxes #[n] (testTupleLoopBoxes n) se
    se := se'; totalSteps := totalSteps + st
  for (n, x, y) in #[(0, 5, 9), (8, 5, 9)] do
    let (se', st) ← runCase s!"testPackedPairLoop({n},{x},{y})" ``LeanSilicon.Test.BoxedFixtures.testPackedPairLoop #[n, x, y] (testPackedPairLoop n x y) se
    se := se'; totalSteps := totalSteps + st
  IO.println "  [BOXED-SIM]  PackedPair (0 heap allocs!) + PackedPairFlag (0 heap allocs!) + tupleLoopBoxes + PackedPairLoop: PASS, liveAllocs=0"
  let ioSym := symOf ``LeanSilicon.Test.BoxedFixtures.ioCompute
  let tagged10 : UInt64 := ((10 : UInt64) <<< 1) ||| 1
  let (ioRes, seIo1, stIo) ← match callSymOnX86 se ioSym #[tagged10] 200000 with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"BoxedSim failed on ioCompute(10): {e}"
  let ioTag := (seIo1.mem.getD (ioRes + 7) 0).toNat
  let ioValTagged := LeanSilicon.Verify.BoxedSim.fmReadU64LE seIo1.mem (ioRes + 8)
  let expectedIoNat := fibNat 10 + listSum smallList
  let expectedIoTagged : UInt64 := (UInt64.ofNat expectedIoNat <<< 1) ||| 1
  assertEq "ioCompute(10).tag" (UInt64.ofNat ioTag) 0
  assertEq "ioCompute(10).val" ioValTagged expectedIoTagged
  let seIo2 := LeanSilicon.Verify.BoxedSim.simDecObj seIo1 ioRes
  if seIo2.liveAllocs != 0 then
    throw <| IO.userError s!"MEMORY LEAK after ioCompute(10): liveAllocs={seIo2.liveAllocs}"
  se := seIo2; totalSteps := totalSteps + stIo
  IO.println s!"  [BOXED-SIM]  testGlobalsFn & ioCompute (persistent globals + IO monad): 3/3 PASS, liveAllocs=0"
  IO.println s!"  [BOXED-SIM]  TOTAL: {totalSteps} formal X86 steps, {se.totalAllocs} heap allocs, {se.totalFrees} frees, liveAllocs={se.liveAllocs}"

private def checkArmSecretRegsZeroed (label : String) (regs : Array UInt64) : IO Unit := do
  -- x1..x17 MUST be zeroed; x18 is Apple/Android platform reg (checked preserved by Arm64Sim)
  for i in [1 : 18] do
    if regs[i]! != 0 then
      throw <| IO.userError s!"ARM64 SECRET REG LEAK in {label}: x{i} = 0x{String.ofList (Nat.toDigits 16 regs[i]!.toNat)}"

/-- `build/<stem>.o`, or `build/<stem>_v80.o` for `--march armv8.0-a`. -/
private def armObjPath (arch : ArmArch) (stem : String) : String :=
  match arch with
  | .lse => s!"build/{stem}.o"
  | .armv80 => s!"build/{stem}_v80.o"

private def unwrapArm (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw <| IO.userError e

private def testArm64SecretWipeAndCt (seSec : ArmSimEnv) : IO Unit := do
  let wArgs1 : Array UInt64 := #[0x1111222233334444, 0x5555666677778888, 0x9999aaaabbbbcccc, 0xddddeeeeffff0001]
  let wArgs2 : Array UInt64 := #[0xfedcba9876543210, 0x0123456789abcdef, 0xa5a5a5a55a5a5a5a, 0x3c3c3c3cc3c3c3c3]
  let (gw1, rw1, seW1, _) ← unwrapArm (callSymOnArm64 seSec "silicon_secret_stack_wipe" wArgs1)
  assertEq "arm64 secretStackWipe(S1)" gw1 (wArgs1[0]! ^^^ wArgs1[1]! ^^^ wArgs1[2]! ^^^ wArgs1[3]!)
  checkArmSecretRegsZeroed "arm64 secretStackWipe(S1)" rw1
  let (gw2, rw2, seW2, _) ← unwrapArm (callSymOnArm64 seSec "silicon_secret_stack_wipe" wArgs2)
  assertEq "arm64 secretStackWipe(S2)" gw2 (wArgs2[0]! ^^^ wArgs2[1]! ^^^ wArgs2[2]! ^^^ wArgs2[3]!)
  checkArmSecretRegsZeroed "arm64 secretStackWipe(S2)" rw2
  let spBase : UInt64 := 0x7FFF0000
  for off in [1:256] do
    let a := spBase - UInt64.ofNat off
    if seW1.mem.getD a 0 != seW2.mem.getD a 0 then
      throw <| IO.userError s!"ARM64 SECRET STACK RESIDUE LEAK at [sp-{off}]"

  let bufA : UInt64 := 0x500000
  let bufB : UInt64 := 0x501000
  let d1 := ByteArray.mk #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  let d2 := ByteArray.mk #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,99]
  let seEq := { seSec with mem := LeanSilicon.Verify.Arm64Sim.fmWriteBytes (LeanSilicon.Verify.Arm64Sim.fmWriteBytes seSec.mem bufA d1) bufB d1 }
  let (rEq, regsEq, _, stEq) ← unwrapArm (callSymOnArm64 seEq "silicon_ct_mem_eq" #[bufA, bufB, 16])
  assertEq "arm64 ct_mem_eq(eq)" rEq 1
  checkArmSecretRegsZeroed "arm64 ct_mem_eq" regsEq
  let seNe := { seSec with mem := LeanSilicon.Verify.Arm64Sim.fmWriteBytes (LeanSilicon.Verify.Arm64Sim.fmWriteBytes seSec.mem bufA d1) bufB d2 }
  let (rNe, regsNe, _, stNe) ← unwrapArm (callSymOnArm64 seNe "silicon_ct_mem_eq" #[bufA, bufB, 16])
  assertEq "arm64 ct_mem_eq(ne)" rNe 0
  checkArmSecretRegsZeroed "arm64 ct_mem_eq" regsNe
  if stEq != stNe then
    throw <| IO.userError s!"ARM64 TIMING LEAK in ct_mem_eq: eq={stEq}, ne={stNe}"
  IO.println s!"  [DEEPMIND-ARM64] secret kernels (ctEq4, selectBit, iterMix, stackWipe, ct_mem_eq={stEq} steps): PASS + x1..x17 zeroed + x18 preserved + 0 stack residue"

private def testArm64Secret (env : Environment) (arch : ArmArch := .lse) : IO Unit := do
  IO.println "=== lean-silicon Phase 2b: Native ARM64 Suite (DeepMind arm64-semantics) ==="
  let decls : Array Name := #[
    ``LeanSilicon.Test.Fixtures.ctEq4,
    ``LeanSilicon.Test.Fixtures.selectBit,
    ``LeanSilicon.Test.Fixtures.selectMask,
    ``LeanSilicon.Test.Fixtures.carryOf,
    ``LeanSilicon.Test.Fixtures.mix64,
    ``LeanSilicon.Test.Fixtures.iterMix,
    ``LeanSilicon.Test.Fixtures.VaultKey.ctEq,
    ``LeanSilicon.Test.Fixtures.checkVaultPin
  ]
  let mut secretArmFuncs : Array EmittedArmFunc := #[]
  for dn in decls do
    let fn ← runCore env do
      match ← compileEnvDeclToLowIR dn with
      | .ok f => return f
      | .error e => throwError "ImpureBridge failed on {dn}: {e}"
    let errs := checkFunc fn
    if !errs.isEmpty then
      throw <| IO.userError s!"LowIR.Check failed on {dn}: {errs.map toString}"
    let ef ← unwrapArm (compileArmFunc fn arch)
    if dn == ``LeanSilicon.Test.Fixtures.ctEq4 then
      let gotWords := ef.insns.toList.map (·.word)
      if gotWords != LeanSilicon.Verify.Arm64CtEq4Proof.ctEq4ArmWords then
        throw <| IO.userError "DRIFT: live ARM64 ctEq4 words diverged from Arm64CtEq4Proof!"
      IO.println "  [ARM64-PROOF-LOCK] live ImpureBridge ctEq4 -> 248-byte A64 == Arm64CtEq4Proof.ctEq4_arm64_compiled_bytes_correct"
    else if dn == ``LeanSilicon.Test.Fixtures.selectBit then
      if reprStr fn != reprStr LeanSilicon.Verify.Arm64CtEq4Proof.selectBitLowIR then
        throw <| IO.userError "DRIFT: live ImpureBridge selectBit LowIR diverged from Arm64CtEq4Proof!"
      if ef.insns.toList.map (·.word) != LeanSilicon.Verify.Arm64CtEq4Proof.selectBitArmWords then
        throw <| IO.userError "DRIFT: live ARM64 selectBit words diverged from Arm64CtEq4Proof!"
      IO.println "  [ARM64-PROOF-LOCK] live ImpureBridge selectBit -> 204-byte A64 == Arm64CtEq4Proof.selectBit_arm64_compiled_bytes_correct"
    else if dn == ``LeanSilicon.Test.Fixtures.selectMask then
      if reprStr fn != reprStr LeanSilicon.Verify.Arm64CtEq4Proof.selectMaskLowIR then
        throw <| IO.userError "DRIFT: live ImpureBridge selectMask LowIR diverged from Arm64CtEq4Proof!"
      if ef.insns.toList.map (·.word) != LeanSilicon.Verify.Arm64CtEq4Proof.selectMaskArmWords then
        throw <| IO.userError "DRIFT: live ARM64 selectMask words diverged from Arm64CtEq4Proof!"
      IO.println "  [ARM64-PROOF-LOCK] live ImpureBridge selectMask -> 140-byte A64 == Arm64CtEq4Proof.selectMask_arm64_compiled_bytes_correct"
    secretArmFuncs := secretArmFuncs.push ef
  let wipeArmEf ← unwrapArm (compileArmFunc secretStackWipeFunc arch)
  let ctMemArmEf ← unwrapArm (compileArmFunc ctMemEqualLowIRFunc arch)
  secretArmFuncs := secretArmFuncs ++ #[wipeArmEf, ctMemArmEf]

  let demoArmMachO := emitArm64MachO #[] secretArmFuncs (.macos 14 0)
  let demoArmElf := emitArm64Object #[] secretArmFuncs
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_demo_arm64") demoArmMachO
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_demo_arm64_elf") demoArmElf
  let leakyArmFn ← runCore env do
    match ← compileEnvDeclToLowIR ``LeanSilicon.Test.Fixtures.leakyBranch with
    | .ok f => return f
    | .error e => throwError "ImpureBridge failed on leakyBranch: {e}"
  let leakyArmEf ← unwrapArm (compileArmFunc leakyArmFn arch)
  let leakyArmElf := emitArm64Object #[] #[leakyArmEf]
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_leaky_arm64_elf") leakyArmElf
  IO.println s!"  [ARM64-OBJ]   wrote demo Mach-O ({demoArmMachO.size} B), demo ELF64 ({demoArmElf.size} B), leaky ELF64 ({leakyArmElf.size} B) — all Arm64.decode OK"

  let seSec ← unwrapArm (linkArmForSim #[] secretArmFuncs)
  let symOf (dn : Name) : String := LeanSilicon.Frontend.LeanCompat.symbolNameOf env dn

  -- Real SiloEl2-pattern @[secret] + @* stack-allocated VaultKey constant-step & stack-wipe check
  let pinGood : Array UInt64 := #[0x53494C4F5F4B4559, 0x323032365F454C32, 0x41524D36345F5049, 0x58454C5F50524F21]
  let pinBad  : Array UInt64 := #[0x1111111111111111, 0x2222222222222222, 0x3333333333333333, 0x4444444444444444]
  let pinSym := symOf ``LeanSilicon.Test.Fixtures.checkVaultPin
  let (pgRes, pgRegs, sePg, pgSteps) ← unwrapArm (callSymOnArm64 seSec pinSym pinGood)
  assertEq "arm64 checkVaultPin(good)" pgRes 1
  checkArmSecretRegsZeroed "arm64 checkVaultPin(good)" pgRegs
  let (pbRes, pbRegs, sePb, pbSteps) ← unwrapArm (callSymOnArm64 seSec pinSym pinBad)
  assertEq "arm64 checkVaultPin(bad)" pbRes 0
  checkArmSecretRegsZeroed "arm64 checkVaultPin(bad)" pbRegs
  if pgSteps != pbSteps then
    throw <| IO.userError s!"ARM64 TIMING LEAK in checkVaultPin: good={pgSteps}, bad={pbSteps}"
  for off in [1:256] do
    let a := (0x7FFF0000 : UInt64) - UInt64.ofNat off
    if sePg.mem.getD a 0 != sePb.mem.getD a 0 then
      throw <| IO.userError s!"ARM64 VAULT STACK RESIDUE LEAK at [sp-{off}]"
  IO.println s!"  [DEEPMIND-ARM64] checkVaultPin (@[secret] @* VaultKey): PASS (match={pgSteps} steps == mismatch={pbSteps} steps, x1..x17 zeroed, x18 preserved, 0 stack residue)"

  let ctCases : Array (Array UInt64) := #[
    #[1, 2, 3, 4, 1, 2, 3, 4],
    #[0xdeadbeefcafebabe, 0x0123456789abcdef, 0xffffffffffffffff, 42,
      0xdeadbeefcafebabe, 0x0123456789abcdef, 0xffffffffffffffff, 42],
    #[1, 2, 3, 4, 1, 2, 3, 5],
    #[1, 2, 3, 4, 1, 2, 9, 4]
  ]
  for args in ctCases do
    let (got, regs, _, _) ← unwrapArm (callSymOnArm64 seSec (symOf ``LeanSilicon.Test.Fixtures.ctEq4) args)
    assertEq "arm64 ctEq4" got (ctEq4 args[0]! args[1]! args[2]! args[3]! args[4]! args[5]! args[6]! args[7]!)
    checkArmSecretRegsZeroed "arm64 ctEq4" regs

  let (gSel, rSel, _, _) ← unwrapArm (callSymOnArm64 seSec (symOf ``LeanSilicon.Test.Fixtures.selectBit) #[1, 0x1111, 0x2222])
  assertEq "arm64 selectBit" gSel 0x1111
  checkArmSecretRegsZeroed "arm64 selectBit" rSel
  let (gIter, _, _, _) ← unwrapArm (callSymOnArm64 seSec (symOf ``LeanSilicon.Test.Fixtures.iterMix) #[0xcbf29ce484222325, 16])
  assertEq "arm64 iterMix(16)" gIter (iterMix 0xcbf29ce484222325 16)
  testArm64SecretWipeAndCt seSec

private def testArm64Boxed (env : Environment) (arch : ArmArch := .lse) : IO Unit := do
  let symOf (dn : Name) : String := LeanSilicon.Frontend.LeanCompat.symbolNameOf env dn
  let lowMod ← runCore env do
    match ← compileModuleToLowIR `LeanSilicon.Test.BoxedFixtures #[] with
    | .ok m => return m
    | .error e => throwError "compileModuleToLowIR failed: {e}"
  let mut armBoxed : Array EmittedArmFunc := #[]
  for fn in lowMod.funcs do
    let ef ← unwrapArm (compileArmFunc fn arch)
    armBoxed := armBoxed.push ef
  let boxedMachO := emitArm64MachO lowMod.globals armBoxed (.macos 14 0)
  let boxedIosMachO := emitArm64MachO lowMod.globals armBoxed (.ios 16 0)
  let boxedElf := emitArm64Object lowMod.globals armBoxed
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_boxed_arm64") boxedMachO
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_boxed_ios") boxedIosMachO
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_boxed_arm64_elf") boxedElf
  IO.println s!"  [ARM64-OBJ]   BoxedFixtures: {armBoxed.size} funcs, {lowMod.globals.size} globals -> macOS Mach-O ({boxedMachO.size} B), iOS Mach-O ({boxedIosMachO.size} B), AArch64 ELF64 ({boxedElf.size} B)"

  let seB0 ← unwrapArm (linkArmForSim lowMod.globals armBoxed)
  let initSym := LeanSilicon.Frontend.LeanCompat.moduleInitFnName env `LeanSilicon.Test.BoxedFixtures
  let (initRes, _, seB1, initSteps) ← unwrapArm (callSymOnArm64 seB0 initSym #[1])
  let mut seB := LeanSilicon.Verify.Arm64Sim.simDecObj seB1 initRes
  if seB.liveAllocs != 0 then
    throw <| IO.userError s!"ARM64 MEMORY LEAK after {initSym}: liveAllocs={seB.liveAllocs}"
  let mut totalSteps := initSteps

  let runArmCase (label : String) (dn : Name) (args : Array UInt64) (expected : UInt64)
      (cur : ArmSimEnv) : IO (ArmSimEnv × Nat) := do
    let (got, _, se', st) ← unwrapArm (callSymOnArm64 cur (symOf dn) args 250000)
    assertEq label got expected
    if se'.liveAllocs != 0 then
      throw <| IO.userError s!"ARM64 MEMORY LEAK after {label}: liveAllocs={se'.liveAllocs}"
    return (se', st)

  let armCases : Array (String × Name × Array UInt64 × UInt64) := #[
    ("arm64 testListFbip(25)",          ``LeanSilicon.Test.BoxedFixtures.testListFbip,    #[25],          testListFbip 25),
    ("arm64 testTree(15)",              ``LeanSilicon.Test.BoxedFixtures.testTree,        #[15],          testTree 15),
    ("arm64 testClosures(10)",          ``LeanSilicon.Test.BoxedFixtures.testClosures,    #[10],          testClosures 10),
    ("arm64 testBoxedOption(100,0)",    ``LeanSilicon.Test.BoxedFixtures.testBoxedOption, #[100, 0],      testBoxedOption 100 0),
    ("arm64 testBoxedOption(12345,67)", ``LeanSilicon.Test.BoxedFixtures.testBoxedOption, #[12345, 67],   testBoxedOption 12345 67),
    ("arm64 testNatOps(100,7)",         ``LeanSilicon.Test.BoxedFixtures.testNatOps,      #[100, 7],      testNatOps 100 7),
    ("arm64 testNatOps(42,42)",         ``LeanSilicon.Test.BoxedFixtures.testNatOps,      #[42, 42],      testNatOps 42 42),
    ("arm64 testArrayOps(12)",          ``LeanSilicon.Test.BoxedFixtures.testArrayOps,    #[12],          testArrayOps 12),
    ("arm64 testStringOps(0)",          ``LeanSilicon.Test.BoxedFixtures.testStringOps,   #[0],           testStringOps 0),
    ("arm64 testStringOps(1)",          ``LeanSilicon.Test.BoxedFixtures.testStringOps,   #[1],           testStringOps 1),
    ("arm64 testByteArray(32)",         ``LeanSilicon.Test.BoxedFixtures.testByteArray,   #[32],          testByteArray 32),
    ("arm64 testGlobalsFn(100)",        ``LeanSilicon.Test.BoxedFixtures.testGlobalsFn,   #[100],         testGlobalsFn 100),
    ("arm64 testTupleLoopBoxes(10)",    ``LeanSilicon.Test.BoxedFixtures.testTupleLoopBoxes, #[10],       testTupleLoopBoxes 10),
    ("arm64 testPackedPairLoop(8,5,9)", ``LeanSilicon.Test.BoxedFixtures.testPackedPairLoop, #[8, 5, 9],  testPackedPairLoop 8 5 9)
  ]
  for (lbl, dn, args, exp) in armCases do
    let (se', st) ← runArmCase lbl dn args exp seB
    seB := se'; totalSteps := totalSteps + st
  for (x, y) in #[(10, 7), (0x12345678, 0x9abcdef0)] do
    let a0 := seB.totalAllocs
    let (se', st) ← runArmCase s!"arm64 testPackedPair({x},{y})" ``LeanSilicon.Test.BoxedFixtures.testPackedPair #[x, y] (testPackedPair x y) seB
    if LeanSilicon.Frontend.LeanCompat.hasStackLocalSupport && se'.totalAllocs != a0 then
      throw <| IO.userError s!"ARM64 EXPECTED 0 heap allocs for testPackedPair({x},{y}), got {se'.totalAllocs - a0}"
    seB := se'; totalSteps := totalSteps + st
    let af0 := seB.totalAllocs
    let (seF, stF) ← runArmCase s!"arm64 testPackedPairFlag({x},{y})" ``LeanSilicon.Test.BoxedFixtures.testPackedPairFlag #[x, y] (testPackedPairFlag x y) seB
    if LeanSilicon.Frontend.LeanCompat.hasStackLocalSupport && seF.totalAllocs != af0 then
      throw <| IO.userError s!"ARM64 EXPECTED 0 heap allocs for testPackedPairFlag({x},{y}), got {seF.totalAllocs - af0}"
    seB := seF; totalSteps := totalSteps + stF

  let (ioRes, _, seIo1, stIo) ← unwrapArm (callSymOnArm64 seB (symOf ``LeanSilicon.Test.BoxedFixtures.ioCompute) #[((10 : UInt64) <<< 1) ||| 1] 250000)
  assertEq "arm64 ioCompute(10).tag" (UInt64.ofNat (seIo1.mem.getD (ioRes + 7) 0).toNat) 0
  assertEq "arm64 ioCompute(10).val" (LeanSilicon.Verify.Arm64Sim.fmReadU64LE seIo1.mem (ioRes + 8)) ((UInt64.ofNat (fibNat 10 + listSum smallList) <<< 1) ||| 1)
  seB := LeanSilicon.Verify.Arm64Sim.simDecObj seIo1 ioRes
  if seB.liveAllocs != 0 then
    throw <| IO.userError s!"ARM64 MEMORY LEAK after ioCompute(10): liveAllocs={seB.liveAllocs}"
  totalSteps := totalSteps + stIo
  IO.println s!"  [DEEPMIND-ARM64] BoxedFixtures ({armCases.size + 1}/{armCases.size + 1} PASS): {totalSteps} formal Arm64 steps, {seB.totalAllocs} heap allocs, {seB.totalFrees} frees, liveAllocs={seB.liveAllocs}"

private def testFloatSuite (env : Environment) (arch : ArmArch := .lse) : IO Unit := do
  IO.println "=== Float / Float32 / FloatArray Verification (Rattle x86-64 SSE2 + DeepMind ARM64 FP) ==="
  -- 1. x86-64 Rattle SSE2 formal simulation on standalone FP functions
  let f64ArithEf ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.f64Arith
  let f64CmpEf   ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.f64CmpMask
  let f32RtEf    ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.f32RoundTrip
  let u64HiEf    ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.u64HighBitToF64Bits
  let clampU64Ef ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.f64ClampUInt64
  let clampI64Ef ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.f64ClampInt64
  let clampU8Ef  ← compileCheckedEnvDecl env ``LeanSilicon.Test.FloatFixtures.f64ClampUInt8
  let runX86Fp (lbl : String) (ef : EmittedFunc) (intArgs fpArgs : Array UInt64) : IO (UInt64 × UInt64) := do
    match runFuncOnX86Fp ef intArgs fpArgs with
    | .ok (rax, xmm0, _, _, _) => return (rax, xmm0)
    | .error e => throw <| IO.userError s!"X86 FP sim failed for {lbl}: {e}"
  let (_, gotArith) ← runX86Fp "x86 f64Arith" f64ArithEf #[] #[(3.5 : Float).toBits, (2.0 : Float).toBits, (4.0 : Float).toBits]
  assertEq "x86 f64Arith(3.5,2.0,4.0)" gotArith (f64Arith 3.5 2.0 4.0).toBits
  let (gotCmp1, _) ← runX86Fp "x86 f64Cmp(1.5,2.5)" f64CmpEf #[] #[(1.5 : Float).toBits, (2.5 : Float).toBits]
  assertEq "x86 f64Cmp(1.5,2.5)" gotCmp1 (f64CmpMask 1.5 2.5)
  let (gotCmpEq, _) ← runX86Fp "x86 f64Cmp(3.0,3.0)" f64CmpEf #[] #[(3.0 : Float).toBits, (3.0 : Float).toBits]
  assertEq "x86 f64Cmp(3.0,3.0)" gotCmpEq (f64CmpMask 3.0 3.0)
  let nanBits : UInt64 := 0x7FF8000000000000
  let infBits : UInt64 := 0x7FF0000000000000
  let (gotCmpNan, _) ← runX86Fp "x86 f64Cmp(NaN,1.0)" f64CmpEf #[] #[nanBits, (1.0 : Float).toBits]
  assertEq "x86 f64Cmp(NaN,1.0)" gotCmpNan (f64CmpMask (Float.ofBits nanBits) 1.0)
  let (gotCmpInf, _) ← runX86Fp "x86 f64Cmp(Inf,1.0)" f64CmpEf #[] #[infBits, (1.0 : Float).toBits]
  assertEq "x86 f64Cmp(Inf,1.0)" gotCmpInf (f64CmpMask (Float.ofBits infBits) 1.0)
  let (_, gotF32) ← runX86Fp "x86 f32RoundTrip" f32RtEf #[] #[(1.25 : Float32).toBits.toUInt64, (2.5 : Float32).toBits.toUInt64]
  assertEq "x86 f32RoundTrip(1.25,2.5)" (gotF32 &&& 0xFFFFFFFF) (f32RoundTrip 1.25 2.5).toBits.toUInt64
  -- Test UInt64 >= 2^63 conversion (high bit set!)
  let hiU64 : UInt64 := 0x923456789ABCDEF1
  let (gotHi, _) ← runX86Fp "x86 u64HighBit" u64HiEf #[hiU64] #[]
  assertEq "x86 u64HighBitToF64Bits(hi)" gotHi (u64HighBitToF64Bits hiU64)
  let (gotLo, _) ← runX86Fp "x86 u64LowBit" u64HiEf #[123456789] #[]
  assertEq "x86 u64HighBitToF64Bits(lo)" gotLo (u64HighBitToF64Bits 123456789)
  -- Test clamping & NaN -> 0
  for x in #[(0.0 : Float), (-5.5 : Float), (42.9 : Float), (300.0 : Float), (1.2e19 : Float), (1.0e25 : Float), Float.ofBits nanBits] do
    let (gU64, _) ← runX86Fp "x86 clampU64" clampU64Ef #[] #[x.toBits]
    assertEq s!"x86 f64ClampUInt64({x})" gU64 (f64ClampUInt64 x)
    let (gI64, _) ← runX86Fp "x86 clampI64" clampI64Ef #[] #[x.toBits]
    assertEq s!"x86 f64ClampInt64({x})" gI64 (f64ClampInt64 x)
    let (gU8, _) ← runX86Fp "x86 clampU8" clampU8Ef #[] #[x.toBits]
    assertEq s!"x86 f64ClampUInt8({x})" gU8 (f64ClampUInt8 x)
  IO.println "  [RATTLE-X86-FP] Float/Float32 SSE2 formal simulation PASS (29 cases: arith, NaN/Inf, f32, hi-u64, clamping)"

  -- 2. Whole-module ARM64 compile + DeepMind formal FP simulation (including FloatArray & call-crossing!)
  let modIr ← runCore env do
    match ← compileModuleToLowIR `LeanSilicon.Test.FloatFixtures #[] with
    | .ok m => return m
    | .error e => throwError "compileModuleToLowIR(FloatFixtures) failed: {e}"
  let mut armEmitted : Array EmittedArmFunc := #[]
  for f in modIr.funcs do
    match compileArmFunc f arch with
    | .ok ef => armEmitted := armEmitted.push ef
    | .error e => throw <| IO.userError s!"ARM64 compile failed for {f.name}: {e}"
  let macObj := emitArm64MachO modIr.globals armEmitted (.macos 14 0)
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_float_arm64") macObj
  let symOf (dn : Name) : String := LeanSilicon.Frontend.LeanCompat.symbolNameOf env dn
  let unwrapArm {α} (r : Except String α) : IO α :=
    match r with | .ok v => pure v | .error e => throw <| IO.userError s!"Arm64Sim(Float) error: {e}"
  let mut se ← unwrapArm (linkArmForSim modIr.globals armEmitted)
  let (initRes, _, se1, _) ← unwrapArm (callSymOnArm64 se (LeanSilicon.Frontend.LeanCompat.moduleInitFnName env `LeanSilicon.Test.FloatFixtures) #[1])
  assertEq "arm64 init FloatFixtures.tag" (UInt64.ofNat (se1.mem.getD (initRes + 7) 0).toNat) 0
  se := LeanSilicon.Verify.Arm64Sim.simDecObj se1 initRes
  let (_, aArith, se2, _) ← unwrapArm (callSymOnArm64Fp se (symOf ``LeanSilicon.Test.FloatFixtures.f64Arith) #[] #[(3.5 : Float).toBits, (2.0 : Float).toBits, (4.0 : Float).toBits])
  assertEq "arm64 f64Arith" aArith (f64Arith 3.5 2.0 4.0).toBits
  let (aCmpNan, _, se3, _) ← unwrapArm (callSymOnArm64Fp se2 (symOf ``LeanSilicon.Test.FloatFixtures.f64CmpMask) #[] #[nanBits, (1.0 : Float).toBits])
  assertEq "arm64 f64Cmp(NaN)" aCmpNan (f64CmpMask (Float.ofBits nanBits) 1.0)
  let (_, aF32, se4, _) ← unwrapArm (callSymOnArm64Fp se3 (symOf ``LeanSilicon.Test.FloatFixtures.f32RoundTrip) #[] #[(1.25 : Float32).toBits.toUInt64, (2.5 : Float32).toBits.toUInt64])
  assertEq "arm64 f32RoundTrip" (aF32 &&& 0xFFFFFFFF) (f32RoundTrip 1.25 2.5).toBits.toUInt64
  let (aHi, _, se5, _) ← unwrapArm (callSymOnArm64Fp se4 (symOf ``LeanSilicon.Test.FloatFixtures.u64HighBitToF64Bits) #[hiU64] #[])
  assertEq "arm64 u64HighBit" aHi (u64HighBitToF64Bits hiU64)
  let (_, aMix, se6, _) ← unwrapArm (callSymOnArm64Fp se5 (symOf ``LeanSilicon.Test.FloatFixtures.testMixAndCallCrossing) #[3, 7] #[(2.5 : Float).toBits, (4.25 : Float).toBits])
  assertEq "arm64 testMixAndCallCrossing" aMix (testMixAndCallCrossing 3 2.5 7 4.25).toBits
  let (_, aVec, se7, _) ← unwrapArm (callSymOnArm64Fp se6 (symOf ``LeanSilicon.Test.FloatFixtures.vec2NormSq) #[] #[(3.0 : Float).toBits, (4.0 : Float).toBits])
  assertEq "arm64 vec2NormSq" aVec (vec2NormSq 3.0 4.0).toBits
  let (aDot, _, se8, _) ← unwrapArm (callSymOnArm64Fp se7 (symOf ``LeanSilicon.Test.FloatFixtures.testFloatArrayDot) #[10] #[])
  assertEq "arm64 testFloatArrayDot(10)" aDot (testFloatArrayDot 10)
  if se8.liveAllocs != 0 then
    throw <| IO.userError s!"ARM64 FLOAT MEMORY LEAK: liveAllocs={se8.liveAllocs}"
  IO.println s!"  [DEEPMIND-ARM64-FP] FloatFixtures PASS (arith, NaN, f32, hi-u64, mixed int+FP call-crossing d8..d15, Vec2, FloatArray dot={aDot}, liveAllocs=0, Mach-O={macObj.size} B)"

private def testHardwareOps : IO Unit := do
  -- Build a LowIR function containing volatile MMIO loads/stores, barriers, pause, wfi, timer, and ARM64 sysregs
  -- including a duplicate volatileLoad (must NOT be CSE'd) and an unused volatileLoad (must NOT be DCE'd).
  let bodyArm : Array LowIR.Instr := #[
    .volatileLoad 10 .w8  0 0,
    .volatileLoad 11 .w8  0 0,     -- duplicate volatile load: Opt must keep both!
    .volatileLoad 12 .w16 0 2,
    .volatileLoad 13 .w32 0 4,
    .volatileLoad 14 .w64 0 8,
    .volatileLoad 15 .w32 0 12,    -- dead volatile load: Opt must keep it!
    .volatileStore .w8  0 0  1,
    .volatileStore .w16 0 2  1,
    .volatileStore .w32 0 4  1,
    .volatileStore .w64 0 8  1,
    .memBarrier .full,
    .memBarrier .dsb,
    .memBarrier .isb,
    .hwPause,
    .hwWfi,
    .hwTimer 16,
    .armSysRegRead 17 0x5F01,      -- cntpct_el0
    .armSysRegRead 18 0x5F00,      -- cntfrq_el0
    .armSysRegRead 19 0x4005,      -- mpidr_el1
    .armSysRegRead 20 0x4212,      -- CurrentEL
    .bin 21 .add 10 11,
    .bin 22 .add 21 12,
    .bin 23 .add 22 13,
    .bin 24 .add 23 14,
    .bin 25 .add 24 16,
    .bin 26 .add 25 17,
    .bin 27 .add 26 18,
    .bin 28 .add 27 19,
    .bin 29 .add 28 20
  ]
  let fnArm : LowIR.Func := {
    name := "hwOpsArmTest", symbol := "hwOpsArmTest", exported := true, secret := false,
    params := #[0, 1],
    blocks := #[{ id := 0, params := #[], instrs := bodyArm, term := .ret (some 29) }]
  }
  -- 1. Verify LowIR.Opt preserves ALL volatile loads/stores/barriers/hw ops (no CSE/DCE)
  let opted := LowIR.Opt.optFunc fnArm
  let optInstrs := opted.blocks[0]!.instrs
  let volLoadCount := optInstrs.foldl (fun n i => match i with | .volatileLoad .. => n + 1 | _ => n) 0
  let volStoreCount := optInstrs.foldl (fun n i => match i with | .volatileStore .. => n + 1 | _ => n) 0
  let barrierCount := optInstrs.foldl (fun n i => match i with | .memBarrier .. => n + 1 | _ => n) 0
  let sysRegCount := optInstrs.foldl (fun n i => match i with | .armSysRegRead .. => n + 1 | _ => n) 0
  assertEq "Opt preserves all 6 volatileLoads (no CSE/DCE)" (UInt64.ofNat volLoadCount) 6
  assertEq "Opt preserves all 4 volatileStores" (UInt64.ofNat volStoreCount) 4
  assertEq "Opt preserves all 3 memBarriers" (UInt64.ofNat barrierCount) 3
  assertEq "Opt preserves all 4 armSysRegReads" (UInt64.ofNat sysRegCount) 4

  -- 2. Verify ARM64 lowering + DeepMind Arm64.decode round-trip + exact hardware opcodes
  let efArm ← match compileArmFunc fnArm with
    | .ok ef => pure ef
    | .error e => throw <| IO.userError s!"compileArmFunc(hwOpsArmTest) failed: {e}"
  let mut armWords : Array UInt32 := #[]
  let mut off := 0
  while off + 4 <= efArm.code.size do
    let w : UInt32 :=
      (efArm.code.get! off).toUInt32 |||
      ((efArm.code.get! (off + 1)).toUInt32 <<< 8) |||
      ((efArm.code.get! (off + 2)).toUInt32 <<< 16) |||
      ((efArm.code.get! (off + 3)).toUInt32 <<< 24)
    armWords := armWords.push w
    off := off + 4
  for expected in #[0xd5033fbf, 0xd5033f9f, 0xd5033fdf, 0xd503203f, 0xd503207f] do
    if !armWords.contains expected then
      throw <| IO.userError s!"ARM64 hwOps missing expected word 0x{Nat.toDigits 16 expected.toNat |> String.ofList}"
  -- Check MRS encodings (ignoring Rt bottom 5 bits)
  for sysBase in #[0xd53be020, 0xd53be000, 0xd53800a0, 0xd5384240] do
    if !armWords.any (fun w => (w &&& 0xFFFFFFE0) == sysBase) then
      throw <| IO.userError s!"ARM64 hwOps missing expected MRS base 0x{Nat.toDigits 16 sysBase.toNat |> String.ofList}"

  -- 3. Verify x86-64 lowering + Rattle X86.encodeDecodes round-trip
  let bodyX86 : Array LowIR.Instr := #[
    .volatileLoad 10 .w8  0 0,
    .volatileLoad 11 .w16 0 2,
    .volatileLoad 12 .w32 0 4,
    .volatileLoad 13 .w64 0 8,
    .volatileStore .w8  0 0 1,
    .volatileStore .w16 0 2 1,
    .volatileStore .w32 0 4 1,
    .volatileStore .w64 0 8 1,
    .memBarrier .full,
    .memBarrier .isb,
    .hwPause,
    .atomicFetchAdd32 19 0 1,
    .atomicXchg32 20 0 1,
    .hwTimer 14,
    .bin 15 .add 10 11,
    .bin 16 .add 15 12,
    .bin 17 .add 16 13,
    .bin 21 .add 17 19,
    .bin 22 .add 21 20,
    .bin 18 .add 22 14
  ]
  let fnX86 : LowIR.Func := {
    name := "hwOpsX86Test", symbol := "hwOpsX86Test", exported := true, secret := false,
    params := #[0, 1],
    blocks := #[{ id := 0, params := #[], instrs := bodyX86, term := .ret (some 18) }]
  }
  let efX86 ← match compileFunc fnX86 with
    | .ok ef => pure ef
    | .error e => throw <| IO.userError s!"compileFunc(hwOpsX86Test) failed: {e}"
  let _ ← match checkEncodeRoundTrip efX86 with
    | .ok n => pure n | .error e => throw <| IO.userError s!"hwOpsX86Test Rattle roundtrip failed: {e}"
  let armAtomFn : LowIR.Func := {
    name := "atomArmTest", symbol := "atomArmTest", exported := true, secret := false,
    params := #[0, 1],
    blocks := #[{
      id := 0, params := #[],
      instrs := #[
        .atomicFetchAdd32 2 0 1,
        .atomicFetchAdd32 3 0 1,
        .atomicXchg32 4 0 1,
        .bin 5 .add 2 3,
        .bin 6 .add 5 4
      ],
      term := .ret (some 6)
    }]
  }
  let optAtom := LowIR.Opt.optFunc armAtomFn
  let atomCnt := optAtom.blocks[0]!.instrs.foldl (fun n i => match i with | .atomicFetchAdd32 .. | .atomicXchg32 .. => n + 1 | _ => n) 0
  assertEq "Opt preserves all 3 atomic RMW ops (no CSE/DCE)" (UInt64.ofNat atomCnt) 3
  let _ ← match compileArmFunc armAtomFn with
    | .ok ef => pure ef
    | .error e => throw <| IO.userError s!"compileArmFunc(atomArmTest) failed: {e}"

  -- 4. Verify LowIR.Check rejects hwTimer / armSysRegRead / hwWfi / callIndirect / volatile / atomic / secret-slot taint
  for (label, badInstr) in #[
      ("hwTimer", LowIR.Instr.hwTimer 1),
      ("armSysRegRead", LowIR.Instr.armSysRegRead 1 0x5F01),
      ("hwWfi", LowIR.Instr.hwWfi),
      ("callIndirect", LowIR.Instr.callIndirect (some 1) 0 #[]),
      ("volatileLoad", LowIR.Instr.volatileLoad 1 .w64 0 0),
      ("atomicFetchAdd32", LowIR.Instr.atomicFetchAdd32 1 0 0)] do
    let badFn : LowIR.Func := {
      name := s!"secretBad_{label}", symbol := s!"secretBad_{label}", exported := true, secret := true,
      params := #[0],
      blocks := #[{ id := 0, params := #[], instrs := #[badInstr], term := .ret (some 0) }]
    }
    if (LowIR.checkFunc badFn).isEmpty then
      throw <| IO.userError s!"LowIR.Check failed to reject {label} in secret function"
  -- Secret-slot-derived load index & publicCond branch must be rejected
  let badTaintLoad : LowIR.Func := {
    name := "secretBad_taintLoad", symbol := "secretBad_taintLoad", exported := true, secret := true,
    params := #[0], stackSlots := #[{ id := 0, sizeBytes := 8, align := 8, secret := true }],
    blocks := #[{
      id := 0, params := #[],
      instrs := #[.stackAddr 1 0, .load 2 .w64 1 0, .bin 3 .add 0 2, .load 4 .w8 3 0],
      term := .ret (some 4)
    }]
  }
  if (LowIR.checkFunc badTaintLoad).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject secret-tainted load address"
  let badTaintBr : LowIR.Func := {
    name := "secretBad_taintBr", symbol := "secretBad_taintBr", exported := true, secret := true,
    params := #[], stackSlots := #[{ id := 0, sizeBytes := 8, align := 8, secret := true }],
    blocks := #[
      { id := 0, params := #[],
        instrs := #[.stackAddr 1 0, .load 2 .w64 1 0],
        term := .br 2 1 #[] 2 #[] true },
      { id := 1, params := #[], instrs := #[.const 3 1], term := .ret (some 3) },
      { id := 2, params := #[], instrs := #[.const 4 0], term := .ret (some 4) }
    ]
  }
  if (LowIR.checkFunc badTaintBr).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject branch on secret-tainted condition (even with publicCond=true)"
  let badCalleeMod : LowIR.Module := {
    name := "badCalleeMod",
    funcs := #[
      { name := "pubFn", symbol := "pubFn", exported := true, secret := false, params := #[0],
        blocks := #[{ id := 0, term := .ret (some 0) }] },
      { name := "secCaller", symbol := "secCaller", exported := true, secret := true, params := #[0],
        blocks := #[{ id := 0, instrs := #[.call (some 1) "pubFn" #[0]], term := .ret (some 1) }] }
    ]
  }
  if (LowIR.checkModuleWithCallees badCalleeMod).isEmpty then
    throw <| IO.userError "LowIR.checkModuleWithCallees failed to reject call to non-secret callee"
  -- Cross-module imported @[secret] callee allowlist: allowed when recorded in `importedSecretCallees`,
  -- rejected (fail-closed) when unannotated/non-secret.
  let goodImportedCalleeMod : LowIR.Module := {
    name := "goodImportedCalleeMod",
    funcs := #[
      { name := "secCaller", symbol := "secCaller", exported := true, secret := true, params := #[0],
        blocks := #[{ id := 0, instrs := #[.call (some 1) "l_ModA_secFn" #[0]], term := .ret (some 1) }] }
    ],
    importedSecretCallees := #["l_ModA_secFn"]
  }
  if !(LowIR.checkModuleWithCallees goodImportedCalleeMod).isEmpty then
    throw <| IO.userError "LowIR.checkModuleWithCallees failed to accept recorded importedSecretCallees symbol"
  let badImportedCalleeMod : LowIR.Module := {
    name := "badImportedCalleeMod",
    funcs := #[
      { name := "secCaller", symbol := "secCaller", exported := true, secret := true, params := #[0],
        blocks := #[{ id := 0, instrs := #[.call (some 1) "l_ModA_pubFn" #[0]], term := .ret (some 1) }] }
    ],
    importedSecretCallees := #["l_ModA_secFn"]
  }
  if (LowIR.checkModuleWithCallees badImportedCalleeMod).isEmpty then
    throw <| IO.userError "LowIR.checkModuleWithCallees failed to reject unannotated imported callee"
  -- secretParams / secretPtrParams taint checks
  let badSecParamLoad : LowIR.Func := {
    name := "secretBad_paramLoad", symbol := "secretBad_paramLoad", exported := true, secret := true,
    params := #[0, 1], secretParams := #[1],
    blocks := #[{ id := 0, instrs := #[.bin 2 .add 0 1, .load 3 .w8 2 0], term := .ret (some 3) }]
  }
  if (LowIR.checkFunc badSecParamLoad).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject load indexed by secretParams"
  let badSecParamBr : LowIR.Func := {
    name := "secretBad_paramBr", symbol := "secretBad_paramBr", exported := true, secret := true,
    params := #[0], secretParams := #[0],
    blocks := #[
      { id := 0, term := .br 0 1 #[] 2 #[] true },
      { id := 1, instrs := #[.const 1 1], term := .ret (some 1) },
      { id := 2, instrs := #[.const 2 0], term := .ret (some 2) }
    ]
  }
  if (LowIR.checkFunc badSecParamBr).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject branch on secretParams (even with publicCond=true)"
  let badSecPtrLoad : LowIR.Func := {
    name := "secretBad_ptrLoad", symbol := "secretBad_ptrLoad", exported := true, secret := true,
    params := #[0, 1], secretPtrParams := #[0],
    blocks := #[{ id := 0, instrs := #[.load 2 .w64 0 0, .bin 3 .add 1 2, .load 4 .w8 3 0], term := .ret (some 4) }]
  }
  if (LowIR.checkFunc badSecPtrLoad).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject load indexed by word loaded from secretPtrParams"
  let badSecPtrBr : LowIR.Func := {
    name := "secretBad_ptrBr", symbol := "secretBad_ptrBr", exported := true, secret := true,
    params := #[0], secretPtrParams := #[0],
    blocks := #[
      { id := 0, instrs := #[.load 1 .w64 0 0], term := .br 1 1 #[] 2 #[] true },
      { id := 1, instrs := #[.const 2 1], term := .ret (some 2) },
      { id := 2, instrs := #[.const 3 0], term := .ret (some 3) }
    ]
  }
  if (LowIR.checkFunc badSecPtrBr).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject branch on word loaded from secretPtrParams"
  IO.println s!"  [HW-OPS]     volatileLoad/Store + barriers + pause/wfi + rdtsc/mrs PASS (x86={efX86.code.size} B Rattle-verified, arm64={efArm.code.size} B DeepMind-verified, Opt non-CSE/DCE + secret-gate verified)"

private def testMiniCompilerAndRt (arch : ArmArch := .lse) : IO Unit := do
  IO.println "=== Mini -> LowIR Frontend + Native MiniRt Suite (x86-64 + ARM64) ==="
  -- 1. Mini/Secret (`silo_secret_equal` & `silo_secret_select`) lowered directly from JSON
  let secretJson :=
    "{\"source\":\"Mini/Secret.lean\",\"secret\":true,\"globals\":[],\"arrays\":[],\"others\":[]," ++
    "\"functions\":[" ++
      "{\"name\":\"silo_secret_equal\",\"parameters\":[\"a\",\"b\",\"size\"]," ++
       "\"seen\":{\"result\":\"uint8_t\",\"parameters\":[\"lean_object *\",\"lean_object *\",\"size_t\"]}," ++
       "\"body\":[" ++
         "{\"k\":\"set\",\"name\":\"differ\",\"val\":{\"k\":\"lit\",\"v\":\"0\"}}," ++
         "{\"k\":\"set\",\"name\":\"i\",\"val\":{\"k\":\"lit\",\"v\":\"0\"}}," ++
         "{\"k\":\"loop\",\"cond\":{\"k\":\"op\",\"o\":\"lt\",\"a\":{\"k\":\"var\",\"name\":\"i\"},\"b\":{\"k\":\"var\",\"name\":\"size\"}}," ++
          "\"body\":[" ++
            "{\"k\":\"set\",\"name\":\"differ\",\"val\":{\"k\":\"op\",\"o\":\"or\",\"a\":{\"k\":\"var\",\"name\":\"differ\"}," ++
              "\"b\":{\"k\":\"op\",\"o\":\"xor\"," ++
                "\"a\":{\"k\":\"part\",\"bytes\":1,\"addr\":{\"k\":\"op\",\"o\":\"add\",\"a\":{\"k\":\"op\",\"o\":\"add\",\"a\":{\"k\":\"var\",\"name\":\"a\"},\"b\":{\"k\":\"lit\",\"v\":\"24\"}},\"b\":{\"k\":\"var\",\"name\":\"i\"}}}," ++
                "\"b\":{\"k\":\"part\",\"bytes\":1,\"addr\":{\"k\":\"op\",\"o\":\"add\",\"a\":{\"k\":\"op\",\"o\":\"add\",\"a\":{\"k\":\"var\",\"name\":\"b\"},\"b\":{\"k\":\"lit\",\"v\":\"24\"}},\"b\":{\"k\":\"var\",\"name\":\"i\"}}}}}}," ++
            "{\"k\":\"hide\",\"name\":\"differ\"}," ++
            "{\"k\":\"set\",\"name\":\"i\",\"val\":{\"k\":\"op\",\"o\":\"add\",\"a\":{\"k\":\"var\",\"name\":\"i\"},\"b\":{\"k\":\"lit\",\"v\":\"1\"}}}]}," ++
         "{\"k\":\"give\",\"val\":{\"k\":\"op\",\"o\":\"shr\",\"a\":{\"k\":\"op\",\"o\":\"sub\",\"a\":{\"k\":\"var\",\"name\":\"differ\"},\"b\":{\"k\":\"lit\",\"v\":\"1\"}},\"b\":{\"k\":\"lit\",\"v\":\"63\"}}}]}," ++
      "{\"name\":\"silo_secret_select\",\"parameters\":[\"bit\",\"x\",\"y\"]," ++
       "\"seen\":{\"result\":\"uint64_t\",\"parameters\":[\"uint8_t\",\"uint64_t\",\"uint64_t\"]}," ++
       "\"body\":[" ++
         "{\"k\":\"set\",\"name\":\"mask\",\"val\":{\"k\":\"op\",\"o\":\"sub\",\"a\":{\"k\":\"lit\",\"v\":\"0\"},\"b\":{\"k\":\"op\",\"o\":\"and\",\"a\":{\"k\":\"var\",\"name\":\"bit\"},\"b\":{\"k\":\"lit\",\"v\":\"1\"}}}}," ++
         "{\"k\":\"hide\",\"name\":\"mask\"}," ++
         "{\"k\":\"give\",\"val\":{\"k\":\"op\",\"o\":\"xor\",\"a\":{\"k\":\"var\",\"name\":\"y\"},\"b\":{\"k\":\"op\",\"o\":\"and\",\"a\":{\"k\":\"op\",\"o\":\"xor\",\"a\":{\"k\":\"var\",\"name\":\"x\"},\"b\":{\"k\":\"var\",\"name\":\"y\"}},\"b\":{\"k\":\"var\",\"name\":\"mask\"}}}}]}" ++
    "]}"
  let secMod ← match compileMiniJsonToLowIR secretJson true with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"MiniLower(Secret) failed: {e}"
  let secErrs := checkModule secMod
  if !secErrs.isEmpty then
    throw <| IO.userError s!"LowIR.Check(Mini/Secret) failed: {secErrs.map toString}"

  -- Compile Mini/Secret on x86-64 Rattle + formal simulation
  let mut secX86 : Array EmittedFunc := #[]
  for f in secMod.funcs do
    let ef ← match compileFunc f with
      | .ok e => pure e | .error e => throw <| IO.userError s!"x86 compileFunc({f.name}) failed: {e}"
    let _ ← match checkEncodeRoundTrip ef with
      | .ok n => pure n | .error e => throw <| IO.userError s!"x86 roundtrip({f.name}) failed: {e}"
    secX86 := secX86.push ef
  let eqX86 := secX86[0]!
  let selX86 := secX86[1]!
  -- Test dirty upper bits in uint8_t `bit` parameter (0xAB00 -> 0, 0xAB01 -> 1)
  let (s0, r0, _, st0) ← match runFuncOnX86 selX86 #[0xAB00, 0x1111222233334444, 0x5555666677778888] with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "mini x86 silo_secret_select(0)" s0 0x5555666677778888
  checkSecretRegsZeroed "mini x86 silo_secret_select(0)" r0
  let (s1, r1, _, st1) ← match runFuncOnX86 selX86 #[0xAB01, 0x1111222233334444, 0x5555666677778888] with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "mini x86 silo_secret_select(1)" s1 0x1111222233334444
  checkSecretRegsZeroed "mini x86 silo_secret_select(1)" r1
  if st0 != st1 then throw <| IO.userError s!"TIMING LEAK in mini silo_secret_select: {st0} vs {st1}"

  let objA : BitVec 64 := 0x600000#64
  let objB : BitVec 64 := 0x601000#64
  let d1 := ByteArray.mk #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  let d2 := ByteArray.mk #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,99]
  let memEq := writeBytesAt (writeBytesAt (fun _ => 0#8) (objA + 24#64) d1) (objB + 24#64) d1
  let (eEq, reEq, _, seEq) ← match runFuncOnX86 eqX86 #[objA.toNat.toUInt64, objB.toNat.toUInt64, 16] memEq with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "mini x86 silo_secret_equal(eq)" eEq 1
  checkSecretRegsZeroed "mini x86 silo_secret_equal(eq)" reEq
  let memNe := writeBytesAt (writeBytesAt (fun _ => 0#8) (objA + 24#64) d1) (objB + 24#64) d2
  let (eNe, reNe, _, seNe) ← match runFuncOnX86 eqX86 #[objA.toNat.toUInt64, objB.toNat.toUInt64, 16] memNe with
    | .ok r => pure r | .error e => throw <| IO.userError e
  assertEq "mini x86 silo_secret_equal(ne)" eNe 0
  checkSecretRegsZeroed "mini x86 silo_secret_equal(ne)" reNe
  if seEq != seNe then throw <| IO.userError s!"TIMING LEAK in mini silo_secret_equal: {seEq} vs {seNe}"

  -- Compile Mini/Secret on ARM64 DeepMind + formal simulation
  let mut secArm : Array EmittedArmFunc := #[]
  for f in secMod.funcs do
    let ef ← unwrapArm (compileArmFunc f arch)
    secArm := secArm.push ef
  let seArm0 ← unwrapArm (linkArmForSim #[] secArm)
  let (as0, ar0, _, ast0) ← unwrapArm (callSymOnArm64 seArm0 "silo_secret_select" #[0xAB00, 0x1111, 0x2222])
  assertEq "mini arm64 silo_secret_select(0)" as0 0x2222
  checkArmSecretRegsZeroed "mini arm64 silo_secret_select(0)" ar0
  let (as1, ar1, _, ast1) ← unwrapArm (callSymOnArm64 seArm0 "silo_secret_select" #[0xAB01, 0x1111, 0x2222])
  assertEq "mini arm64 silo_secret_select(1)" as1 0x1111
  checkArmSecretRegsZeroed "mini arm64 silo_secret_select(1)" ar1
  if ast0 != ast1 then throw <| IO.userError s!"ARM64 TIMING LEAK in mini silo_secret_select: {ast0} vs {ast1}"
  let seArmEq := { seArm0 with mem := LeanSilicon.Verify.Arm64Sim.fmWriteBytes (LeanSilicon.Verify.Arm64Sim.fmWriteBytes seArm0.mem (0x600000 + 24) d1) (0x601000 + 24) d1 }
  let (aeEq, areEq, _, aseEq) ← unwrapArm (callSymOnArm64 seArmEq "silo_secret_equal" #[0x600000, 0x601000, 16])
  assertEq "mini arm64 silo_secret_equal(eq)" aeEq 1
  checkArmSecretRegsZeroed "mini arm64 silo_secret_equal(eq)" areEq
  let seArmNe := { seArm0 with mem := LeanSilicon.Verify.Arm64Sim.fmWriteBytes (LeanSilicon.Verify.Arm64Sim.fmWriteBytes seArm0.mem (0x600000 + 24) d1) (0x601000 + 24) d2 }
  let (aeNe, areNe, _, aseNe) ← unwrapArm (callSymOnArm64 seArmNe "silo_secret_equal" #[0x600000, 0x601000, 16])
  assertEq "mini arm64 silo_secret_equal(ne)" aeNe 0
  checkArmSecretRegsZeroed "mini arm64 silo_secret_equal(ne)" areNe
  if aseEq != aseNe then throw <| IO.userError s!"ARM64 TIMING LEAK in mini silo_secret_equal: {aseEq} vs {aseNe}"

  -- 2. Verify LowIR.Check rejects a secret Mini function containing a `.branch`
  let leakyMiniJson :=
    "{\"source\":\"Mini/Bad.lean\",\"secret\":true,\"globals\":[],\"arrays\":[],\"others\":[]," ++
    "\"functions\":[{\"name\":\"bad_br\",\"parameters\":[\"x\"],\"seen\":{\"result\":\"uint64_t\",\"parameters\":[\"uint64_t\"]}," ++
    "\"body\":[{\"k\":\"branch\",\"cond\":{\"k\":\"var\",\"name\":\"x\"},\"yes\":[{\"k\":\"give\",\"val\":{\"k\":\"lit\",\"v\":\"1\"}}],\"no\":[{\"k\":\"give\",\"val\":{\"k\":\"lit\",\"v\":\"0\"}}]}]}]}"
  let leakyMiniMod ← match compileMiniJsonToLowIR leakyMiniJson true with
    | .ok m => pure m | .error e => throw <| IO.userError e
  if (checkModule leakyMiniMod).isEmpty then
    throw <| IO.userError "FAIL: LowIR.Check did not reject .branch in secret Mini function!"

  -- 3. Verify generic MiniLower `.outside` intrinsics (cstr, stack_alloc, extern_addr, call, hw_*, trap, global-addr call)
  let intrJson :=
    "{\"source\":\"Mini/IntrTest.lean\",\"secret\":false,\"globals\":[\"g_sz\"],\"arrays\":[],\"others\":[]," ++
    "\"functions\":[" ++
      "{\"name\":\"intr_test\",\"parameters\":[\"fn\",\"arg\"],\"seen\":{\"result\":\"uint64_t\",\"parameters\":[\"void *\",\"uint64_t\"]}," ++
       "\"body\":[" ++
         "{\"k\":\"outside\",\"res\":\"s\",\"c\":\"mini_cstr(\\\"hello\\\")\"}," ++
         "{\"k\":\"outside\",\"res\":\"buf\",\"c\":\"mini_stack_alloc(24)\"}," ++
         "{\"k\":\"outside\",\"res\":\"ea\",\"c\":\"mini_extern_addr(ext_sym)\"}," ++
         "{\"k\":\"outside\",\"res\":\"hr\",\"c\":\"mini_hw_has_rdrand()\"}," ++
         "{\"k\":\"outside\",\"res\":\"cf\",\"c\":\"mini_hw_rdrand_try(buf)\"}," ++
         "{\"k\":\"outside\",\"res\":\"tk\",\"c\":\"mini_hw_ticks()\"}," ++
         "{\"k\":\"outside\",\"res\":null,\"c\":\"mini_hw_pause()\"}," ++
         "{\"k\":\"outside\",\"res\":\"gv\",\"c\":\"custom_heap((size_t *)&g_sz)\"}," ++
         "{\"k\":\"outside\",\"res\":\"cr\",\"c\":\"mini_call(fn, arg, s)\"}," ++
         "{\"k\":\"give\",\"val\":{\"k\":\"op\",\"o\":\"add\",\"a\":{\"k\":\"var\",\"name\":\"cr\"},\"b\":{\"k\":\"var\",\"name\":\"tk\"}}}]}" ++
    "]}"
  let intrMod ← match compileMiniJsonToLowIR intrJson false with
    | .ok m => pure m | .error e => throw <| IO.userError s!"MiniLower(Intr) failed: {e}"
  let intrErrs := checkModule intrMod
  if !intrErrs.isEmpty then
    throw <| IO.userError s!"LowIR.Check(Mini/Intr) failed: {intrErrs.map toString}"
  let mut intrX86 : Array EmittedFunc := #[]
  for f in intrMod.funcs do
    let ef ← match compileFunc f with
      | .ok e => pure e | .error e => throw <| IO.userError s!"MiniLower(Intr) x86 failed: {e}"
    let _ ← match checkEncodeRoundTrip ef with
      | .ok n => pure n | .error e => throw <| IO.userError s!"MiniLower(Intr) roundtrip failed: {e}"
    intrX86 := intrX86.push ef
  let intrObjSplit := emitObject intrMod.globals intrX86 false true
  let intrObjMono  := emitObject intrMod.globals intrX86 false false
  -- Verify ELF64 e_shnum (offset 60, uint16 LE): split has per-func + per-str + per-global sections
  let readU16LE (ba : ByteArray) (off : Nat) : Nat :=
    (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8)
  let shSplit := readU16LE intrObjSplit 60
  let shMono  := readU16LE intrObjMono 60
  if shSplit < shMono then
    throw <| IO.userError s!"ELF64 functionSections check failed: split shnum={shSplit} < mono shnum={shMono}"

  -- 4. Verify generic target-independent MiniRt on x86-64 (Rattle round-trip!) & ARM64 (ELF64 split/mono + Mach-O64)
  let rtMod := miniRtModule true true
  let rtExcl := miniRtModule false true #["lean_mark_persistent", "lean_st_ref_get"]
  if rtExcl.funcs.any (fun f => f.symbol == "lean_mark_persistent" || f.symbol == "lean_st_ref_get") then
    throw <| IO.userError "miniRtModule --exclude failed to filter excluded symbols"
  if !rtExcl.funcs.any (fun f => f.symbol == "rt_malloc") || !rtExcl.funcs.any (fun f => f.symbol == "rt_free") then
    throw <| IO.userError "miniRtModule --allocator libc missing rt_malloc/rt_free"
  let rtErrs := checkModule rtMod
  if !rtErrs.isEmpty then
    throw <| IO.userError s!"LowIR.Check(MiniRt) failed: {rtErrs.map toString}"
  let mut rtX86Emitted : Array EmittedFunc := #[]
  for f in rtMod.funcs do
    let ef ← match compileFunc f with
      | .ok e => pure e | .error e => throw <| IO.userError s!"MiniRt x86 compile({f.name}) failed: {e}"
    let _ ← match checkEncodeRoundTrip ef with
      | .ok n => pure n | .error e => throw <| IO.userError s!"MiniRt x86 roundtrip({f.name}) failed: {e}"
    rtX86Emitted := rtX86Emitted.push ef
  let rtX86Obj := emitObject rtMod.globals rtX86Emitted false true
  let rtX86Mono := emitObject rtMod.globals rtX86Emitted false false
  if readU16LE rtX86Obj 60 <= readU16LE rtX86Mono 60 then
    throw <| IO.userError s!"ELF64 x86 functionSections did not split MiniRt sections!"

  let mut rtArmEmitted : Array EmittedArmFunc := #[]
  for f in rtMod.funcs do
    let ef ← unwrapArm (compileArmFunc f arch)
    rtArmEmitted := rtArmEmitted.push ef
  let rtArmElf := emitArm64Object rtMod.globals rtArmEmitted false true
  let rtArmElfMono := emitArm64Object rtMod.globals rtArmEmitted false false
  if readU16LE rtArmElf 60 <= readU16LE rtArmElfMono 60 then
    throw <| IO.userError s!"ELF64 arm64 functionSections did not split MiniRt sections!"
  let rtArmMachO := emitArm64MachO rtMod.globals rtArmEmitted (.macos 14 0)
  IO.println s!"  [MINI-LOWER] Mini/Secret (x86={seEq} steps, arm64={aseEq} steps — constant-step + reg-zero + CT-gate PASS) + generic .outside intrinsics OK"
  IO.println s!"  [MINI-RT]    x86_64 ({rtX86Emitted.size} funcs, split={readU16LE rtX86Obj 60} secs / mono={readU16LE rtX86Mono 60} secs, Rattle OK) + arm64 ({rtArmEmitted.size} funcs, ELF64 split={readU16LE rtArmElf 60}/mono={readU16LE rtArmElfMono 60}, Mach-O={rtArmMachO.size} B)"

private unsafe def testByteArrayLE (env : Environment) (arch : ArmArch := .lse) : IO Unit := do
  IO.println "=== ByteArray.ugetUInt64LE / usetUInt64LE / UInt32LE Unboxed Lowering Suite (#9) ==="
  let hasBuiltinLE := env.contains `ByteArray.ugetUInt64LE
  let polyfillSrc :=
    if hasBuiltinLE then ""
    else
      "@[noinline] def ByteArray.ugetUInt32LE (a : @& ByteArray) (i : USize) (_h : i.toNat + 4 ≤ a.size) : UInt32 :=\n" ++
      "  (a.get! i.toNat).toUInt32 ||| ((a.get! (i.toNat + 1)).toUInt32 <<< 8) |||\n" ++
      "  ((a.get! (i.toNat + 2)).toUInt32 <<< 16) ||| ((a.get! (i.toNat + 3)).toUInt32 <<< 24)\n" ++
      "@[noinline] def ByteArray.usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32) (_h : i.toNat + 4 ≤ a.size) : ByteArray :=\n" ++
      "  a.set! i.toNat v.toUInt8 |>.set! (i.toNat + 1) (v >>> 8).toUInt8 |>.set! (i.toNat + 2) (v >>> 16).toUInt8 |>.set! (i.toNat + 3) (v >>> 24).toUInt8\n" ++
      "@[noinline] def ByteArray.ugetUInt64LE (a : @& ByteArray) (i : USize) (_h : i.toNat + 8 ≤ a.size) : UInt64 :=\n" ++
      "  (a.get! i.toNat).toUInt64 ||| ((a.get! (i.toNat + 1)).toUInt64 <<< 8) |||\n" ++
      "  ((a.get! (i.toNat + 2)).toUInt64 <<< 16) ||| ((a.get! (i.toNat + 3)).toUInt64 <<< 24) |||\n" ++
      "  ((a.get! (i.toNat + 4)).toUInt64 <<< 32) ||| ((a.get! (i.toNat + 5)).toUInt64 <<< 40) |||\n" ++
      "  ((a.get! (i.toNat + 6)).toUInt64 <<< 48) ||| ((a.get! (i.toNat + 7)).toUInt64 <<< 56)\n" ++
      "@[noinline] def ByteArray.usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64) (_h : i.toNat + 8 ≤ a.size) : ByteArray :=\n" ++
      "  a.set! i.toNat v.toUInt8 |>.set! (i.toNat + 1) (v >>> 8).toUInt8 |>.set! (i.toNat + 2) (v >>> 16).toUInt8 |>.set! (i.toNat + 3) (v >>> 24).toUInt8\n" ++
      "    |>.set! (i.toNat + 4) (v >>> 32).toUInt8 |>.set! (i.toNat + 5) (v >>> 40).toUInt8 |>.set! (i.toNat + 6) (v >>> 48).toUInt8 |>.set! (i.toNat + 7) (v >>> 56).toUInt8\n\n"
  let hasUniq := LeanSilicon.Frontend.LeanCompat.hasStackLocalSupport
  let usetExt64 :=
    if hasUniq then
      "@[extern \"lean_byte_array_uset_uint64_le\", unique_prim]\nopaque extUsetU64 (a : @*? ByteArray) (i : USize) (v : UInt64) (_h : i.toNat + 8 ≤ a.size) : @*? ByteArray\n"
    else
      "@[extern \"lean_byte_array_uset_uint64_le\"]\nopaque extUsetU64 (a : ByteArray) (i : USize) (v : UInt64) (_h : i.toNat + 8 ≤ a.size) : ByteArray\n"
  let usetExt32 :=
    if hasUniq then
      "@[extern \"lean_byte_array_uset_uint32_le\", unique_prim]\nopaque extUsetU32 (a : @*? ByteArray) (i : USize) (v : UInt32) (_h : i.toNat + 4 ≤ a.size) : @*? ByteArray\n"
    else
      "@[extern \"lean_byte_array_uset_uint32_le\"]\nopaque extUsetU32 (a : ByteArray) (i : USize) (v : UInt32) (_h : i.toNat + 4 ≤ a.size) : ByteArray\n"
  let uniqFns :=
    if hasUniq then
      "@[noinline]\ndef writeU64Uniq (ba : @* ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ ba.size) : @* ByteArray :=\n" ++
      "  extUsetU64 ba i v h\n" ++
      "@[noinline]\ndef writeU32Uniq (ba : @* ByteArray) (i : USize) (v : UInt32) (h : i.toNat + 4 ≤ ba.size) : @* ByteArray :=\n" ++
      "  extUsetU32 ba i v h\n" ++
      "@[noinline] def mkSeqBAUniqAux (i n : Nat) (s : UInt8) (ba : @* ByteArray) : @* ByteArray :=\n" ++
      "  if i < n then mkSeqBAUniqAux (i + 1) n s (ba.push (UInt8.ofNat i + s)) else ba\n" ++
      "@[export ba_le_unique_inplace, noinline]\ndef baLeUniqueInplace (seed : UInt64) : UInt64 :=\n" ++
      "  let ba0 : @* ByteArray := mkSeqBAUniqAux 0 24 seed.toUInt8 (ByteArray.emptyWithCapacity 24)\n" ++
      "  if h1 : (3 : USize).toNat + 8 ≤ ba0.size then\n" ++
      "    let ba1 : @* ByteArray := writeU64Uniq ba0 3 (0x0102030405060708 + seed) h1\n" ++
      "    if h2 : (13 : USize).toNat + 4 ≤ ba1.size then\n" ++
      "      let ba2 : @* ByteArray := writeU32Uniq ba1 13 0xDEADBEEF h2\n" ++
      "      if h3 : (3 : USize).toNat + 8 ≤ ba2.size then\n" ++
      "        if h4 : (13 : USize).toNat + 4 ≤ ba2.size then\n" ++
      "          let r64 := extUgetU64 ba2 3 h3\n" ++
      "          let r32 := extUgetU32 ba2 13 h4\n" ++
      "          let b2 := ba2.get! 2; let b3 := ba2.get! 3; let b10 := ba2.get! 10; let b11 := ba2.get! 11\n" ++
      "          let b12 := ba2.get! 12; let b13 := ba2.get! 13; let b16 := ba2.get! 16; let b17 := ba2.get! 17\n" ++
      "          if r64 == (0x0102030405060708 + seed) && r32 == 0xDEADBEEF &&\n" ++
      "             b2 == 2 && b3 == (0x08 + seed.toUInt8) && b10 == 0x01 && b11 == 11 &&\n" ++
      "             b12 == 12 && b13 == 0xEF && b16 == 0xDE && b17 == 17 then 1 else 99\n" ++
      "        else 98\n" ++
      "      else 97\n" ++
      "    else 96\n" ++
      "  else 95\n"
    else
      "@[export ba_le_unique_inplace, noinline]\ndef baLeUniqueInplace (_seed : UInt64) : UInt64 := 1\n"
  let src :=
    polyfillSrc ++
    "namespace ByteArrayLETest\n\n" ++
    "@[extern \"lean_byte_array_uget_uint64_le\"]\nopaque extUgetU64 (a : @& ByteArray) (i : USize) (_h : i.toNat + 8 ≤ a.size) : UInt64\n" ++
    usetExt64 ++
    "@[extern \"lean_byte_array_uget_uint32_le\"]\nopaque extUgetU32 (a : @& ByteArray) (i : USize) (_h : i.toNat + 4 ≤ a.size) : UInt32\n" ++
    usetExt32 ++ "\n" ++
    "@[noinline]\ndef readU64 (ba : @& ByteArray) (i : USize) (h : i.toNat + 8 ≤ ba.size) : UInt64 :=\n" ++
    "  extUgetU64 ba i h\n" ++
    "@[noinline]\ndef readU32 (ba : @& ByteArray) (i : USize) (h : i.toNat + 4 ≤ ba.size) : UInt32 :=\n" ++
    "  extUgetU32 ba i h\n" ++
    "@[noinline]\ndef readU64ByName (ba : @& ByteArray) (i : USize) (h : i.toNat + 8 ≤ ba.size) : UInt64 :=\n" ++
    "  ba.ugetUInt64LE i h\n" ++
    "@[noinline]\ndef readU32ByName (ba : @& ByteArray) (i : USize) (h : i.toNat + 4 ≤ ba.size) : UInt32 :=\n" ++
    "  ba.ugetUInt32LE i h\n" ++
    "@[noinline]\ndef writeU64 (ba : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ ba.size) : ByteArray :=\n" ++
    "  extUsetU64 ba i v h\n" ++
    "@[noinline]\ndef writeU32 (ba : ByteArray) (i : USize) (v : UInt32) (h : i.toNat + 4 ≤ ba.size) : ByteArray :=\n" ++
    "  extUsetU32 ba i v h\n" ++
    "@[noinline] def mkSeqBA (i n : Nat) (s : UInt8) (ba : ByteArray) : ByteArray :=\n" ++
    "  if i < n then mkSeqBA (i + 1) n s (ba.push (UInt8.ofNat i + s)) else ba\n" ++
    "@[export ba_le_aligned_unaligned, noinline]\ndef baLeAlignedUnaligned (seed : UInt64) : UInt64 :=\n" ++
    "  let ba0 := mkSeqBA 0 24 seed.toUInt8 (ByteArray.emptyWithCapacity 24)\n" ++
    "  if h0 : (0 : USize).toNat + 8 ≤ ba0.size ∧ (1 : USize).toNat + 8 ≤ ba0.size ∧ (3 : USize).toNat + 8 ≤ ba0.size ∧ (8 : USize).toNat + 8 ≤ ba0.size ∧ (5 : USize).toNat + 4 ≤ ba0.size then\n" ++
    "    let a0 := readU64 ba0 0 h0.1\n" ++
    "    let a8 := readU64ByName ba0 8 h0.2.2.2.1\n" ++
    "    let u1 := readU64 ba0 1 h0.2.1\n" ++
    "    let u3 := readU64ByName ba0 3 h0.2.2.1\n" ++
    "    let u5 := readU32 ba0 5 h0.2.2.2.2\n" ++
    "    let u5n := readU32ByName ba0 5 h0.2.2.2.2\n" ++
    "    let ba1 := writeU64 ba0 3 (0x1122334455667788 + seed) h0.2.2.1\n" ++
    "    if h1 : (3 : USize).toNat + 8 ≤ ba1.size ∧ (1 : USize).toNat + 4 ≤ ba1.size then\n" ++
    "      let ba2 := ba1.usetUInt32LE 1 0xAABBCCDD h1.2\n" ++
    "      if h2 : (3 : USize).toNat + 8 ≤ ba2.size ∧ (1 : USize).toNat + 4 ≤ ba2.size then\n" ++
    "        let r32 := readU32 ba2 1 h2.2\n" ++
    "        let r64 := readU64 ba2 3 h2.1\n" ++
    "        let okReads := a0 == 0x0706050403020100 && a8 == 0x0F0E0D0C0B0A0908 &&\n" ++
    "                       u1 == 0x0807060504030201 && u3 == 0x0A09080706050403 &&\n" ++
    "                       u5 == 0x08070605 && u5n == 0x08070605\n" ++
    "        let okWrites := r32 == 0xAABBCCDD && r64 == 0x112233445566AABB &&\n" ++
    "                        ba2.get! 0 == 0x00 && ba2.get! 1 == 0xDD && ba2.get! 2 == 0xCC &&\n" ++
    "                        ba2.get! 3 == 0xBB && ba2.get! 4 == 0xAA && ba2.get! 5 == 0x66 &&\n" ++
    "                        ba2.get! 10 == 0x11 && ba2.get! 11 == 0x0B\n" ++
    "        if okReads && okWrites then 1 + seed else 2\n" ++
    "      else 3\n" ++
    "    else 4\n" ++
    "  else 5\n\n" ++
    "@[export ba_le_cow_shared, noinline]\ndef baLeCowShared (seed : UInt64) : UInt64 :=\n" ++
    "  let ba0 := mkSeqBA 0 24 seed.toUInt8 (ByteArray.emptyWithCapacity 24)\n" ++
    "  if h : (3 : USize).toNat + 8 ≤ ba0.size ∧ (5 : USize).toNat + 4 ≤ ba0.size then\n" ++
    "    let ba1 := writeU64 ba0 3 (0xCAFEBABEDEADBEEF + seed) h.1\n" ++
    "    let ba2 := writeU32 ba0 5 0x44332211 h.2\n" ++
    "    if h1 : (3 : USize).toNat + 8 ≤ ba1.size ∧ (5 : USize).toNat + 4 ≤ ba2.size then\n" ++
    "      let vOrig64 := readU64 ba0 3 h.1\n" ++
    "      let vOrig32 := readU32 ba0 5 h.2\n" ++
    "      let vMut64  := readU64 ba1 3 h1.1\n" ++
    "      let vMut32  := readU32 ba2 5 h1.2\n" ++
    "      if vOrig64 == 0x0A09080706050403 && vOrig32 == 0x08070605 &&\n" ++
    "         vMut64 == (0xCAFEBABEDEADBEEF + seed) && vMut32 == 0x44332211 &&\n" ++
    "         ba1.get! 2 == 2 && ba1.get! 3 == (0xEF + seed.toUInt8) && ba1.get! 10 == 0xCA && ba1.get! 11 == 11 &&\n" ++
    "         ba2.get! 4 == 4 && ba2.get! 5 == 0x11 && ba2.get! 8 == 0x44 && ba2.get! 9 == 9 &&\n" ++
    "         ba0.get! 3 == 3 && ba0.get! 5 == 5 && ba0.get! 10 == 10 then 1 + seed else 2\n" ++
    "    else 3\n" ++
    "  else 4\n\n" ++
    uniqFns ++
    "end ByteArrayLETest\n"

  enableInitializersExecution
  let frontendOpts := Elab.async.set {} false
  let env? ← Elab.runFrontend src frontendOpts "ByteArrayLETest.lean" `ByteArrayLETest
  let some leEnv := env?
    | throw <| IO.userError "Elab.runFrontend failed for ByteArrayLETest"
  let lowMod ← runCore leEnv do
    match ← compileCurrentModuleToLowIR `ByteArrayLETest #[] (emitInit := true) (emitMain := false) with
    | .ok m => return m
    | .error e => throwError "compileCurrentModuleToLowIR(ByteArrayLETest) failed: {e}"
  let errs := checkModule lowMod
  if !errs.isEmpty then
    throw <| IO.userError s!"LowIR.Check(ByteArrayLETest) failed: {errs.map toString}"

  -- 1. Verify ZERO @[extern] calls to lean_byte_array_uget/uset_uint{32,64}_le anywhere in LowIR,
  --    AND verify single-block zero-branch unboxed lowering on readU64/readU32/writeU64Uniq/writeU32Uniq.
  let forbiddenSyms : Array String := #[
    "lean_byte_array_uget_uint64_le", "lean_byte_array_uset_uint64_le",
    "lean_byte_array_uget_uint32_le", "lean_byte_array_uset_uint32_le"
  ]
  let isDirectKernel (nm : String) : Option (Bool × Bool) :=
    if nm == "ByteArrayLETest.readU64._redArg" || nm == "ByteArrayLETest.readU64ByName._redArg" then
      some (true, false)
    else if nm == "ByteArrayLETest.readU32._redArg" || nm == "ByteArrayLETest.readU32ByName._redArg" then
      some (false, false)
    else if nm == "ByteArrayLETest.writeU64Uniq" || nm == "ByteArrayLETest.writeU64Uniq._redArg" then
      some (true, true)
    else if nm == "ByteArrayLETest.writeU32Uniq" || nm == "ByteArrayLETest.writeU32Uniq._redArg" then
      some (false, true)
    else none
  let mut auditedDirectKernels : Nat := 0
  for fn in lowMod.funcs do
    let optFn := LowIR.Opt.optFunc fn
    for b in optFn.blocks do
      for ins in b.instrs do
        if let .call _ sym _ _ _ := ins then
          if forbiddenSyms.contains sym then
            throw <| IO.userError s!"FORBIDDEN @[extern] call {sym} emitted in {fn.name}!"
    if (isDirectKernel fn.name).isSome then
      auditedDirectKernels := auditedDirectKernels + 1
      if optFn.blocks.size != 1 then
        throw <| IO.userError s!"EXPECTED 1 basic block (0 branches) in {fn.name}, got {optFn.blocks.size}"
      let anyCall := optFn.blocks[0]!.instrs.any Instr.isCall
      if anyCall then
        throw <| IO.userError s!"EXPECTED 0 calls in {fn.name}, found call instruction"
  let minKernels := if hasUniq then 6 else 4
  if auditedDirectKernels < minKernels then
    throw <| IO.userError s!"EXPECTED >= {minKernels} audited direct uget/uset kernels, found {auditedDirectKernels}"

  -- 2. Compile to x86-64 (Rattle) and ARM64 (DeepMind) and audit machine instructions + relocations
  let mut x86Funcs : Array EmittedFunc := #[]
  let mut armFuncs : Array EmittedArmFunc := #[]
  for fn in lowMod.funcs do
    let xef ← match compileFunc fn with
      | .ok e => pure e | .error e => throw <| IO.userError s!"x86 compile({fn.name}) failed: {e}"
    let _ ← match checkEncodeRoundTrip xef with
      | .ok n => pure n | .error e => throw <| IO.userError s!"x86 roundtrip({fn.name}) failed: {e}"
    for r in xef.relocs do
      if forbiddenSyms.contains r.symbol then
        throw <| IO.userError s!"x86 FORBIDDEN reloc {r.symbol} in {fn.name}"
    if let some (isU64, isStore) := isDirectKernel fn.name then
      if !xef.relocs.isEmpty then
        throw <| IO.userError s!"EXPECTED 0 x86 relocs in {fn.name}, got {xef.relocs.map (·.symbol)}"
      let wantSz : _root_.X86.Size := if isU64 then .b64 else .b32
      let hasDirectMem := xef.insns.any fun ins =>
        match ins.instr with
        | .move (.mov sz (.reg _ (.mem addr))) => !isStore && sz == wantSz && addr.disp == 24#64
        | .move (.mov sz (.mem addr (.reg _))) => isStore && sz == wantSz && addr.disp == 24#64
        | _ => false
      if !hasDirectMem then
        throw <| IO.userError s!"EXPECTED direct x86 mov ({repr wantSz}, disp=24, store={isStore}) in {fn.name}"
    x86Funcs := x86Funcs.push xef

    let aef ← unwrapArm (compileArmFunc fn arch)
    for r in aef.relocs do
      if forbiddenSyms.contains r.symbol then
        throw <| IO.userError s!"arm64 FORBIDDEN reloc {r.symbol} in {fn.name}"
    if let some (isU64, isStore) := isDirectKernel fn.name then
      if !aef.relocs.isEmpty then
        throw <| IO.userError s!"EXPECTED 0 arm64 relocs in {fn.name}, got {aef.relocs.map (·.symbol)}"
      let hasDirectArm := aef.insns.any fun ai =>
        match ai.instr with
        | .ldr .W64 .X64 false _ (.Offset _ 24#64) => !isStore && isU64
        | .ldr .W32 .W32 false _ (.Offset _ 24#64) => !isStore && !isU64
        | .str .X64 _ (.Offset _ 24#64) => isStore && isU64
        | .str .W32 _ (.Offset _ 24#64) => isStore && !isU64
        | _ => false
      if !hasDirectArm then
        throw <| IO.userError s!"EXPECTED direct ARM64 ldr/str (u64={isU64}, store={isStore}, #24) in {fn.name}"
    armFuncs := armFuncs.push aef

  -- 3. Emit Mach-O64 for native Apple Silicon execution in run-macos-arm64-test.sh
  let leMachO := emitArm64MachO lowMod.globals armFuncs (.macos 14 0)
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_bytearray_le_arm64") leMachO

  -- 4. Formal simulation on BOTH x86-64 Rattle and ARM64 DeepMind
  let se0 ← match linkForSim lowMod.globals x86Funcs with
    | .ok s => pure s | .error e => throw <| IO.userError s!"x86 linkForSim(ByteArrayLETest) failed: {e}"
  let initSym := LeanSilicon.Frontend.LeanCompat.moduleInitFnName leEnv `ByteArrayLETest
  let (xInitR, se1, _) ← match callSymOnX86 se0 initSym #[1] with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 init ByteArrayLETest failed: {e}"
  let mut se := LeanSilicon.Verify.BoxedSim.simDecObj se1 xInitR
  let ae0 ← unwrapArm (linkArmForSim lowMod.globals armFuncs)
  let (aInitR, _, ae1, _) ← unwrapArm (callSymOnArm64 ae0 initSym #[1])
  let mut ae := LeanSilicon.Verify.Arm64Sim.simDecObj ae1 aInitR

  for sym in #["ba_le_aligned_unaligned", "ba_le_cow_shared", "ba_le_unique_inplace"] do
    let xA0 := se.totalAllocs
    let (xg, se', _) ← match callSymOnX86 se sym #[0] 250000 with
      | .ok r => pure r | .error e => throw <| IO.userError s!"x86 {sym} failed: {e}"
    assertEq s!"x86 {sym}" xg 1
    if se'.liveAllocs != 0 then
      throw <| IO.userError s!"x86 MEMORY LEAK in {sym}: liveAllocs={se'.liveAllocs}"
    let xDelta := se'.totalAllocs - xA0
    se := se'
    let aA0 := ae.totalAllocs
    let (ag, _, ae', _) ← unwrapArm (callSymOnArm64 ae sym #[0] 250000)
    assertEq s!"arm64 {sym}" ag 1
    if ae'.liveAllocs != 0 then
      throw <| IO.userError s!"arm64 MEMORY LEAK in {sym}: liveAllocs={ae'.liveAllocs}"
    let aDelta := ae'.totalAllocs - aA0
    ae := ae'
    if sym == "ba_le_unique_inplace" && hasUniq then
      if xDelta != 1 || aDelta != 1 then
        throw <| IO.userError s!"EXPECTED exactly 1 ByteArray alloc (0 COW copies!) in {sym}, got x86={xDelta}, arm64={aDelta}"
    else if sym == "ba_le_cow_shared" then
      if xDelta != 3 || aDelta != 3 then
        throw <| IO.userError s!"EXPECTED 3 ByteArray allocs (1 orig + 2 COW copies) in {sym}, got x86={xDelta}, arm64={aDelta}"
  IO.println s!"  [BYTEARRAY-LE] aligned+unaligned uget/uset UInt64LE & UInt32LE + shared COW (3 allocs) + @* in-place (1 alloc, 0 copies) PASS ({auditedDirectKernels} direct kernels audited on x86-64 Rattle + ARM64 DeepMind, 0 @[extern] calls, 0 bounds branches, liveAllocs=0, Mach-O={leMachO.size} B)"

/-- Comprehensive software stack-allocation & frame-layout regression suite (`lean-silicon#2`):
    1. Large frames (`>= 4096` non-multiple + `> 32768` exceeding ARM64 12-bit scaled ldr/str imm),
       0-byte stack-slot non-aliasing, 16-byte slot alignment, and heavy register spills across a
       12-arg call (overflow stack args on both ARM64 and x86-64).
    2. Huge outgoing stack-arg frame (`72` args -> `outArgBytes = 512 >= 512` on ARM64, exercising
       the non-`stp`/`ldp` prologue/epilogue path with `lr`-before-`fp` restore).
    3. 80-basic-block CFG liveness convergence (exceeding the old 64-iteration cap in `LinearScan`).
    4. `@[secret]` outgoing stack-arg wipe (`10` args -> `outArgBytes > 0` on ARM64, overflow stack
       args on x86-64) + 4112-byte secret frame + void `@[secret]` `x0` zeroing on ARM64.
    5. `MiniRt.lean_scrub_stack` bounds & `UInt64.max` wraparound clamping (`bytes + 7` overflow guard)
       on both ARM64 DeepMind and x86-64 Rattle, verifying caller frame & saved `fp`/`lr` intact. -/
private def testStackAllocAudit (arch : ArmArch := .lse) : IO Unit := do
  IO.println "=== Stack Allocation & Frame Layout Audit Suite (#2) ==="

  -- 1a. 12-arg callee exercising overflow stack args + its own local slot
  let helper12Fn : LowIR.Func := {
    name := "stack_helper_12args", symbol := "stack_helper_12args", exported := true
    params := Array.range 12
    stackSlots := #[{ id := 0, sizeBytes := 32, align := 16, secret := false }]
    blocks := #[{
      id := 0, params := #[]
      instrs := #[
        .stackAddr 12 0,
        .store .w64 12 0 8,
        .store .w64 12 8 9,
        .store .w64 12 16 10,
        .store .w64 12 24 11,
        .load 13 .w64 12 0,
        .load 14 .w64 12 8,
        .load 15 .w64 12 16,
        .load 16 .w64 12 24,
        .bin 17 .add 0 1, .bin 18 .add 17 2, .bin 19 .add 18 3,
        .bin 20 .add 19 4, .bin 21 .add 20 5, .bin 22 .add 21 6,
        .bin 23 .add 22 7, .bin 24 .add 23 13, .bin 25 .add 24 14,
        .bin 26 .add 25 15, .bin 27 .add 26 16
      ]
      term := .ret (some 27)
    }]
  }

  -- 1b. Large frame (> 37 KiB): 0-byte slot, 17-byte slot, 4112-byte 16B-aligned slot,
  --     33000-byte 16B-aligned slot (> 32760 ARM64 scaled .X64 imm!), trailing 24-byte slot,
  --     plus 14 call-crossing values forcing callee-saves + spills alongside the 12-arg call.
  let largeFrameFn : LowIR.Func := Id.run do
    let mut ins : Array Instr := #[
      .stackAddr 10 0, -- 0-byte slot (clamped >= 8B, must not alias slot 1!)
      .stackAddr 11 1, -- 17-byte slot
      .stackAddr 12 2, -- 4112-byte 16B-aligned slot
      .stackAddr 13 3, -- 33000-byte 16B-aligned slot (> 32 KiB!)
      .stackAddr 14 4  -- 24-byte 16B-aligned slot at offset > 37 KiB
    ]
    -- Write distinct sentinels at boundaries of all 5 slots
    ins := ins ++ #[
      .const 20 0x1111222233334444, .store .w64 10 0 20,
      .const 21 0x5555666677778888, .store .w64 11 0 21,
      .const 22 0xAA,               .store .w8  11 16 22,
      .const 23 0xCAFEBABE00000001, .store .w64 12 0 23,
      .const 24 0xCAFEBABE00004104, .store .w64 12 4104 24,
      .const 25 0xDEADBEEF00000001, .store .w64 13 0 25,
      .const 26 0xDEADBEEF00032992, .store .w64 13 32992 26,
      .const 27 0xFEEDFACE12345678, .store .w64 14 0 27,
      .const 28 0xFEEDFACE87654321, .store .w64 14 16 28
    ]
    -- Create 14 live values (`v30..v43`) crossing a 12-arg call (forces spills on both ARM64 & x86-64!)
    for i in [0 : 14] do
      let ci := 50 + i
      ins := ins.push (.const ci (UInt64.ofNat (100 + i * 7)))
      ins := ins.push (.bin (30 + i) .add 0 ci)
    ins := ins.push (.call (some 70) "stack_helper_12args" (Array.range 12 |>.map (· + 30)))
    -- Verify 16-byte alignment of slots 2, 3, 4 and non-aliasing of slot 0 vs slot 1
    ins := ins ++ #[
      .const 71 15,
      .bin 72 .and 12 71, .bin 73 .and 13 71, .bin 74 .and 14 71,
      .bin 75 .or 72 73, .bin 76 .or 75 74, -- must be 0!
      .bin 77 .eq 10 11,                    -- must be 0 (0-byte slot != slot 1)!
      .bin 78 .or 76 77                     -- align/alias error bits (must be 0!)
    ]
    -- Read back every sentinel from all 5 slots (after the 12-arg call!)
    ins := ins ++ #[
      .load 80 .w64 10 0,
      .load 81 .w64 11 0,
      .load 82 .w8  11 16,
      .load 83 .w64 12 0,
      .load 84 .w64 12 4104,
      .load 85 .w64 13 0,
      .load 86 .w64 13 32992,
      .load 87 .w64 14 0,
      .load 88 .w64 14 16,
      .bin 90 .xor 80 20, .bin 91 .xor 81 21, .bin 92 .xor 82 22,
      .bin 93 .xor 83 23, .bin 94 .xor 84 24, .bin 95 .xor 85 25,
      .bin 96 .xor 86 26, .bin 97 .xor 87 27, .bin 98 .xor 88 28,
      .bin 100 .or 90 91, .bin 101 .or 100 92, .bin 102 .or 101 93,
      .bin 103 .or 102 94, .bin 104 .or 103 95, .bin 105 .or 104 96,
      .bin 106 .or 105 97, .bin 107 .or 106 98, .bin 108 .or 107 78
    ]
    -- Also fold all 14 live values (`v30..v43`) after the call so any spill corruption is caught
    let mut accReg := 70
    let mut nextV := 110
    for i in [0 : 14] do
      ins := ins.push (.bin nextV .add accReg (30 + i))
      accReg := nextV; nextV := nextV + 1
    -- If `v108 != 0`, return `0xBAD` else return `accReg`
    ins := ins ++ #[
      .const nextV 0xBAD,
      .select (nextV + 1) 108 nextV accReg
    ]
    return {
      name := "stack_large_frame_stress", symbol := "stack_large_frame_stress", exported := true
      params := #[0]
      stackSlots := #[
        { id := 0, sizeBytes := 0, align := 8 },
        { id := 1, sizeBytes := 17, align := 8 },
        { id := 2, sizeBytes := 4112, align := 16 },
        { id := 3, sizeBytes := 33000, align := 16 },
        { id := 4, sizeBytes := 24, align := 16 }
      ]
      blocks := #[{ id := 0, params := #[], instrs := ins, term := .ret (some (nextV + 1)) }]
    }

  -- 2. Huge outgoing stack-arg frame: 72-arg callee (`outArgBytes = 512 >= 512` on ARM64!)
  let callee72Fn : LowIR.Func := {
    name := "stack_callee_72args", symbol := "stack_callee_72args", exported := true
    params := Array.range 72
    blocks := #[{
      id := 0, params := #[]
      instrs := #[
        .bin 72 .add 0 7,
        .bin 73 .add 72 8,
        .bin 74 .add 73 40,
        .bin 75 .add 74 71
      ]
      term := .ret (some 75)
    }]
  }

  let hugeOutArgsFn : LowIR.Func := Id.run do
    let mut ins : Array Instr := #[]
    let mut args : Array VReg := #[]
    for i in [0 : 72] do
      let cV := 10 + i * 2
      let aV := 11 + i * 2
      ins := ins.push (.const cV (UInt64.ofNat (i + 1)))
      ins := ins.push (.bin aV .add 0 cV)
      args := args.push aV
    ins := ins.push (.call (some 200) "stack_callee_72args" args)
    ins := ins.push (.bin 201 .add 200 0)
    return {
      name := "stack_huge_outargs", symbol := "stack_huge_outargs", exported := true
      params := #[0]
      blocks := #[{ id := 0, params := #[], instrs := ins, term := .ret (some 201) }]
    }

  -- 3. 80-basic-block CFG liveness convergence test (> old 64-iteration cap in LinearScan)
  let idHelperFn : LowIR.Func := {
    name := "stack_id_helper", symbol := "stack_id_helper", exported := true
    params := #[0]
    blocks := #[{ id := 0, params := #[], instrs := #[], term := .ret (some 0) }]
  }

  let liveness80Fn : LowIR.Func := Id.run do
    -- Place blocks in adversarial order (0 -> 79 -> 78 -> ... -> 1 -> return) so backward
    -- dataflow MUST take >= 79 iterations to propagate `v0` from block 1 back to block 0!
    let n := 80
    let mut blocks : Array Block := #[]
    blocks := blocks.push {
      id := 0, params := #[]
      instrs := #[.const 1 1]
      term := .jmp (n - 1) #[1]
    }
    -- Emit blocks `1 .. n-1` in ascending ID order while control flows `n-1 -> n-2 -> ... -> 1`
    for bid in [1 : n] do
      let pAcc := 100 + bid
      let kOne := 200 + bid
      let nxtAcc := 300 + bid
      let callRes := 400 + bid
      if bid == 1 then
        blocks := blocks.push {
          id := 1, params := #[pAcc]
          instrs := #[.bin nxtAcc .add pAcc 0] -- uses entry param `v0` at the very end!
          term := .ret (some nxtAcc)
        }
      else
        blocks := blocks.push {
          id := bid, params := #[pAcc]
          instrs := #[
            .const kOne 1,
            .call (some callRes) "stack_id_helper" #[pAcc],
            .bin nxtAcc .add callRes kOne
          ]
          term := .jmp (bid - 1) #[nxtAcc]
        }
    return {
      name := "stack_liveness_80blocks", symbol := "stack_liveness_80blocks", exported := true
      params := #[0]
      blocks := blocks
    }

  -- 4a. `@[secret]` 10-arg callee + `@[secret]` caller with 4112-byte secret slot & 10-arg call
  --     (tests wiping `[sp .. sp + outArgBytes)` on ARM64 and overflow stack args on x86-64!)
  let secretSum10Fn : LowIR.Func := {
    name := "stack_secret_sum10", symbol := "stack_secret_sum10", exported := true
    params := Array.range 10, secret := true, noAlloc := true
    blocks := #[{
      id := 0, params := #[]
      instrs := #[
        .bin 10 .xor 0 1, .bin 11 .xor 10 2, .bin 12 .xor 11 3,
        .bin 13 .xor 12 4, .bin 14 .xor 13 5, .bin 15 .xor 14 6,
        .bin 16 .xor 15 7, .bin 17 .xor 16 8, .bin 18 .xor 17 9,
        .ctBarrier 19 18
      ]
      term := .ret (some 19)
    }]
  }

  let secretOutArgsFn : LowIR.Func := {
    name := "stack_secret_outargs", symbol := "stack_secret_outargs", exported := true
    params := #[0, 1, 2, 3], secret := true, noAlloc := true
    stackSlots := #[{ id := 0, sizeBytes := 4112, align := 16, secret := true }]
    blocks := #[{
      id := 0, params := #[]
      instrs := #[
        .stackAddr 4 0,
        .store .w64 4 0 0,
        .store .w64 4 4104 3,
        .load 5 .w64 4 0,
        .load 6 .w64 4 4104,
        .bin 7 .xor 5 1,
        .bin 8 .xor 6 2,
        .call (some 9) "stack_secret_sum10" #[0, 1, 2, 3, 5, 6, 7, 8, 2, 3],
        .memZero 4 4112
      ]
      term := .ret (some 9)
    }]
  }

  -- 4b. Void `@[secret]` function (must zero `x0` as well on ARM64!)
  let secretVoidFn : LowIR.Func := {
    name := "stack_secret_void", symbol := "stack_secret_void", exported := true
    params := #[0, 1], secret := true, noAlloc := true
    blocks := #[{
      id := 0, params := #[]
      instrs := #[.bin 2 .xor 0 1, .ctBarrier 3 2]
      term := .ret none
    }]
  }

  let auditFuncs : Array LowIR.Func := #[
    helper12Fn, largeFrameFn, callee72Fn, hugeOutArgsFn,
    idHelperFn, liveness80Fn, secretSum10Fn, secretOutArgsFn, secretVoidFn
  ]
  for fn in auditFuncs do
    let errs := checkFunc fn
    if !errs.isEmpty then
      throw <| IO.userError s!"LowIR.Check({fn.name}) failed: {errs.map toString}"

  -- Compile to BOTH x86-64 (Rattle encodeDecodes) and ARM64 (DeepMind decode round-trip)
  let mut x86Efs : Array EmittedFunc := #[]
  let mut armEfs : Array EmittedArmFunc := #[]
  for fn in auditFuncs do
    let xef ← match compileFunc fn with
      | .ok e => pure e | .error e => throw <| IO.userError s!"x86 compile({fn.name}) failed: {e}"
    let _ ← match checkEncodeRoundTrip xef with
      | .ok n => pure n | .error e => throw <| IO.userError s!"x86 roundtrip({fn.name}) failed: {e}"
    x86Efs := x86Efs.push xef
    let aef ← unwrapArm (compileArmFunc fn arch)
    armEfs := armEfs.push aef

  -- Emit Mach-O64 for native Apple Silicon execution in scripts/run-macos-arm64-test.sh
  let auditMachO := emitArm64MachO #[] armEfs (.macos 14 0)
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_stack_audit_arm64") auditMachO

  -- Link & execute on BOTH formal simulators (x86-64 Rattle & ARM64 DeepMind)
  let xse ← match linkForSim #[] x86Efs with
    | .ok s => pure s | .error e => throw <| IO.userError s!"x86 linkForSim(stackAudit) failed: {e}"
  let ase ← unwrapArm (linkArmForSim #[] armEfs)

  -- Expected for `stack_large_frame_stress(x)`:
  --   v_{30+i} = x + 100 + 7*i  for i in 0..13
  --   helper12(v30..v41) = sum_{i=0..11} (x + 100 + 7*i) = 12*x + 1200 + 7*66 = 12*x + 1662
  --   + sum_{i=0..13} (x + 100 + 7*i) = 14*x + 1400 + 7*91 = 14*x + 2037
  --   total = 26*x + 3699
  let xVal : UInt64 := 1000
  let expLarge : UInt64 := 26 * xVal + 3699
  let (xLarge, _, _) ← match callSymOnX86 xse "stack_large_frame_stress" #[xVal] 250000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 stack_large_frame_stress failed: {e}"
  assertEq "x86 stack_large_frame_stress(1000)" xLarge expLarge
  let (aLarge, _, _, _) ← unwrapArm (callSymOnArm64 ase "stack_large_frame_stress" #[xVal] 250000)
  assertEq "arm64 stack_large_frame_stress(1000)" aLarge expLarge

  -- Expected for `stack_huge_outargs(x)`:
  --   (x+1) + (x+8) + (x+9) + (x+41) + (x+72) + x = 6*x + 131
  let expHuge : UInt64 := 6 * 42 + 131
  let (xHuge, _, _) ← match callSymOnX86 xse "stack_huge_outargs" #[42] 100000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 stack_huge_outargs failed: {e}"
  assertEq "x86 stack_huge_outargs(42)" xHuge expHuge
  let (aHuge, _, _, _) ← unwrapArm (callSymOnArm64 ase "stack_huge_outargs" #[42] 100000)
  assertEq "arm64 stack_huge_outargs(42)" aHuge expHuge

  -- Expected for `stack_liveness_80blocks(x)`: x + 79
  let expLive : UInt64 := 0x123456789ABC0000 + 79
  let (xLive, _, _) ← match callSymOnX86 xse "stack_liveness_80blocks" #[0x123456789ABC0000] 100000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 stack_liveness_80blocks failed: {e}"
  assertEq "x86 stack_liveness_80blocks" xLive expLive
  let (aLive, _, _, _) ← unwrapArm (callSymOnArm64 ase "stack_liveness_80blocks" #[0x123456789ABC0000] 100000)
  assertEq "arm64 stack_liveness_80blocks" aLive expLive

  -- `@[secret]` outgoing stack-arg wipe & non-interference on BOTH x86-64 and ARM64
  -- sum10(a0,a1,a2,a3,a0,a3,a0^a1,a3^a2,a2,a3) = a0^a1^a2^a3^a0^a3^(a0^a1)^(a3^a2)^a2^a3 = a0^a2
  let secA : Array UInt64 := #[0x1111222233334444, 0x5555666677778888, 0x9999AAAABBBBCCCC, 0xDDDDEEEEFFFF0001]
  let secB : Array UInt64 := #[0xAAAA000011112222, 0xBBBB333344445555, 0xCCCC666677778888, 0xDDDD9999EEEEFFFF]
  let (xSecA, xSeA, _) ← match callSymOnX86 xse "stack_secret_outargs" secA 250000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 stack_secret_outargs(A) failed: {e}"
  let (xSecB, xSeB, _) ← match callSymOnX86 xse "stack_secret_outargs" secB 250000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 stack_secret_outargs(B) failed: {e}"
  assertEq "x86 stack_secret_outargs(A)" xSecA (secA[0]! ^^^ secA[2]!)
  assertEq "x86 stack_secret_outargs(B)" xSecB (secB[0]! ^^^ secB[2]!)
  -- Verify entire caller frame + outgoing overflow stack args (4112B slot + spills + 32B outargs)
  -- have ZERO secret residue on x86-64 (child frame callee-save slots are scrubbed by `@[secret scrub]` / `lean_scrub_stack`).
  for off in [1 : 4192] do
    let a := (0x7FFF0000 : UInt64) - UInt64.ofNat off
    if xSeA.mem.getD a 0 != xSeB.mem.getD a 0 then
      throw <| IO.userError s!"X86 SECRET STACK/OUTARG RESIDUE LEAK at [rsp-{off}]"

  let (aSecA, aRegsA, aSeA, aStepsA) ← unwrapArm (callSymOnArm64 ase "stack_secret_outargs" secA 250000)
  let (aSecB, aRegsB, aSeB, aStepsB) ← unwrapArm (callSymOnArm64 ase "stack_secret_outargs" secB 250000)
  assertEq "arm64 stack_secret_outargs(A)" aSecA (secA[0]! ^^^ secA[2]!)
  assertEq "arm64 stack_secret_outargs(B)" aSecB (secB[0]! ^^^ secB[2]!)
  checkArmSecretRegsZeroed "arm64 stack_secret_outargs(A)" aRegsA
  checkArmSecretRegsZeroed "arm64 stack_secret_outargs(B)" aRegsB
  if aStepsA != aStepsB then
    throw <| IO.userError s!"ARM64 TIMING LEAK in stack_secret_outargs: A={aStepsA}, B={aStepsB}"
  for off in [1 : 4608] do
    let a := (0x7FFF0000 : UInt64) - UInt64.ofNat off
    if aSeA.mem.getD a 0 != aSeB.mem.getD a 0 then
      throw <| IO.userError s!"ARM64 SECRET STACK/OUTARG RESIDUE LEAK at [sp-{off}]"

  -- Void `@[secret]` function on ARM64 must zero `x0` as well as `x1..x17`
  let (aVoidRet, aVoidRegs, _, _) ← unwrapArm (callSymOnArm64 ase "stack_secret_void" #[0xDEADBEEFCAFEBABE, 0x123456789ABCDEF0])
  assertEq "arm64 stack_secret_void zeros x0" aVoidRet 0
  checkArmSecretRegsZeroed "arm64 stack_secret_void" aVoidRegs

  -- 5. `MiniRt.lean_scrub_stack` bounds & `UInt64.max` wraparound test on x86-64 Rattle & ARM64 DeepMind
  let some scrubFn := (miniRtModule false false).funcs.find? (·.symbol == "lean_scrub_stack")
    | throw <| IO.userError "MiniRt missing lean_scrub_stack"
  let xScrubEf ← match compileFunc scrubFn with
    | .ok e => pure e | .error e => throw <| IO.userError s!"x86 compile(lean_scrub_stack) failed: {e}"
  let aScrubEf ← unwrapArm (compileArmFunc scrubFn arch)
  let xScrubEnv0 ← match linkForSim #[] #[xScrubEf] with
    | .ok s => pure s | .error e => throw <| IO.userError s!"x86 linkForSim(lean_scrub_stack) failed: {e}"
  let aScrubEnv0 ← unwrapArm (linkArmForSim #[] #[aScrubEf])

  -- Plant 0x5A canary above caller_sp (`0x7FFF0000..0x7FFF0040`) and dirty bytes `0xA5` below (`-1024..-32`)
  let plantStack (m0 : Std.HashMap UInt64 UInt8) : Std.HashMap UInt64 UInt8 := Id.run do
    let mut m := m0
    for i in [0 : 64] do
      m := m.insert ((0x7FFF0000 : UInt64) + UInt64.ofNat i) 0x5A
    for i in [1 : 1200] do
      m := m.insert ((0x7FFF0000 : UInt64) - UInt64.ofNat i) 0xA5
    return m

  for scrubBytes in #[0, 64, 1024, 4096, 0xFFFFFFFFFFFFFFFF] do
    let xEnv := { xScrubEnv0 with mem := plantStack xScrubEnv0.mem }
    let (_, xEnv', _) ← match callSymOnX86 xEnv "lean_scrub_stack" #[scrubBytes] 100000 with
      | .ok r => pure r | .error e => throw <| IO.userError s!"x86 lean_scrub_stack({scrubBytes}) failed: {e}"
    for i in [0 : 64] do
      let got := xEnv'.mem.getD ((0x7FFF0000 : UInt64) + UInt64.ofNat i) 0
      if got != 0x5A then
        throw <| IO.userError s!"x86 lean_scrub_stack({scrubBytes}) clobbered caller stack at +{i}: 0x{String.ofList (Nat.toDigits 16 got.toNat)}"
    if scrubBytes >= 1024 then
      let mut zeroed : Nat := 0
      for i in [1 : 1200] do
        if xEnv'.mem.getD ((0x7FFF0000 : UInt64) - UInt64.ofNat i) 0xA5 == 0 then
          zeroed := zeroed + 1
      if zeroed < 1024 then
        throw <| IO.userError s!"x86 lean_scrub_stack({scrubBytes}) zeroed only {zeroed} bytes (expected >= 1024)"

    let aEnv := { aScrubEnv0 with mem := plantStack aScrubEnv0.mem }
    let (_, _, aEnv', _) ← unwrapArm (callSymOnArm64 aEnv "lean_scrub_stack" #[scrubBytes] 100000)
    for i in [0 : 64] do
      let got := aEnv'.mem.getD ((0x7FFF0000 : UInt64) + UInt64.ofNat i) 0
      if got != 0x5A then
        throw <| IO.userError s!"arm64 lean_scrub_stack({scrubBytes}) clobbered caller stack at +{i}: 0x{String.ofList (Nat.toDigits 16 got.toNat)}"
    if scrubBytes >= 1024 then
      let mut zeroed : Nat := 0
      for i in [1 : 1200] do
        if aEnv'.mem.getD ((0x7FFF0000 : UInt64) - UInt64.ofNat i) 0xA5 == 0 then
          zeroed := zeroed + 1
      if zeroed < 1024 then
        throw <| IO.userError s!"arm64 lean_scrub_stack({scrubBytes}) zeroed only {zeroed} bytes (expected >= 1024)"

  IO.println s!"  [STACK-AUDIT] large frames (>37 KiB, 0B/17B/4112B/33000B/24B slots, 16B align, 14 spills + 12-arg call), outArgBytes=512 (72-arg call), 80-block CFG liveness, @[secret] outarg+void wipes, & lean_scrub_stack (incl. UInt64.max wrap guard) PASS on x86-64 Rattle + ARM64 DeepMind (Mach-O={auditMachO.size} B)"

/-- `LDAXR`/`STLXR` loops under injected `STLXR` failures, compared with the LSE instructions. -/
private def testArmv80Atomics : IO Unit := do
  IO.println "=== --march armv8.0-a: LDAXR/STLXR loops with injected STLXR failures ==="
  let atomFn (name : String) (i : LowIR.Instr) (ret : Option Nat) : LowIR.Func := {
    name, symbol := name, exported := true, params := #[0, 1]
    blocks := #[{ id := 0, instrs := #[i], term := .ret ret }] }
  let fns := #[
    atomFn "at_add" (.atomicFetchAdd32 2 0 1) (some 2),
    atomFn "at_sub" (.atomicSub32 0 1) none,
    atomFn "at_xchg" (.atomicXchg32 2 0 1) (some 2)]
  let rtFns := (miniRtModule true true).funcs.filter fun f =>
    f.symbol == "lean_inc_ref_huge_n" || f.symbol == "lean_uint64_once_cold"
  if rtFns.size != 2 then throw <| IO.userError "MiniRt atomic users not found"
  let initFn : LowIR.Func := {
    name := "once_init", symbol := "once_init", exported := true
    blocks := #[{ id := 0, instrs := #[.const 0 0x1122334455667788], term := .ret (some 0) }] }
  let all := (fns ++ rtFns).push initFn
  let link (arch : ArmArch) : IO ArmSimEnv := do
    unwrapArm (linkArmForSim #[] (← all.mapM fun f => unwrapArm (compileArmFunc f arch)))
  let lse ← link .lse
  let v80 ← link .armv80
  let loc : UInt64 := 0x600000
  let schedules : List (List Bool) := [[], [true], [false], [true, true, true], [true, false, true],
    List.replicate 40 true]
  let mut runs := 0
  let mut retries := 0
  -- Two sentinel words either side of the target catch any stray write.
  let seed (se : ArmSimEnv) (v : UInt64) : ArmSimEnv :=
    let m := LeanSilicon.Verify.Arm64Sim.fmWriteU64LE (LeanSilicon.Verify.Arm64Sim.fmWriteU64LE se.mem (loc - 8) 0xA5A5A5A5A5A5A5A5) (loc + 4) 0x5A5A5A5A5A5A5A5A
    { se with mem := LeanSilicon.Verify.Arm64Sim.fmWriteU32LE m loc (UInt32.ofNat (v.toNat % 2 ^ 32)) }
  let window (se : ArmSimEnv) : List UInt8 :=
    (List.range 20).map fun i => se.mem.getD (loc - 8 + UInt64.ofNat i) 0
  for (sym, hasRet) in #[("at_add", true), ("at_sub", false), ("at_xchg", true), ("lean_inc_ref_huge_n", false)] do
    for (init, arg) in #[((5 : UInt64), (3 : UInt64)), (0xFFFFFFFF, 1), (0, 0xFFFFFFFF),
        (0x80000000, 0x80000000), (0xFFFFFFF0, 0xDEADBEEF00000007)] do
      let (rL, _, sL, _) ← unwrapArm (callSymOnArm64 (seed lse init) sym #[loc, arg])
      let mut base := 0
      for sched in schedules do
        let (rV, _, sV, st) ← unwrapArm (callSymOnArm64 { seed v80 init with exclFails := sched } sym #[loc, arg])
        if hasRet then assertEq s!"v8.0 {sym}({init},{arg}) old value, schedule {sched}" rV rL
        if window sV != window sL then
          throw <| IO.userError s!"v8.0 {sym}({init},{arg}) memory differs from LSE, schedule {sched}"
        -- Each leading failure costs exactly one extra pass of the loop, and one outcome is used per STLXR.
        let fails := (sched.takeWhile id).length
        if sched.isEmpty then base := st
        let ranAtomic := sched.isEmpty || sV.exclFails.length != sched.length
        if ranAtomic then
          if sV.exclFails != sched.drop (fails + 1) then
            throw <| IO.userError s!"v8.0 {sym}: schedule {sched} left {sV.exclFails}"
          let perPass := if sym == "at_xchg" then 3 else 4
          if st != base + perPass * fails then
            throw <| IO.userError s!"v8.0 {sym}: {st} steps for {fails} failures, expected {base + perPass * fails}"
        else if sym != "lean_inc_ref_huge_n" then
          throw <| IO.userError s!"v8.0 {sym} executed no STLXR"
        runs := runs + 1
        if ranAtomic then retries := retries + fails
  -- MiniRt's once-lock, end to end: initialise, then take the already-initialised path.
  let some initAddr := v80.symAddrs["once_init"]? | throw <| IO.userError "once_init not linked"
  for sched in schedules do
    let tok : UInt64 := loc + 0x100
    let z := { v80 with mem := LeanSilicon.Verify.Arm64Sim.fmWriteU64LE (LeanSilicon.Verify.Arm64Sim.fmWriteU64LE v80.mem loc 0) tok 0, exclFails := sched }
    let (r1, _, s1, _) ← unwrapArm (callSymOnArm64 z "lean_uint64_once_cold" #[loc, tok, initAddr])
    assertEq "v8.0 lean_uint64_once_cold(first)" r1 0x1122334455667788
    assertEq "v8.0 once token: done, unlocked" (LeanSilicon.Verify.Arm64Sim.fmReadU64LE s1.mem tok) 1
    let (r2, _, s2, _) ← unwrapArm (callSymOnArm64 { s1 with exclFails := sched } "lean_uint64_once_cold" #[loc, tok, 0])
    assertEq "v8.0 lean_uint64_once_cold(second)" r2 0x1122334455667788
    assertEq "v8.0 once token after second call" (LeanSilicon.Verify.Arm64Sim.fmReadU64LE s2.mem tok) 1
    runs := runs + 2
  -- An atomic on the wiped (`secret := true`) path leaves neither x12 nor x17 behind. `LowIR.Check`
  -- rejects this function; it is compiled directly to test the wipe.
  let secFn := { atomFn "at_secret" (.atomicFetchAdd32 2 0 1) (some 2) with secret := true }
  let secSe ← unwrapArm (linkArmForSim #[] #[← unwrapArm (compileArmFunc secFn .armv80)])
  let (_, secRegs, _, _) ← unwrapArm (callSymOnArm64 { seed secSe 5 with exclFails := [true] } "at_secret" #[loc, 3])
  checkArmSecretRegsZeroed "v8.0 atomic on wiped path" secRegs
  IO.println s!"  [ARMV80-LLSC] {runs} runs match LDADDAL/SWPAL ({retries} injected STLXR failures), x12/x17 wiped"

/-- The gate accepts what v8.0 has and rejects a sample of what it does not. -/
private def testArmv80Gate : IO Unit := do
  let word (w : Nat) : IO _root_.Arm64.Instr := do
    match _root_.Arm64.decode (BitVec.ofNat 32 w) with
    | some i => return i
    | none => throw <| IO.userError s!"gate test word 0x{String.ofList (Nat.toDigits 16 w)} does not decode"
  let rejected : Array (String × Nat) := #[
    ("ldaddal w10,w11,[x9]", 0xb8ea012b), ("swpal w10,w11,[x9]", 0xb8ea812b),
    ("casal w0,w1,[x2]", 0x88e0fc41), ("msr DIT,#1", 0xd503415f), ("msr DIT,x0", 0xd51b42a0),
    ("ldapr w0,[x1]", 0xb8bfc020), ("fadd h0,h0,h0", 0x1ee02800)]
  for (nm, w) in rejected do
    if (checkArmArch .armv80 (← word w)).isOk then
      throw <| IO.userError s!"v8.0 gate accepted {nm}"
    if !(checkArmArch .lse (← word w)).isOk then
      throw <| IO.userError s!"default mode rejected {nm}"
  for (nm, w) in #[("ldaxr w11,[x9]", 0x885ffd2b), ("stlxr w17,w12,[x9]", 0x8811fd2c), ("dmb ish", 0xd5033bbf),
      ("isb", 0xd5033fdf), ("mrs x0,cntpct_el0", 0xd53be020), ("fadd d0,d0,d0", 0x1e602800)] do
    if let .error e := checkArmArch .armv80 (← word w) then
      throw <| IO.userError s!"v8.0 gate rejected {nm}: {e}"
  -- `SB` (v8.5) does not decode in the model, so check the instruction value directly.
  if (checkArmArch .armv80 (.barrier 0#4 7#3)).isOk then throw <| IO.userError "v8.0 gate accepted SB"
  -- Through the compiler: a post-v8.0 system register fails the compile in v8.0 mode only.
  let ditFn : LowIR.Func := {
    name := "rdDit", symbol := "rdDit", exported := true
    blocks := #[{ id := 0, instrs := #[.armSysRegRead 0 0x5A15], term := .ret (some 0) }] }
  if (compileArmFunc ditFn .armv80).isOk then throw <| IO.userError "v8.0 mode compiled MRS DIT"
  let _ ← unwrapArm (compileArmFunc ditFn)
  IO.println s!"  [ARMV80-GATE] {rejected.size} post-v8.0 encodings, SB and MRS DIT rejected, v8.0 forms accepted"

/-- End-to-end Lean++ v4.38.0-lnpp.4 zero-copy & `UnboxScalars` verification suite:
    1. Cross-module `--no-boxed` Zero-C (`ZeroCopyProducer` -> `ZeroCopyConsumer`):
       - `Init.System.Volatile` (`load8..64`, `store8..64`, `fence`, `cpuPause`, non-CSE/non-DCE, CT rejection)
       - `Init.Data.MutByteSlice` (LE & BE 8/16/32/64 + unaligned + OOB clamping + `zeroRange` inline loop,
         hardware `BSWAP` on x86-64 and `REV16`/`REV` on ARM64 LSE & ARMv8.0-A, 0 external calls)
       - `@* Init.Data.DmaBuf` (`fromPa`, `pa`, `asSlice`, `intoPa` via `"(#1)"` -> `.copy`, `Option (@* DmaBuf)`)
       - `unboxReturnExt` `<sym>___unbox`: 2-tuple (`UInt16 × Bool` pure & `BaseIO`), `Option UInt32`,
         `Option (UInt64 × USize)` (24B `sret`/`x8`), `ByteSpan` (2x `USize`), mixed `UInt32 × Float`
         (SysV `rax`+`xmm0`), depth-2 4-`Float` `CGRect` (ARM64 HFA `d0..d3` / SysV `sret`),
         12-`UInt64` `Point12` (96B `sret`/`x8`), and 16-`UInt32` `Block16` (`16 == maxUnboxFields`, 64B `sret`/`x8`),
         asserting 0 `lean_alloc_*` / 0 `lean_box_*` / 0 unresolved `@[extern]` calls!
    2. Boxed `ZeroCopyBoxedTest` module:
       - Full `Init.Data.ByteSpan` API (`whole`, `slice`, `drop`, `take`, `take?`, `getU8..64{LE,BE}`,
         `readU8..64{LE,BE}?`, `readU16BEAt?` + `ScalarizeLoops` `while` loop, `eqBytes`) with 0 heap allocations!
       - Thin `<sym>` boxed ABI wrapper execution via higher-order closure + `@[secret]` `@*` cell non-unboxing audit. -/
private unsafe def testZeroCopyAndUnboxSuite (arch : ArmArch := .lse) : IO Unit := do
  IO.println s!"=== Zero-Copy Systems & UnboxScalars Suite (arch={repr arch}) ==="
  if !LeanSilicon.Frontend.LeanCompat.hasUnboxScalarsSupport then
    throw <| IO.userError "EXPECTED LeanCompat.hasUnboxScalarsSupport == true on v4.38.0-lnpp.4!"

  let prodSrc :=
    "import Init.System.Volatile\n" ++
    "import Init.Data.MutByteSlice\n" ++
    "import Init.Data.DmaBuf\n" ++
    "import Init.Data.ByteSpan\n\n" ++
    "namespace ZeroCopyProducer\n\n" ++
    "structure CGPoint where\n  x : Float\n  y : Float\n\n" ++
    "structure CGSize where\n  w : Float\n  h : Float\n\n" ++
    "structure CGRect where\n  origin : CGPoint\n  size : CGSize\n\n" ++
    "structure Point12 where\n" ++
    "  x0 : UInt64\n  x1 : UInt64\n  x2 : UInt64\n  x3 : UInt64\n" ++
    "  y0 : UInt64\n  y1 : UInt64\n  y2 : UInt64\n  y3 : UInt64\n" ++
    "  z0 : UInt64\n  z1 : UInt64\n  z2 : UInt64\n  z3 : UInt64\n\n" ++
    "structure Block16 where\n" ++
    "  w0 : UInt32\n  w1 : UInt32\n  w2 : UInt32\n  w3 : UInt32\n" ++
    "  w4 : UInt32\n  w5 : UInt32\n  w6 : UInt32\n  w7 : UInt32\n" ++
    "  w8 : UInt32\n  w9 : UInt32\n  w10 : UInt32\n  w11 : UInt32\n" ++
    "  w12 : UInt32\n  w13 : UInt32\n  w14 : UInt32\n  w15 : UInt32\n\n" ++
    "@[noinline] def directLoadU16BE (addr : UInt64) : BaseIO UInt16 := MutByteSlice.rawLoadU16BE addr\n" ++
    "@[noinline] def directLoadU32BE (addr : UInt64) : BaseIO UInt32 := MutByteSlice.rawLoadU32BE addr\n" ++
    "@[noinline] def directLoadU64BE (addr : UInt64) : BaseIO UInt64 := MutByteSlice.rawLoadU64BE addr\n" ++
    "@[noinline] def directStoreU16BE (addr : UInt64) (v : UInt16) : BaseIO Unit := MutByteSlice.rawStoreU16BE addr v\n" ++
    "@[noinline] def directStoreU32BE (addr : UInt64) (v : UInt32) : BaseIO Unit := MutByteSlice.rawStoreU32BE addr v\n" ++
    "@[noinline] def directStoreU64BE (addr : UInt64) (v : UInt64) : BaseIO Unit := MutByteSlice.rawStoreU64BE addr v\n" ++
    "@[noinline] def directDmaRoundtrip (pa : UInt64) : BaseIO UInt64 := do\n" ++
    "  let d ← DmaBuf.fromPa pa\n" ++
    "  let p := d.pa\n" ++
    "  return (p ^^^ d.intoPa) + p\n\n" ++
    "@[noinline] def directVolatileOps (base : UInt64) : BaseIO UInt64 := do\n" ++
    "  Volatile.store8 base 0x5A\n" ++
    "  Volatile.store16 (base + 2) 0x1234\n" ++
    "  Volatile.store32 (base + 4) 0x89ABCDEF\n" ++
    "  Volatile.store64 (base + 8) 0x0123456789ABCDEF\n" ++
    "  Volatile.fence\n" ++
    "  Volatile.cpuPause\n" ++
    "  let a ← Volatile.load8 base\n" ++
    "  let b ← Volatile.load8 base\n" ++
    "  let _dead ← Volatile.load32 (base + 4)\n" ++
    "  let c ← Volatile.load16 (base + 2)\n" ++
    "  let d ← Volatile.load32 (base + 4)\n" ++
    "  let e ← Volatile.load64 (base + 8)\n" ++
    "  if a == 0x5A && b == 0x5A && c == 0x1234 && d == 0x89ABCDEF && e == 0x0123456789ABCDEF then\n" ++
    "    return 1\n" ++
    "  else\n" ++
    "    return 0\n\n" ++
    "@[noinline] def stepU16Bool (x : UInt16) (flag : Bool) : UInt16 × Bool :=\n" ++
    "  (x + (if flag then (7 : UInt16) else (3 : UInt16)), !flag)\n\n" ++
    "@[noinline] def ioStepU16Bool (addr : UInt64) (x : UInt16) : BaseIO (UInt16 × Bool) := do\n" ++
    "  Volatile.store16 addr x\n" ++
    "  Volatile.fence\n" ++
    "  let r ← Volatile.load16 addr\n" ++
    "  return (r + 5, r == x)\n\n" ++
    "@[noinline] def probeU32? (addr : UInt64) : BaseIO (Option UInt32) := do\n" ++
    "  let v ← Volatile.load32 addr\n" ++
    "  Volatile.cpuPause\n" ++
    "  if v == 0xFFFFFFFF then return none else return some (v ^^^ 0xA5A55A5A)\n\n" ++
    "@[noinline] def nextWord64At? (base : UInt64) (len : UInt32) (pos : USize) : BaseIO (Option (UInt64 × USize)) := do\n" ++
    "  let s := MutByteSlice.fromRawAddr base len\n" ++
    "  if pos.toUInt64 + 8 ≤ s.size.toUInt64 then\n" ++
    "    let v ← s.getU64BE pos.toUInt32\n" ++
    "    return some (v, pos + 8)\n" ++
    "  else\n" ++
    "    return none\n\n" ++
    "@[noinline] def trimSpan (off len trim : USize) : ByteSpan :=\n" ++
    "  let s : ByteSpan := { off := off, len := len }\n" ++
    "  s.slice trim (if len > trim * 2 then len - trim * 2 else 0)\n\n" ++
    "@[noinline] def tagAndScale (tag : UInt32) (v scale addend : Float) : UInt32 × Float :=\n" ++
    "  (tag + 9, v * scale + addend)\n\n" ++
    "@[noinline] def mkInsetRect (x y w h dx dy : Float) : CGRect :=\n" ++
    "  { origin := { x := x + dx, y := y + dy },\n" ++
    "    size := { w := w - (dx + dx), h := h - (dy + dy) } }\n\n" ++
    "@[noinline] def mkPoint12 (seed : UInt64) : Point12 :=\n" ++
    "  { x0 := seed + 1,  x1 := seed + 2,  x2 := seed + 3,  x3 := seed + 4,\n" ++
    "    y0 := seed + 5,  y1 := seed + 6,  y2 := seed + 7,  y3 := seed + 8,\n" ++
    "    z0 := seed + 9,  z1 := seed + 10, z2 := seed + 11, z3 := seed + 12 }\n\n" ++
    "@[noinline] def mkBlock16 (s : UInt32) : Block16 :=\n" ++
    "  { w0  := s ^^^ 0x01010101, w1  := s + 1,  w2  := s + 2,  w3  := s + 3,\n" ++
    "    w4  := s + 4,            w5  := s + 5,  w6  := s + 6,  w7  := s + 7,\n" ++
    "    w8  := s + 8,            w9  := s + 9,  w10 := s + 10, w11 := s + 11,\n" ++
    "    w12 := s + 12,           w13 := s + 13, w14 := s + 14, w15 := s ^^^ 0x80000001 }\n\n" ++
    "@[noinline] def tryAcquireDma (pa : UInt64) (ok : Bool) : BaseIO (Option (@* DmaBuf)) := do\n" ++
    "  if ok then\n" ++
    "    let d ← DmaBuf.fromPa pa\n" ++
    "    return some d\n" ++
    "  else\n" ++
    "    return none\n\n" ++
    "end ZeroCopyProducer\n"

  let consSrc :=
    "import ZeroCopyProducer\n\n" ++
    "namespace ZeroCopyConsumer\n" ++
    "open ZeroCopyProducer\n\n" ++
    "@[export zc_noboxed_suite, noinline]\n" ++
    "def runZeroC (bufAddr seed : UInt64) : BaseIO UInt64 := do\n" ++
    "  -- 1. Volatile MMIO loads/stores/fence/cpuPause + direct DmaBuf zero-cost copy\n" ++
    "  let vok ← directVolatileOps bufAddr\n" ++
    "  if vok != 1 then return 0xBAD00001\n" ++
    "  let dmaRt ← directDmaRoundtrip (bufAddr + 16)\n" ++
    "  if dmaRt != bufAddr + 16 then return 0xBAD00002\n" ++
    "  -- 2. Cross-module 2-tuple (UInt16 × Bool) pure + BaseIO + ScalarizeLoops `while`\n" ++
    "  let mut i : USize := 0\n" ++
    "  let mut cur : UInt16 := 10 + seed.toUInt16\n" ++
    "  let mut fl : Bool := true\n" ++
    "  while i < 4 do\n" ++
    "    let (nx, nf) := stepU16Bool cur fl\n" ++
    "    cur := nx + 1\n" ++
    "    fl := nf\n" ++
    "    i := i + 1\n" ++
    "  let (ioV, ioOk) ← ioStepU16Bool (bufAddr + 2) cur\n" ++
    "  if cur != 34 || !fl || ioV != 39 || !ioOk then return 0xBAD00003\n" ++
    "  -- 3. Cross-module `Option UInt32` (`probeU32?`)\n" ++
    "  Volatile.store32 (bufAddr + 4) 0xFFFFFFFF\n" ++
    "  if (← probeU32? (bufAddr + 4)).isSome then return 0xBAD00004\n" ++
    "  Volatile.store32 (bufAddr + 4) 0x12345678\n" ++
    "  match ← probeU32? (bufAddr + 4) with\n" ++
    "  | none => return 0xBAD00005\n" ++
    "  | some pv => if pv != 0xB7910C22 then return 0xBAD00006\n" ++
    "  -- 4. `@* DmaBuf` (`Option (@* DmaBuf)`) + `MutByteSlice` (LE/BE 8..64, unaligned, OOB, `zeroRange`)\n" ++
    "  match ← tryAcquireDma (bufAddr + 16) false with\n" ++
    "  | some dBad => let _ := dBad.intoPa; return 0xBAD00007\n" ++
    "  | none => pure ()\n" ++
    "  let some dma ← tryAcquireDma (bufAddr + 16) true | return 0xBAD00008\n" ++
    "  if dma.pa != bufAddr + 16 then\n" ++
    "    let _ := dma.intoPa\n" ++
    "    return 0xBAD00009\n" ++
    "  let s := dma.asSlice 80\n" ++
    "  s.setU8 7 0xCD\n" ++
    "  s.setU64LE 8 0xFFFFFFFFFFFFFFFF\n" ++
    "  s.setU32LE 16 0xFFFFFFFF\n" ++
    "  s.setU8 20 0xEF\n" ++
    "  s.zeroRange 8 12\n" ++
    "  if (← s.getU8 7) != 0xCD || (← s.getU64LE 8) != 0 || (← s.getU32LE 16) != 0 || (← s.getU8 20) != 0xEF then\n" ++
    "    let _ := dma.intoPa\n" ++
    "    return 0xBAD0000A\n" ++
    "  s.setU16LE 21 0x1122\n" ++
    "  s.setU16BE 23 0x3344\n" ++
    "  s.setU32LE 25 0x01020304\n" ++
    "  s.setU32BE 29 0xA1B2C3D4\n" ++
    "  s.setU64LE 33 0x0102030405060708\n" ++
    "  s.setU64BE 41 0x1122334455667788\n" ++
    "  let okEnd :=\n" ++
    "    (← s.getU16LE 21) == 0x1122 && (← s.getU16BE 21) == 0x2211 &&\n" ++
    "    (← s.getU16BE 23) == 0x3344 && (← s.getU16LE 23) == 0x4433 &&\n" ++
    "    (← s.getU32LE 25) == 0x01020304 && (← s.getU32BE 25) == 0x04030201 &&\n" ++
    "    (← s.getU32BE 29) == 0xA1B2C3D4 && (← s.getU32LE 29) == 0xD4C3B2A1 &&\n" ++
    "    (← s.getU64LE 33) == 0x0102030405060708 && (← s.getU64BE 33) == 0x0807060504030201 &&\n" ++
    "    (← s.getU64BE 41) == 0x1122334455667788 && (← s.getU64LE 41) == 0x8877665544332211\n" ++
    "  if !okEnd then\n" ++
    "    let _ := dma.intoPa\n" ++
    "    return 0xBAD0000B\n" ++
    "  -- Also exercise direct BE load/store single-block kernels\n" ++
    "  directStoreU16BE (bufAddr + 96) 0xCAFE\n" ++
    "  directStoreU32BE (bufAddr + 100) 0xDEADBEEF\n" ++
    "  directStoreU64BE (bufAddr + 104) 0x0123456789ABCDEF\n" ++
    "  if (← directLoadU16BE (bufAddr + 96)) != 0xCAFE ||\n" ++
    "     (← directLoadU32BE (bufAddr + 100)) != 0xDEADBEEF ||\n" ++
    "     (← directLoadU64BE (bufAddr + 104)) != 0x0123456789ABCDEF then\n" ++
    "    let _ := dma.intoPa\n" ++
    "    return 0xBAD0000C\n" ++
    "  -- OOB clamping on `s` (`len = 80`)\n" ++
    "  s.setU8 79 0x7E\n" ++
    "  s.setU64BE 76 0x9999999999999999\n" ++
    "  s.setU32LE 78 0x88888888\n" ++
    "  if (← s.getU8 79) != 0x7E || (← s.getU8 80) != 0 || (← s.getU16BE 79) != 0 ||\n" ++
    "     (← s.getU32LE 77) != 0 || (← s.getU64BE 73) != 0 then\n" ++
    "    let _ := dma.intoPa\n" ++
    "    return 0xBAD0000D\n" ++
    "  -- 5. Cross-module `Option (UInt64 × USize)` (`24B` sret / x8) inside `while` loop\n" ++
    "  s.setU64BE 48 0x1000000000000001\n" ++
    "  s.setU64BE 56 0x2000000000000002\n" ++
    "  s.setU64BE 64 0x3000000000000003\n" ++
    "  let mut pos : USize := 0\n" ++
    "  let mut wSum : UInt64 := 0\n" ++
    "  while pos < 32 do\n" ++
    "    match ← nextWord64At? (bufAddr + 64) 24 pos with\n" ++
    "    | none => break\n" ++
    "    | some (w, nextPos) =>\n" ++
    "      wSum := wSum + w\n" ++
    "      pos := nextPos\n" ++
    "  let finalPa := dma.intoPa\n" ++
    "  if finalPa != bufAddr + 16 || pos != 24 || wSum != 0x6000000000000006 then\n" ++
    "    return 0xBAD0000E\n" ++
    "  -- 6. Cross-module `ByteSpan` (2x USize)\n" ++
    "  let sp := trimSpan (10 + seed.toUSize) 50 6\n" ++
    "  if sp.off != 16 || sp.len != 38 then return 0xBAD0000F\n" ++
    "  -- 7. Cross-module mixed `UInt32 × Float` + depth-2 4-`Float` `CGRect` (0 closed-term globals)\n" ++
    "  let q4 := (seed + 4).toFloat\n" ++
    "  let (tg, sc) := tagAndScale (33 + seed.toUInt32) ((seed + 16).toFloat / q4) ((seed + 6).toFloat / q4) ((seed + 1).toFloat / q4)\n" ++
    "  if tg != 42 || sc.toUInt64 != 6 || ((sc * q4).toUInt64) != 25 then return 0xBAD00010\n" ++
    "  let rect := mkInsetRect ((seed + 40).toFloat / q4) ((seed + 80).toFloat / q4)\n" ++
    "                ((seed + 400).toFloat / q4) ((seed + 200).toFloat / q4)\n" ++
    "                ((seed + 10).toFloat / q4) ((seed + 6).toFloat / q4)\n" ++
    "  let rx2 := (rect.origin.x * q4).toUInt64\n" ++
    "  let ry2 := (rect.origin.y * q4).toUInt64\n" ++
    "  let rw := rect.size.w.toUInt64\n" ++
    "  let rh := rect.size.h.toUInt64\n" ++
    "  if rx2 != 50 || ry2 != 86 || rw != 95 || rh != 47 then return 0xBAD00011\n" ++
    "  -- 8. Cross-module 12-`UInt64` `Point12` (96B) & 16-`UInt32` `Block16` (16 == maxUnboxFields, 64B)\n" ++
    "  let pt := mkPoint12 (100 + seed)\n" ++
    "  let ptSum := pt.x0 + pt.x1 + pt.x2 + pt.x3 + pt.y0 + pt.y1 + pt.y2 + pt.y3 + pt.z0 + pt.z1 + pt.z2 + pt.z3\n" ++
    "  if pt.x0 != 101 || pt.z3 != 112 || ptSum != 1278 then return 0xBAD00012\n" ++
    "  let blk := mkBlock16 (0x10 + seed.toUInt32)\n" ++
    "  if blk.w0 != (0x10 ^^^ 0x01010101) || blk.w1 != 0x11 || blk.w7 != 0x17 ||\n" ++
    "     blk.w14 != 0x1E || blk.w15 != (0x10 ^^^ 0x80000001) then\n" ++
    "    return 0xBAD00013\n" ++
    "  return 0x5A435F4F4B5F3234\n\n" ++
    "end ZeroCopyConsumer\n"

  enableInitializersExecution
  let zcTmpDir : System.FilePath := "build/zc_tmp"
  IO.FS.createDirAll zcTmpDir
  searchPathRef.modify fun sp =>
    if sp.contains zcTmpDir then sp else zcTmpDir :: sp
  let frontendOpts := Elab.async.set {} false

  let some prodEnv ← Elab.runFrontend prodSrc frontendOpts "ZeroCopyProducer.lean" `ZeroCopyProducer
    | throw <| IO.userError "Elab.runFrontend failed for ZeroCopyProducer"
  Lean.writeModule prodEnv (zcTmpDir / "ZeroCopyProducer.olean")

  enableInitializersExecution
  let some consEnv ← Elab.runFrontend consSrc frontendOpts "ZeroCopyConsumer.lean" `ZeroCopyConsumer
    | throw <| IO.userError "Elab.runFrontend failed for ZeroCopyConsumer"

  let prodMod ← runCore prodEnv do
    match ← compileCurrentModuleToLowIR `ZeroCopyProducer #[] (emitInit := false) (emitMain := false) (skipBoxed := true) with
    | .ok m => return m
    | .error e => throwError "compileCurrentModuleToLowIR(ZeroCopyProducer) failed: {e}"
  let consMod ← runCore consEnv do
    match ← compileCurrentModuleToLowIR `ZeroCopyConsumer #[] (emitInit := false) (emitMain := false) (skipBoxed := true) with
    | .ok m => return m
    | .error e => throwError "compileCurrentModuleToLowIR(ZeroCopyConsumer) failed: {e}"

  for (lbl, m) in #[("ZeroCopyProducer", prodMod), ("ZeroCopyConsumer", consMod)] do
    let errs := checkModule m
    if !errs.isEmpty then
      throw <| IO.userError s!"LowIR.Check({lbl}) failed: {errs.map toString}"

  -- Audit 1: Volatile Opt preservation (non-CSE/non-DCE) & LowIR.Check @[secret] rejection
  let some volFn := prodMod.funcs.find? (·.name == "ZeroCopyProducer.directVolatileOps")
    | throw <| IO.userError "missing ZeroCopyProducer.directVolatileOps in LowIR"
  let optVol := LowIR.Opt.optFunc volFn
  let vLoads := optVol.blocks.foldl (fun acc b => b.instrs.foldl (fun n i => match i with | .volatileLoad .. => n + 1 | _ => n) acc) 0
  let vStores := optVol.blocks.foldl (fun acc b => b.instrs.foldl (fun n i => match i with | .volatileStore .. => n + 1 | _ => n) acc) 0
  let vBarriers := optVol.blocks.foldl (fun acc b => b.instrs.foldl (fun n i => match i with | .memBarrier .full => n + 1 | _ => n) acc) 0
  let vPauses := optVol.blocks.foldl (fun acc b => b.instrs.foldl (fun n i => match i with | .hwPause => n + 1 | _ => n) acc) 0
  assertEq "Volatile Opt preserves all 6 volatileLoads (incl. dup + dead)" (UInt64.ofNat vLoads) 6
  assertEq "Volatile Opt preserves all 4 volatileStores" (UInt64.ofNat vStores) 4
  assertEq "Volatile Opt preserves full memBarrier" (UInt64.ofNat vBarriers) 1
  assertEq "Volatile Opt preserves hwPause" (UInt64.ofNat vPauses) 1
  if (LowIR.checkFunc { volFn with secret := true }).isEmpty then
    throw <| IO.userError "LowIR.Check failed to reject Volatile.* inside @[secret] function!"

  -- Audit 2: Zero-C `--no-boxed` purity across ALL functions in Producer & Consumer:
  -- 0 `lean_alloc_*`, 0 `lean_box_*`, 0 `@[extern]` C calls, and Consumer calls ONLY `___unbox` / `direct*`!
  let expectedUnboxSyms : Array String := #[
    "l_ZeroCopyProducer_stepU16Bool___unbox",
    "l_ZeroCopyProducer_ioStepU16Bool___unbox",
    "l_ZeroCopyProducer_probeU32_x3f___unbox",
    "l_ZeroCopyProducer_nextWord64At_x3f___unbox",
    "l_ZeroCopyProducer_trimSpan___unbox",
    "l_ZeroCopyProducer_tagAndScale___unbox",
    "l_ZeroCopyProducer_mkInsetRect___unbox",
    "l_ZeroCopyProducer_mkPoint12___unbox",
    "l_ZeroCopyProducer_mkBlock16___unbox",
    "l_ZeroCopyProducer_tryAcquireDma___unbox"
  ]
  for usym in expectedUnboxSyms do
    let some ufn := prodMod.funcs.find? (·.symbol == usym)
      | throw <| IO.userError s!"EXPECTED unboxed entrypoint {usym} in ZeroCopyProducer (got {prodMod.funcs.map (·.symbol)})"
    let boxedSym := (usym.dropEnd "___unbox".length).toString
    if prodMod.funcs.any (·.symbol == boxedSym) then
      throw <| IO.userError s!"EXPECTED --no-boxed to omit unreferenced boxed wrapper {boxedSym}!"
    if ufn.blocks.any (fun b => b.instrs.any Instr.isCall) then
      throw <| IO.userError s!"EXPECTED 0 calls inside ZeroCopyProducer.{ufn.symbol}!"

  for fn in prodMod.funcs ++ consMod.funcs do
    for b in fn.blocks do
      for ins in b.instrs do
        if let .call _ sym _ _ _ := ins then
          if sym.startsWith "lean_alloc" || sym.startsWith "lean_box" ||
             sym.startsWith "lean_volatile" || sym.startsWith "lean_mut_byte_slice" ||
             sym.startsWith "lean_dma_buf" then
            throw <| IO.userError s!"FORBIDDEN runtime/extern call {sym} in Zero-C function {fn.name}!"
  let some runZeroCFn := consMod.funcs.find? (·.symbol == "zc_noboxed_suite")
    | throw <| IO.userError "missing zc_noboxed_suite in ZeroCopyConsumer"
  for b in runZeroCFn.blocks do
    for ins in b.instrs do
      if let .call _ sym _ _ _ := ins then
        if !(sym.endsWith "___unbox" || sym.startsWith "l_ZeroCopyProducer_direct") then
          throw <| IO.userError s!"UNEXPECTED call {sym} in zc_noboxed_suite (expected only ___unbox / direct* Zero-C calls)!"

  -- Compile Producer & Consumer to x86-64 (Rattle) and ARM64 (DeepMind) + audit hardware BSWAP / REV*
  let compileX86All (m : LowIR.Module) : IO (Array EmittedFunc) := do
    let mut out : Array EmittedFunc := #[]
    for fn in m.funcs do
      let ef ← match compileFunc fn with
        | .ok e => pure e | .error e => throw <| IO.userError s!"x86 compile({fn.name}) failed: {e}"
      let _ ← match checkEncodeRoundTrip ef with
        | .ok n => pure n | .error e => throw <| IO.userError s!"x86 roundtrip({fn.name}) failed: {e}"
      out := out.push ef
    return out
  let compileArmAll (m : LowIR.Module) : IO (Array EmittedArmFunc) := do
    let mut out : Array EmittedArmFunc := #[]
    for fn in m.funcs do
      out := out.push (← unwrapArm (compileArmFunc fn arch))
    return out

  let prodX86 ← compileX86All prodMod
  let consX86 ← compileX86All consMod
  let prodArm ← compileArmAll prodMod
  let consArm ← compileArmAll consMod

  -- Audit hardware BSWAP on x86-64 and REV16 / REV W / REV X on ARM64 (LSE & ARMv8.0-A)
  for (fnSym, is64, is16) in #[
      ("l_ZeroCopyProducer_directLoadU16BE", false, true),
      ("l_ZeroCopyProducer_directStoreU16BE", false, true),
      ("l_ZeroCopyProducer_directLoadU32BE", false, false),
      ("l_ZeroCopyProducer_directStoreU32BE", false, false),
      ("l_ZeroCopyProducer_directLoadU64BE", true, false),
      ("l_ZeroCopyProducer_directStoreU64BE", true, false)] do
    let some xef := prodX86.find? (·.symbol == fnSym)
      | throw <| IO.userError s!"missing x86 {fnSym}"
    if !xef.relocs.isEmpty then
      throw <| IO.userError s!"EXPECTED 0 x86 relocs in {fnSym}, got {xef.relocs.map (·.symbol)}"
    let wantX86Sz : _root_.X86.Size16Up := if is64 then .b64 else .b32
    let hasBswap := xef.insns.any fun ins =>
      match ins.instr with
      | .move (.bswap sz _) => sz == wantX86Sz
      | _ => false
    if !hasBswap then
      throw <| IO.userError s!"EXPECTED hardware BSWAP ({repr wantX86Sz}) in x86 {fnSym}"
    let some aef := prodArm.find? (·.symbol == fnSym)
      | throw <| IO.userError s!"missing arm64 {fnSym}"
    if !aef.relocs.isEmpty then
      throw <| IO.userError s!"EXPECTED 0 arm64 relocs in {fnSym}, got {aef.relocs.map (·.symbol)}"
    let hasRev := aef.insns.any fun ai =>
      match ai.instr with
      | .dataProc1 .W32 .REV16 _ _ => is16
      | .dataProc1 .W32 .REV _ _   => !is64 && !is16
      | .dataProc1 .W64 .REV _ _   => is64
      | _ => false
    if !hasRev then
      throw <| IO.userError s!"EXPECTED hardware REV16/REV in arm64 {fnSym} (arch={repr arch})"

  -- Write object files for native macOS & freestanding QEMU x86-64 / ARM64 (LSE + Cortex-A53) tests
  if arch == .lse then
    IO.FS.writeBinFile "build/lean_silicon_zerocopy_prod.o" (emitObject prodMod.globals prodX86)
    IO.FS.writeBinFile "build/lean_silicon_zerocopy_cons.o" (emitObject consMod.globals consX86)
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_zerocopy_prod_arm64")
    (emitArm64MachO prodMod.globals prodArm (.macos 14 0))
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_zerocopy_cons_arm64")
    (emitArm64MachO consMod.globals consArm (.macos 14 0))
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_zerocopy_prod_arm64_elf")
    (emitArm64Object prodMod.globals prodArm)
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_zerocopy_cons_arm64_elf")
    (emitArm64Object consMod.globals consArm)

  -- Execute linked Zero-C Producer + Consumer on Rattle x86-64 & DeepMind ARM64 formal simulators!
  let xZc0 ← match linkForSim (prodMod.globals ++ consMod.globals) (prodX86 ++ consX86) with
    | .ok s => pure s | .error e => throw <| IO.userError s!"x86 linkForSim(ZeroCopy) failed: {e}"
  let aZc0 ← unwrapArm (linkArmForSim (prodMod.globals ++ consMod.globals) (prodArm ++ consArm))
  let zcBufAddr : UInt64 := 0x690000
  let dirty128 := ByteArray.mk (Array.replicate 128 0xCC)
  let xZcSeed := { xZc0 with mem := LeanSilicon.Verify.BoxedSim.fmWriteBytes xZc0.mem zcBufAddr dirty128 }
  let (xZcRes, xZcEnd, xZcSteps) ← match callSymOnX86 xZcSeed "zc_noboxed_suite" #[zcBufAddr, 0] 300000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 zc_noboxed_suite failed: {e}"
  assertEq "x86 zc_noboxed_suite" xZcRes 0x5A435F4F4B5F3234
  assertEq "x86 zc_noboxed_suite 0 heap allocs" (UInt64.ofNat xZcEnd.totalAllocs) 0
  assertEq "x86 zc_noboxed_suite zeroRange mem[24..27]" (UInt64.ofNat (LeanSilicon.Verify.BoxedSim.fmReadU32LE xZcEnd.mem (zcBufAddr + 24))) 0

  let aZcSeed := { aZc0 with mem := LeanSilicon.Verify.Arm64Sim.fmWriteBytes aZc0.mem zcBufAddr dirty128 }
  let (aZcRes, _, aZcEnd, aZcSteps) ← unwrapArm (callSymOnArm64 aZcSeed "zc_noboxed_suite" #[zcBufAddr, 0] 300000)
  assertEq s!"arm64({repr arch}) zc_noboxed_suite" aZcRes 0x5A435F4F4B5F3234
  assertEq s!"arm64({repr arch}) zc_noboxed_suite 0 heap allocs" (UInt64.ofNat aZcEnd.totalAllocs) 0
  assertEq s!"arm64({repr arch}) zc_noboxed_suite zeroRange mem[24..27]" (UInt64.ofNat (LeanSilicon.Verify.Arm64Sim.fmReadU32LE aZcEnd.mem (zcBufAddr + 24))) 0
  IO.println s!"  [ZERO-C-SIM] cross-module --no-boxed (Volatile + MutByteSlice BSWAP/REV* + @* DmaBuf + 10 ___unbox shapes up to 16 leaves): PASS (x86={xZcSteps} steps, arm64={aZcSteps} steps, 0 heap allocs, 0 extern shims)"

  -- Part 2: Boxed `ZeroCopyBoxedTest` (`Init.Data.ByteSpan` 0-alloc pipeline + thin `<sym>` wrapper + `@[secret]` `@*` non-unboxing)
  let boxedZcSrc :=
    "import Init.Data.ByteSpan\n" ++
    "import Init.Data.CT\n\n" ++
    "namespace ZeroCopyBoxedTest\n\n" ++
    "@[secret]\n" ++
    "structure SecretVaultCell where\n" ++
    "  a0 : UInt64\n  a1 : UInt64\n  a2 : UInt64\n  a3 : UInt64\n\n" ++
    "@[noinline] def mkSecretCell (x : UInt64) : @* SecretVaultCell :=\n" ++
    "  ⟨x, x + 1, x + 2, x + 3⟩\n\n" ++
    "@[noinline, secret] def consumeSecretCell (c : @* SecretVaultCell) : UInt64 :=\n" ++
    "  declassify% \"cell\" (c.a0 ^^^ c.a1 ^^^ c.a2 ^^^ c.a3)\n\n" ++
    "@[noinline] def applyClosure {α β : Type} (f : α → β) (x : α) : β := f x\n\n" ++
    "@[noinline] def mkPairForClosure (x : UInt16) : UInt16 × Bool := (x + 11, x == 10)\n\n" ++
    "@[noinline] def mkSeq24 (i : Nat) (ba : @* ByteArray) : @* ByteArray :=\n" ++
    "  if i < 24 then mkSeq24 (i + 1) (ba.push (UInt8.ofNat (i + 1))) else ba\n\n" ++
    "@[noinline]\n" ++
    "def parseSpanZeroAlloc (ba : @& ByteArray) : UInt64 :=\n" ++
    "  let full := ByteSpan.whole ba\n" ++
    "  if full.off != 0 || full.size != 24 || full.isEmpty then 0xBAD10001\n" ++
    "  else\n" ++
    "    let mid := (full.drop 2).take 16\n" ++
    "    if mid.off != 2 || mid.len != 16 then 0xBAD10002\n" ++
    "    else if ByteSpan.getU8 ba mid 0 != 0x03 || ByteSpan.getU8 ba mid 16 != 0 ||\n" ++
    "            ByteSpan.getU16LE ba mid 0 != 0x0403 || ByteSpan.getU16BE ba mid 0 != 0x0304 ||\n" ++
    "            ByteSpan.getU32LE ba mid 0 != 0x06050403 || ByteSpan.getU32BE ba mid 0 != 0x03040506 ||\n" ++
    "            ByteSpan.getU64LE ba mid 0 != 0x0A09080706050403 || ByteSpan.getU64BE ba mid 0 != 0x030405060708090A ||\n" ++
    "            ByteSpan.getU64BE ba mid 10 != 0 then 0xBAD10003\n" ++
    "    else\n" ++
    "      match ByteSpan.take? mid 6 with\n" ++
    "      | none => 0xBAD10004\n" ++
    "      | some (hd, tl) =>\n" ++
    "        if hd.off != 2 || hd.len != 6 || tl.off != 8 || tl.len != 10 || (ByteSpan.take? mid 17).isSome then 0xBAD10005\n" ++
    "        else\n" ++
    "          match ByteSpan.readU8? ba mid with\n" ++
    "          | none => 0xBAD10006\n" ++
    "          | some (r8, s1) =>\n" ++
    "            match ByteSpan.readU16BE? ba s1 with\n" ++
    "            | none => 0xBAD10007\n" ++
    "            | some (r16, s2) =>\n" ++
    "              match ByteSpan.readU32LE? ba s2 with\n" ++
    "              | none => 0xBAD10008\n" ++
    "              | some (r32, s3) =>\n" ++
    "                match ByteSpan.readU64BE? ba s3 with\n" ++
    "                | none => 0xBAD10009\n" ++
    "                | some (r64, s4) =>\n" ++
    "                  if r8 != 0x03 || r16 != 0x0405 || r32 != 0x09080706 ||\n" ++
    "                     r64 != 0x0A0B0C0D0E0F1011 || (ByteSpan.readU16LE? ba s4).isSome then 0xBAD1000A\n" ++
    "                  else\n" ++
    "                    let (posEnd, sum16) := Id.run do\n" ++
    "                      let mut pos : USize := 0\n" ++
    "                      let mut acc : UInt64 := 0\n" ++
    "                      while pos < 8 do\n" ++
    "                        match ByteSpan.readU16BEAt? ba hd pos with\n" ++
    "                        | none => break\n" ++
    "                        | some (v, npos) =>\n" ++
    "                          acc := acc + v.toUInt64\n" ++
    "                          pos := npos\n" ++
    "                      return (pos, acc)\n" ++
    "                    let sub1 := ByteSpan.slice full 4 6\n" ++
    "                    let sub2 := (full.drop 4).take 6\n" ++
    "                    let sub3 := ByteSpan.slice full 5 6\n" ++
    "                    if posEnd != 6 || sum16 != 0x0F12 ||\n" ++
    "                       !ByteSpan.eqBytes ba sub1 ba sub2 || ByteSpan.eqBytes ba sub1 ba sub3 then\n" ++
    "                      0xBAD1000B\n" ++
    "                    else\n" ++
    "                      0x425350414E5F4F4B\n\n" ++
    "@[export zc_bytespan_boxed_suite, noinline]\n" ++
    "def runByteSpanBoxed (seed : UInt64) : UInt64 :=\n" ++
    "  let ba := mkSeq24 0 (ByteArray.emptyWithCapacity 24)\n" ++
    "  let r1 := parseSpanZeroAlloc ba\n" ++
    "  let r2 := parseSpanZeroAlloc ba\n" ++
    "  let (cw, cf) := applyClosure mkPairForClosure 10\n" ++
    "  let secXor := consumeSecretCell (mkSecretCell seed)\n" ++
    "  let wantXor := seed ^^^ (seed + 1) ^^^ (seed + 2) ^^^ (seed + 3)\n" ++
    "  if r1 == 0x425350414E5F4F4B && r2 == 0x425350414E5F4F4B && cw == 21 && cf && secXor == wantXor then\n" ++
    "    0x425350414E5F4F4B\n" ++
    "  else\n" ++
    "    0xBAD100FF\n\n" ++
    "end ZeroCopyBoxedTest\n"

  enableInitializersExecution
  let some bzcEnv ← Elab.runFrontend boxedZcSrc frontendOpts "ZeroCopyBoxedTest.lean" `ZeroCopyBoxedTest
    | throw <| IO.userError "Elab.runFrontend failed for ZeroCopyBoxedTest"
  let bzcMod ← runCore bzcEnv do
    match ← compileCurrentModuleToLowIR `ZeroCopyBoxedTest #[] (emitInit := true) (emitMain := false) (skipBoxed := false) with
    | .ok m => return m
    | .error e => throwError "compileCurrentModuleToLowIR(ZeroCopyBoxedTest) failed: {e}"
  let bzcErrs := checkModule bzcMod
  if !bzcErrs.isEmpty then
    throw <| IO.userError s!"LowIR.Check(ZeroCopyBoxedTest) failed: {bzcErrs.map toString}"

  -- Safety Audit 3: `@[secret]` / `@*` cell (`mkSecretCell`, `consumeSecretCell`) MUST NOT be unboxed!
  for fn in bzcMod.funcs do
    if (fn.symbol.splitOn "SecretCell").length > 1 && fn.symbol.endsWith "___unbox" then
      throw <| IO.userError s!"SAFETY VIOLATION: @[secret] / @* cell function {fn.symbol} was unboxed!"
  -- Meanwhile `mkPairForClosure` MUST have BOTH `___unbox` AND thin boxed wrapper `<sym>`!
  if !bzcMod.funcs.any (·.symbol == "l_ZeroCopyBoxedTest_mkPairForClosure___unbox") ||
     !bzcMod.funcs.any (·.symbol == "l_ZeroCopyBoxedTest_mkPairForClosure") then
    throw <| IO.userError "EXPECTED both ___unbox and thin boxed wrapper for mkPairForClosure!"
  -- And `parseSpanZeroAlloc` MUST have 0 heap allocation calls!
  let some parseSpanFn := bzcMod.funcs.find? (·.symbol == "l_ZeroCopyBoxedTest_parseSpanZeroAlloc")
    | throw <| IO.userError "missing l_ZeroCopyBoxedTest_parseSpanZeroAlloc"
  for b in parseSpanFn.blocks do
    for ins in b.instrs do
      if let .call _ sym _ _ _ := ins then
        if sym.startsWith "lean_alloc" || sym.startsWith "lean_box" then
          throw <| IO.userError s!"EXPECTED 0 heap allocs in zc_parse_span_zero_alloc, found {sym}!"

  let bzcX86 ← compileX86All bzcMod
  let bzcArm ← compileArmAll bzcMod
  IO.FS.writeBinFile (armObjPath arch "lean_silicon_zerocopy_boxed_arm64")
    (emitArm64MachO bzcMod.globals bzcArm (.macos 14 0))

  let bzcInitSym := LeanSilicon.Frontend.LeanCompat.moduleInitFnName bzcEnv `ZeroCopyBoxedTest
  let xB0 ← match linkForSim bzcMod.globals bzcX86 with
    | .ok s => pure s | .error e => throw <| IO.userError s!"x86 linkForSim(ZeroCopyBoxedTest) failed: {e}"
  let (xBInit, xB1, _) ← match callSymOnX86 xB0 bzcInitSym #[1] with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 init ZeroCopyBoxedTest failed: {e}"
  let xB2 := LeanSilicon.Verify.BoxedSim.simDecObj xB1 xBInit
  let (xBRes, xB3, _) ← match callSymOnX86 xB2 "zc_bytespan_boxed_suite" #[7] 300000 with
    | .ok r => pure r | .error e => throw <| IO.userError s!"x86 zc_bytespan_boxed_suite failed: {e}"
  assertEq "x86 zc_bytespan_boxed_suite(7)" xBRes 0x425350414E5F4F4B
  if xB3.liveAllocs != 0 then
    throw <| IO.userError s!"x86 MEMORY LEAK in zc_bytespan_boxed_suite: liveAllocs={xB3.liveAllocs}"

  let aB0 ← unwrapArm (linkArmForSim bzcMod.globals bzcArm)
  let (aBInit, _, aB1, _) ← unwrapArm (callSymOnArm64 aB0 bzcInitSym #[1])
  let aB2 := LeanSilicon.Verify.Arm64Sim.simDecObj aB1 aBInit
  let (aBRes, _, aB3, _) ← unwrapArm (callSymOnArm64 aB2 "zc_bytespan_boxed_suite" #[7] 300000)
  assertEq s!"arm64({repr arch}) zc_bytespan_boxed_suite(7)" aBRes 0x425350414E5F4F4B
  if aB3.liveAllocs != 0 then
    throw <| IO.userError s!"arm64 MEMORY LEAK in zc_bytespan_boxed_suite: liveAllocs={aB3.liveAllocs}"
  IO.println s!"  [BYTESPAN-UNBOX] Init.Data.ByteSpan (0 allocs in parseSpanZeroAlloc) + thin boxed wrapper + @[secret] @* cell preservation PASS (liveAllocs=0)"

private unsafe def testArm64Suite (env : Environment) : IO Unit := do
  testArm64Secret env
  testArm64Boxed env
  testByteArrayLE env
  testFloatSuite env
  testHardwareOps
  testMiniCompilerAndRt
  testStackAllocAudit
  testZeroCopyAndUnboxSuite
  testArmv80Atomics
  testArmv80Gate
  IO.println "=== ARM64 suites again with --march armv8.0-a ==="
  testArm64Secret env .armv80
  testArm64Boxed env .armv80
  testByteArrayLE env .armv80
  testFloatSuite env .armv80
  testMiniCompilerAndRt .armv80
  testStackAllocAudit .armv80
  testZeroCopyAndUnboxSuite .armv80

unsafe def main : IO UInt32 := do
  IO.println "=== lean-silicon Phase 1: Native x86-64 Verification Suite ==="
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `LeanSilicon.Test.SecretFixtures },
    { module := `LeanSilicon.Test.BoxedFixtures },
    { module := `LeanSilicon.Test.FloatFixtures }
  ] {} 0 (loadExts := true)
  let ctEq4Ef   ← compileCheckedEnvDecl env ``LeanSilicon.Test.Fixtures.ctEq4
  let selBitEf  ← compileCheckedEnvDecl env ``LeanSilicon.Test.Fixtures.selectBit
  let selMaskEf ← compileCheckedEnvDecl env ``LeanSilicon.Test.Fixtures.selectMask
  let carryEf   ← compileCheckedEnvDecl env ``LeanSilicon.Test.Fixtures.carryOf
  let mixEf     ← compileCheckedEnvDecl env ``LeanSilicon.Test.Fixtures.mix64
  let iterMixEf ← compileCheckedEnvDecl env ``LeanSilicon.Test.Fixtures.iterMix
  let leakyEf   ← testLeakyGate env
  simCtEq4 ctEq4Ef
  simSelectBit selBitEf
  simSelectMask selMaskEf
  simCarryOf carryEf
  simMix64 mixEf
  simIterMix iterMixEf
  let wipeEf ← testStackWipe
  let ctMemEqEf ← testCtMemEq

  IO.FS.createDirAll "build"
  let cleanFuncs := #[ctEq4Ef, selBitEf, selMaskEf, carryEf, mixEf, iterMixEf, wipeEf, ctMemEqEf]
  let cleanCount := cleanFuncs.size
  let cleanObj := emitObject #[] cleanFuncs
  let cleanSize := cleanObj.size
  IO.FS.writeBinFile "build/lean_silicon_demo.o" cleanObj
  let leakyObj := emitObject #[] #[leakyEf]
  let leakySize := leakyObj.size
  IO.FS.writeBinFile "build/lean_silicon_leaky.o" leakyObj
  IO.println s!"  [ELF64]      wrote build/lean_silicon_demo.o ({cleanSize} bytes, {cleanCount} funcs)"
  IO.println s!"  [ELF64]      wrote build/lean_silicon_leaky.o ({leakySize} bytes, 1 leaky control)"
  testBoxedModule env
  testArm64Suite env
  IO.println "=== ALL PHASE 1 & PHASE 2 (X86-64 + ARM64) IN-PROCESS TESTS PASSED ==="
  return 0

end LeanSilicon.Test.Main

unsafe def main : IO UInt32 := LeanSilicon.Test.Main.main
