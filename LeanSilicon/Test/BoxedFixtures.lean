/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later

  General boxed Lean 4 test fixtures for lean-silicon.
  Exercises: inductive ADTs, heap constructors, recursion, RC (inc/dec),
  FBIP (reset/reuse), higher-order closures (pap + lean_apply_1/2, partial &
  over-application), heap-boxed UInt64 in Option/Prod, Nat arithmetic,
  dynamic Array (push/get/set/COW), String (literals/append/eq/length),
  ByteArray (push/get/size), static SimpleGroundExpr globals, closed terms,
  and IO monad (void RealWorld parameter stripping).
-/

namespace LeanSilicon.Test.BoxedFixtures

/-! ### 1. Top-level persistent globals (`SimpleGroundExpr` + closed terms) -/

def defaultScale : Nat := 7
def fixedGreeting : String := "hello lean-silicon"
def fixedSuffix : String := "!"
def smallList : List Nat := [10, 20, 30]

/-! ### 2. Inductive ADTs, recursion, RC & FBIP (`reset`/`reuse`) -/

inductive IntTree where
  | leaf : IntTree
  | node : Nat → IntTree → IntTree → IntTree

@[noinline] def treeInsert (x : Nat) : IntTree → IntTree
  | .leaf => .node x .leaf .leaf
  | .node v l r =>
    if x < v then .node v (treeInsert x l) r
    else if v < x then .node v l (treeInsert x r)
    else .node v l r

@[noinline] def treeSum : IntTree → Nat
  | .leaf => 0
  | .node v l r => v + treeSum l + treeSum r

@[noinline] def listBuildAux : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => listBuildAux n ((n + 1) :: acc)

@[noinline] def listBuild (n : Nat) : List Nat :=
  listBuildAux n []

@[noinline] def listSumAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => listSumAux (acc + x) xs

@[noinline] def listSum (xs : List Nat) : Nat :=
  listSumAux 0 xs

@[noinline] def listReverseAux : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => listReverseAux xs (x :: acc)

@[noinline] def listReverse (xs : List Nat) : List Nat :=
  listReverseAux xs []

@[noinline] def buildTreeLoop (i n : Nat) (t : IntTree) : IntTree :=
  if i < n then
    -- Insert values in a scrambled order to build both left & right subtrees
    let key := (i * 7 + 3) % n
    buildTreeLoop (i + 1) n (treeInsert key t)
  else
    t

@[noinline] def testTree (n : UInt64) : UInt64 :=
  let t := buildTreeLoop 0 n.toNat .leaf
  (treeSum t).toUInt64

@[noinline] def testListFbip (n : UInt64) : UInt64 :=
  let xs := listBuild n.toNat
  let ys := listReverse xs
  (listSum ys).toUInt64

/-! ### 3. Higher-order functions & closures (`pap`, `lean_apply_1`, `lean_apply_2`) -/

@[noinline] def addK (k x : Nat) : Nat := k + x

@[noinline] def makeAdder (k : Nat) : Nat → Nat := addK k

@[noinline] def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

@[noinline] def listMap (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: listMap f xs

@[noinline] def listFoldl (f : Nat → Nat → Nat) (acc : Nat) : List Nat → List Nat → Nat
  | [], _ => acc
  | x :: xs, ys => listFoldl f (f acc x) xs ys

@[noinline] def foldl1 (f : Nat → Nat → Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => foldl1 f (f acc x) xs

@[noinline] def addMul (a b c : Nat) : Nat := a * b + c

@[noinline] def makeAddMul (a : Nat) : Nat → Nat → Nat := addMul a

@[noinline] def apply2 (f : Nat → Nat → Nat) (x y : Nat) : Nat := f x y

@[noinline] def testClosures (n : UInt64) : UInt64 :=
  let xs := listBuild n.toNat
  let mapped := listMap (makeAdder 10) xs
  let s1 := foldl1 (fun acc x => acc + x * 2) 0 mapped
  let s2 := applyTwice (makeAdder 7) 5 -- 5 + 7 + 7 = 19
  let s3 := apply2 (makeAddMul 3) 4 5  -- 3 * 4 + 5 = 17
  (s1 + s2 + s3).toUInt64

/-! ### 4. Heap-boxed scalars (`box`/`unbox` UInt64) & `Option (UInt64 × UInt64)` -/

@[noinline] def divModPair (a b : UInt64) : Option (UInt64 × UInt64) :=
  if b == 0 then none
  else some (a / b, a % b)

@[noinline] def testBoxedOption (a b : UInt64) : UInt64 :=
  match divModPair a b with
  | none => 0xffffffffffffffff
  | some (q, r) => q * 1000 + r

/-! ### 5. `Nat` arithmetic & recursion -/

@[noinline] def fibNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

@[noinline] def factNatAux (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => factNatAux (acc * (n + 1)) n

@[noinline] def testNatOps (a b : UInt64) : UInt64 :=
  let na := a.toNat
  let nb := b.toNat
  let q := na / (nb + 1)
  let r := na % (nb + 1)
  let ltBit := if na < nb then 1 else 0
  let leBit := if na <= nb then 1 else 0
  let eqBit := if na == nb then 1 else 0
  let bits := (na &&& nb) + (na ||| nb) + (na ^^^ nb)
  let f := fibNat 10 + factNatAux 1 6 -- 55 + 720 = 775
  (q + r + ltBit * 10 + leBit * 100 + eqBit * 1000 + bits + f).toUInt64

/-! ### 6. Dynamic `Array` (`push`, `size`, `uget`, `uset` + COW sharing) -/

@[noinline] def fillArrayLoop (i n : Nat) (arr : Array Nat) : Array Nat :=
  if i < n then
    fillArrayLoop (i + 1) n (arr.push (i * i))
  else
    arr

@[noinline] def sumArrayLoop (i : Nat) (arr : Array Nat) (acc : Nat) : Nat :=
  if h : i < arr.size then
    sumArrayLoop (i + 1) arr (acc + arr[i])
  else
    acc

@[noinline] def testArrayOps (n : UInt64) : UInt64 :=
  let arr0 := fillArrayLoop 0 n.toNat (Array.mkEmpty n.toNat)
  -- `arr0` is used again AFTER `arr0.set 1 100 h`, forcing rc=2 -> COW `lean_copy_expand_array_nonlinear`!
  let arr1 :=
    if h : 1 < arr0.size then
      arr0.set 1 100 h
    else
      arr0
  let sMut := sumArrayLoop 0 arr1 0
  let sOrigAfter := sumArrayLoop 0 arr0 0
  -- Also test exclusive in-place update on a fresh array
  let arr2 := fillArrayLoop 0 n.toNat (Array.mkEmpty 2)
  let arr3 :=
    if h : 0 < arr2.size then
      arr2.set 0 50 h
    else
      arr2
  let sExcl := sumArrayLoop 0 arr3 0
  (sOrigAfter * 10000 + sMut * 100 + sExcl).toUInt64

/-! ### 7. `String` (`SimpleGroundExpr` literals, `append`, `eq`, `length`, `utf8ByteSize`) -/

@[noinline] def testStringOps (flag : UInt64) : UInt64 :=
  let suf := if flag == 0 then fixedSuffix else "?"
  let s1 := fixedGreeting ++ suf
  let eq1 : Nat := if s1 == "hello lean-silicon!" then 1 else 0
  let eq2 : Nat := if s1 == "different" then 1 else 0
  let s2 := s1.push '!'
  let len := s2.length
  let bytes := s2.utf8ByteSize
  (len * 1000 + bytes * 10 + eq1 * 2 + eq2).toUInt64

/-! ### 8. `ByteArray` (`empty`, `push`, `size`, `uget`) -/

@[noinline] def fillByteArrayLoop (i n : Nat) (ba : ByteArray) : ByteArray :=
  if i < n then
    fillByteArrayLoop (i + 1) n (ba.push (UInt8.ofNat ((i * 13 + 5) % 256)))
  else
    ba

@[noinline] def sumByteArrayLoop (i : Nat) (ba : ByteArray) (acc : UInt64) : UInt64 :=
  if h : i < ba.size then
    sumByteArrayLoop (i + 1) ba (acc + (ba[i]'h).toUInt64)
  else
    acc

@[noinline] def testByteArray (n : UInt64) : UInt64 :=
  let ba := fillByteArrayLoop 0 n.toNat (ByteArray.emptyWithCapacity n.toNat)
  sumByteArrayLoop 0 ba 0

/-! ### 9. Globals & `IO` monad (`RealWorld` void param stripping) -/

@[noinline] def testGlobals : UInt64 :=
  (defaultScale + listSum smallList + fixedGreeting.length).toUInt64

@[noinline] def testGlobalsFn (x : UInt64) : UInt64 :=
  (defaultScale + listSum smallList + fixedGreeting.length + x.toNat).toUInt64

@[noinline] def ioCompute (n : Nat) : IO Nat := do
  return fibNat n + listSum smallList

/-! ### 10. Stack-allocated `PackedPair` & `for`/`let mut` loop tuples (`lean-silicon#9`, `#2`) -/

structure PackedPair where
  a : UInt64
  b : UInt64

structure PackedPairFlag where
  a : UInt64
  b : UInt64
  flag : Bool

@[noinline] def sumPackedPair (p : @& PackedPair) : UInt64 :=
  p.a * 31 + p.b

@[noinline] def sumPackedPairFlag (p : @& PackedPairFlag) : UInt64 :=
  if p.flag then p.a * 31 + p.b else p.a + p.b * 31

@[noinline] def testPackedPair (x y : UInt64) : UInt64 :=
  let p1 : PackedPair := ⟨x, y⟩
  let p2 : PackedPair := ⟨x ^^^ y, x + y⟩
  sumPackedPair p1 + sumPackedPair p2 * 7

@[noinline] def testPackedPairFlag (x y : UInt64) : UInt64 :=
  let p1 : PackedPairFlag := ⟨x, y, true⟩
  let p2 : PackedPairFlag := ⟨x + 1, y + 2, false⟩
  sumPackedPairFlag p1 + sumPackedPairFlag p2

@[noinline] def testTupleLoopBoxes (n : UInt64) : UInt64 := Id.run do
  let mut maxLevel : UInt64 := 1
  let mut maxCount : UInt64 := 2
  let mut shift : UInt64 := 3
  for i in [:n.toNat] do
    let v := (maxLevel + maxCount + i.toUInt64) ^^^ shift
    maxLevel := maxCount
    maxCount := v
    shift := shift + 5
  return maxLevel + maxCount + shift

set_option compiler.stackAlloc.allowRecursive true in
@[noinline] def testPackedPairLoop (n x y : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  let mut cur : UInt64 := x
  for i in [:n.toNat] do
    let p : PackedPair := ⟨cur + i.toUInt64, y ^^^ i.toUInt64⟩
    acc := acc + sumPackedPair p
    cur := cur + 1
  return acc

end LeanSilicon.Test.BoxedFixtures
