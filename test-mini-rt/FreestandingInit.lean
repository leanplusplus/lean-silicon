module
prelude
public import Init.Util
public import Init.Data.ByteArray.Basic
public import Init.Data.String.Basic

public section

namespace FreestandingInit

/-- Uses `Lean.keepEffect`, `Lean.effectThen`, `String.append`, `String.ofList`,
    `String.toUTF8`, `ByteArray.push`, and `ByteArray.copySlice` with real `Init`
    module initializers (no `--no-init`, no `libleanrt.a`/`libgmp.a`/`libuv.a`). -/
@[export fs_run_check]
def runCheck (tag : UInt8) : UInt64 :=
  let s0 := "hello-" ++ "freestanding"
  let s1 := s0 ++ "-" ++ String.ofList ['O', 'K']
  Lean.effectThen s1 fun _ =>
    let _ := Lean.keepEffect tag
    let b0 := s1.toUTF8
    let b1 := b0.push tag
    let b2 := ByteArray.empty.push 0x55
    let b3 := ByteArray.copySlice b1 0 b2 1 b1.size
    let eqOk : UInt64 := if s1 == "hello-freestanding-OK" then 1 else 0
    let lenOk : UInt64 := if b3.size == 1 + 21 + 1 then 1 else 0
    let tailOk : UInt64 := if b3.get! (b3.size - 1) == tag then 1 else 0
    let headOk : UInt64 := if b3.get! 0 == 0x55 && b3.get! 1 == 'h'.toNat.toUInt8 then 1 else 0
    eqOk + lenOk * 2 + tailOk * 4 + headOk * 8

end FreestandingInit
