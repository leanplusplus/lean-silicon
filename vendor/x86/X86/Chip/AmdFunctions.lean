-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.X87Functions

/-! The x87 functions of AMD's chips, fitted to their outputs: polynomials and quotients of
polynomials, in which most steps round to 68 bits. -/

@[expose] public section
namespace X86
open Insn

namespace Ratio

def fit (x : Ratio) : Ratio := x.round .nearest 68
def addFit (x y : Ratio) : Ratio := (x.add y).fit
def mulFit (x y : Ratio) : Ratio := (x.mul y).fit
def divFit (x y : Ratio) : Ratio := (x.div y).fit

end Ratio

namespace AmdFunctions
open Ratio (signed plus minus)

def sinTerms : List Ratio :=
  [minus 0xAAAAAAAAAAAAAA973 70, plus 0x8888888888885699C 74, minus 0xD00D00D00C5365144 80,
   plus 0xB8EF1D299845C8FA5 86, minus 0xD7322946BF340562F 93, plus 0xB0904623E70848EF5 100,
   minus 0xD5512389E29266918 108]

def cosTerms : List Ratio :=
  [minus 1 1, plus 0xAAAAAAAAAAAAAAA48 72, minus 0xB60B60B60B609BCA3 77,
   plus 0xD00D00D00CABFC913 83, minus 0x93F27DBB3E4B5C30A 89, plus 0x8F76C6975F788B746 96,
   minus 0xC9C9E8AD0844C0A86 104, plus 0xD5845179857FB92D8 112]

def tanTop : List Ratio :=
  [plus 0xB9F25A5EEF7C79A2C 48, minus 0xCC3A370AA4A789270 51, plus 0xBAE23C0C0DF90B4E9 56,
   minus 0xAFA1F16E6FB500D11 63, plus 0xB6A503B056EB13DB4 73]

def tanBottom : List Ratio :=
  [plus 0xB9F25A5EEF7C79A2C 48, minus 0xAF0574AC9E2788B64 49, plus 0xA36F5651E07EE2670 53,
   minus 0x9978EFFE48A95AC2F 59, plus 1 0]

def expTop : List Ratio :=
  [plus 0xEBED907FCBB85B9D8 48, plus 0xE87D6BDA437AFE244 54, plus 0x9BE60D47A553A74BD 62,
   plus 0xCA971A0EC1C941403 74]

def expBottom : List Ratio :=
  [plus 0xAA2FA223AD82D2D2D 46, plus 0x96F2C97DDDF7901AF 50, plus 0xEA5C0005E3C9B59AA 58,
   plus 1 0]

def arctanTop : List Ratio :=
  [minus 0xFB86924C075D91FF3 59, minus 0xB64FBEB43CAEC8D47 57, minus 0xC99C37596F7BF0482 57,
   minus 0xD4B6AE36D5B8E3600 58, minus 0xDA6E56E03810DB7BC 60, minus 0xC4D3AF2F7FA83CDCF 63,
   minus 0xE0AFBDE8C5AE3F30D 68, minus 0xA2C53DD69DB54520A 78]

def arctanBottom : List Ratio :=
  [plus 0xBCA4EDB905862D89D 57, plus 0xA507BF7C87F0CF2C9 55, plus 0xE603918FEA128E022 55,
   plus 0xA2C4E11DF337A7260 55, plus 0xF6D6F58F5D554D666 57, plus 0xC1EE831D4E1EF4356 59,
   plus 0x8AD3B33EB2B2E3522 62, plus 1 0]

def logTop : List Ratio :=
  [plus 0xC26E816F1BA9169FC 64, minus 0x954E207FD49A50EC0 63, plus 0x801D4F197E47378A3 64,
   minus 0xD515D5CADD2BE6851 68]

def logBottom : List Ratio :=
  [plus 0x91D2E11354BED126E 62, minus 0x9BB9DBE5AC1390104 61, plus 0xDC76107462B92F7D5 62,
   minus 0xE5930247822CDFEB4 64, plus 1 0]

def polynomial (terms : List Ratio) (z : Ratio) : Ratio :=
  terms.foldr (fun c p => (p.mulFit z).addFit c) (plus 0 0)

/-- `c * z` times a quotient of polynomials in `z = u ^ 2`. -/
def tail (top bottom : List Ratio) (c u : Ratio) : Ratio :=
  let z := u.mulFit u
  ((c.mulFit z).mulFit (polynomial top z)).divFit (polynomial bottom z)

def f2xm1 (x : Ratio) : Ratio :=
  let z := x.mulFit x
  let a := (polynomial expTop z).mulFit x
  (a.add a).div ((polynomial expBottom z).addFit (a.flip true))

def sinCos (x : Ratio) : Ratio × Ratio :=
  let z := x.mulFit x
  (x.add ((x.mulFit z).mulFit (polynomial sinTerms z)),
   (plus 1 0).add ((polynomial cosTerms z).mulFit z))

def tanParts (x : Ratio) : Ratio × Ratio :=
  let z := x.mulFit x
  ((polynomial tanTop z).mulFit x, polynomial tanBottom z)

def arctan (low high : Nat) : Ratio :=
  let u := (signed false low high).fit
  u.add (tail arctanTop arctanBottom u u)

/-- `whole + log2 ((1 + u) / (1 - u))`. -/
def logRatio (whole u : Ratio) : Ratio :=
  let c := u.mulFit (signed false (2 * Series.unit) Series.ln2).fit
  (whole.addFit c).addFit (tail logTop logBottom c u)

/-- The operand is first scaled to lie between `√2 / 2` and `√2`. -/
def log2 (v : Ratio) : Ratio :=
  let places := (Nat.log2 (v.size * v.size) + 1) / 2
  let x := plus v.size places
  logRatio ((plus places 0).add (minus (Nat.log2 v.bottom) 0))
    ((x.add (minus 1 0)).divFit (x.addFit (plus 1 0)))

def log2p1 (x : Ratio) : Ratio :=
  let u := x.divFit (x.addFit (plus 2 0))
  if 4 * u.size <ᵇ u.bottom then logRatio (plus 0 0) u else log2 (x.addFit (plus 1 0))

def all : X87Functions :=
  { sinCos := sinCos, pairedSinCos := sinCos, tanParts := tanParts
    arctan := arctan, roundAngle := Ratio.fit, f2xm1 := f2xm1, log2 := log2, log2p1 := log2p1
    cosineSetsC1 := false }

end AmdFunctions
end X86
