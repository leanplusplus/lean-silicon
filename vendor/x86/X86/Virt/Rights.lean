-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Descriptor

/-! Segment registers as control structures hold them. -/

@[expose] public section
namespace X86

def Segment.usable (s : Segment) : Bool :=
  match s.kind with
  | .unusable => false
  | _ => true

namespace Virt

def kindBits : SegmentKind → List (Nat × Bool)
  | .unusable => [(7, false)]
  | .codeSegment size readable conforming =>
    [(1, readable), (2, conforming), (3, true), (4, true), (7, true),
     (13, size == .code64 || size == .reserved), (14, size == .code32 || size == .reserved)]
  | .dataSegment big writable down =>
    [(1, writable), (2, down), (3, false), (4, true), (7, true), (14, big)]

def withoutLimit (rights : Bits 16) : Bits 16 := rights.splice 8 0#4

/-- Bits 40 to 55 of a descriptor, without the limit. -/
def rights (s : Segment) : Bits 16 :=
  ((kindBits s.kind).foldl (fun x b => x.setBit b.1 b.2) (withoutLimit s.spareBits)).splice 5 s.dpl

def segment (selector base limit : Bits 64) (rights : Bits 16) (usable : Bool) : Segment :=
  let d : Descriptor := ⟨Bits.zext 64 rights <<< 40⟩
  ⟨.ofBits (Bits.zext 16 selector), base, Bits.zext 32 limit,
   if usable then d.kind else .unusable, d.dpl,
   if usable && !d.isSystem then d.spareBits else rights⟩

def system (s : Segment) : SystemSegment := ⟨s.selector, ⟨s.base, s.limit⟩, s.spareBits⟩

def tableRights (s : SystemSegment) : Bits 16 := withoutLimit s.accessRights

/-- A loaded task is busy. -/
def taskRights (t : Tss) : Bits 16 :=
  ((tableRights t.toSystemSegment).setBit 1 true).setBit 3 (t.size == .b32)

end Virt
end X86
