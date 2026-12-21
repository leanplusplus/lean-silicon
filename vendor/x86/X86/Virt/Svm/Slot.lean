-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Rights
public import X86.Virt.Svm.Space

/-! Fields of a VMCB in memory, and the form of segments there. APM 2 15.5.1 and Appendix B. -/

@[expose] public section
namespace X86
open Insn Sem
namespace Vmcb
open Virt

def injected (v : Vmcb) : EventWord := v.word eventInj

/-- A value for the low bytes of the word at an offset. -/
structure Slot where
  (offset bytes : Nat)
  value : Bits 64

def words (xs : List (Nat × Bits 64)) : List Slot := xs.map fun x => ⟨x.1, 8, x.2⟩

def fill (v : Vmcb) (xs : List Slot) : Vmcb :=
  xs.foldl (fun w x => w.splice (8 * x.offset) (x.value.zext (8 * x.bytes))) v

def storeSlots (a : PAddr) (xs : List Slot) : Sem Unit := do
  void (physical a 0)
  Sem.forM (fun x => store (List.range' (a + x.offset) x.bytes) x.value)
    (← lift (Prog.shuffle .accessesReorder xs))

/-- A block that holds only what memory has in the slots `xs`. -/
def loadLike (a : PAddr) (xs : List Slot) : Sem Vmcb := do
  let found ← Sem.mapM
    (fun x => do pure { x with value := (← loadPhysical (8 * x.bytes) (a + x.offset)).zext 64 })
    (← lift (Prog.shuffle .accessesReorder xs))
  pure (fill 0#16384 found)

def scrambled (xs : List Slot) : Sem (List Slot) :=
  Sem.mapM (fun x => do pure { x with value := ← disturb everyBit x.value }) xs

/-- A block leaves out the limit bits in the middle of a descriptor's attributes. -/
def pack (rights : Bits 16) : Bits 64 := Bits.zext 64 (rights.slice 12 4 ++ rights.slice 0 8)

def segmentSlots (field : Nat) (s : SystemSegment) (attributes : Bits 64) : List Slot :=
  [⟨field, 2, s.selector.toBits.zext 64⟩, ⟨attrib field, 2, attributes⟩,
   ⟨limit field, 4, s.table.limit.zext 64⟩, ⟨base field, 8, s.table.base⟩]

/-- The attributes of CS that are saved as they are: R, L and D. -/
def codeKept : Bits 64 := bitsAt [1, 9, 10]

/-- CS is saved as accessed and present at the current level, and as data in virtual-8086 mode. -/
def codeAttributes (r : Regs) : Bits 64 :=
  ((pack (rights r.cs) &&& codeKept ||| bitsAt [0, 4, 7]).splice 5 r.cpl).setBit 3 !r.inV86Mode

/-- A segment that was loaded absent or with a system type holds all its attributes. -/
def heldRights (s : Segment) : Bits 16 :=
  if !s.usable || s.spareBits.bit 7 then s.spareBits.setBit 7 s.usable else rights s

def dataSlots (x : Nat × Segment) : List Slot :=
  segmentSlots x.1 (system x.2) (pack (heldRights x.2))

/-- Of a null segment the selector and a 64-bit base are certain. A cleared SS is big. -/
def savedSegment (seg : Seg) : Sem Segment := do
  let s := (← regs).segment seg
  let narrow := if seg == .fs || seg == .gs then 0#64 else ~~~high32
  let cleared := { s with spareBits := Bits.ofFlags 16 [(14, seg == .ss)], limit := 0#32
                          base := s.base &&& ~~~narrow }
  if s.usable then pure s
  else if !(← shows .nullSegmentSavedFree) then
    anyOf s [{ s with spareBits := 0#16 }, cleared, { cleared with base := s.base }]
  else do
    let attributes ← disturb (~~~bitsAt [7]) (s.spareBits.zext 64)
    let extent ← disturb everyBit (s.limit.zext 64)
    pure { s with spareBits := attributes.zext 16, limit := extent.zext 32
                  base := ← disturb narrow s.base }

/-- `x`, or unusually `x` with any of `bits` changed. -/
def usual (x bits : Bits 64) : Sem (Bits 64) := do
  if ← shows .svmReportsFree then disturb bits x else pure x

/-- The attributes that the processor need not keep: AVL, L and G, A of data, the level of SS, and
the level, size and busy bit of tables. -/
def unobserved (x : Slot) : Sem Slot := do
  let own := [(Save.es, [0]), (Save.ss, [0, 5, 6]), (Save.ds, [0]), (Save.fs, [0]),
    (Save.gs, [0]), (Save.ldtr, [5, 6, 10]), (Save.tr, [1, 5, 6, 10])]
  let bits := (own.map fun y => (attrib y.1, bitsAt ([8, 9, 11] ++ y.2))).lookup x.offset
  pure { x with value := ← (bits.map (usual x.value)).getD (pure x.value) }

def savedTable (s : SystemSegment) : Sem SystemSegment :=
  if s.present then pure s else do
    pure ⟨s.selector, ⟨← anyBits 64, ← anyBits 32⟩, (← anyBits 16).setBit 7 false⟩

/-- The limit has 16 bits, in a field of 32. -/
def tableSlots (field : Nat) (t : TableRegister) : List Slot :=
  [⟨limit field, 2, t.limit.zext 64⟩, ⟨limit field + 2, 2, 0#64⟩, ⟨base field, 8, t.base⟩]

/-- The bases of ES, CS, SS and DS have 32 bits. APM 2 Table B-2. -/
def readBase (v : Vmcb) (c : CpuModel) (field : Nat) : Bits 64 :=
  let x := v.word (base field)
  if field <ᵇ Save.fs then x &&& ~~~high32 else c.signExtend x

def readRights (v : Vmcb) (field : Nat) : Bits 16 :=
  let packed := v.word (attrib field)
  packed.slice 8 4 ++ 0#4 ++ packed.slice 0 8

/-- A descriptor with the attributes of the field. -/
def descriptor (v : Vmcb) (field : Nat) : Descriptor := ⟨(v.readRights field).zext 64 <<< 40⟩

def readSystem (v : Vmcb) (c : CpuModel) (field : Nat) : SystemSegment :=
  ⟨.ofBits (v.slice (8 * field) 16), ⟨v.readBase c field, v.slice (8 * limit field) 32⟩,
   v.readRights field⟩

def readSegment (v : Vmcb) (c : CpuModel) (field : Nat) : Segment :=
  Virt.segment (v.word field) (v.readBase c field) (v.word (limit field)) (v.readRights field)
    (v.descriptor field).present

def namesSystem (v : Vmcb) (field : Nat) : Bool :=
  (v.descriptor field).present && (v.descriptor field).isSystem

/-- A segment with a system type allows reads and writes. -/
def readData (v : Vmcb) (c : CpuModel) (field : Nat) : Segment :=
  let s := v.readSegment c field
  if !v.namesSystem field then s
  else { s with kind := .dataSegment (s.spareBits.bit 14) true (s.spareBits.field 2 2 == 1) }

def readTable (v : Vmcb) (c : CpuModel) (field : Nat) : TableRegister :=
  ⟨v.readBase c field, v.slice (8 * limit field) 16⟩

end Vmcb
end X86
