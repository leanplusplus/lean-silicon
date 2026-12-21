-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Instr

/-! Instances for users of the library: instructions can be printed and compared, and there is a
default register state. The model uses none of them. -/

@[expose] public section
namespace X86
open Insn

deriving instance Repr for Size, Size16Up, Size32Up, Size16To32, RoundMode, TReg, Gpr, KReg, Seg,
  Lock, Rep, Encoding, Length, Alignment, Tracking, SaveOp, RestoreOp

deriving instance Repr, DecidableEq for Size32Down, Size16Down, StackPos, MReg

deriving instance Repr, DecidableEq for Scale, Index, AddrOrigin, Address, Vsib, HighByte, Reg,
  RegMem, RegImm, RegMemImm, TwoOperands, RmwDest, RmwOperands, Ndd, ShiftCount, LoadableSeg,
  ControlReg, Cond, VexLength, Writemask, Masking, VecForm, VecMem, VecSource, Rounding,
  FloatSource, FloatScalar, Unary, Packed, Unmasked, Scalar, ScalarSource, VecDest, MaskOperands,
  ScalarForm, Merged, GprMem, MmxMem, OrMmx, Half

deriving instance Repr, DecidableEq for Direction, Sign, FlagEffect, CfcmovOperands, EnqcmdOp, Move,
  RaoOp, Exchange, StackInstr, AluOp, CarryOp, AdxOp, UnaryOp, SourceCond, Guard, Adjusted,
  Arithmetic, ShiftOp, PlainShift, Shift, BtOp, BlsOp, BitOps, LoopOp, Branch, FarPointer, FarInstr,
  Times, StringOp, StringInstr, PortInstr, FlagInstr, BaseSeg, RegMem16, SegmentInstr, PrefetchHint,
  CacheInstr

deriving instance Repr, DecidableEq for StateInstr, RandomOp, SystemInstr, Privileged, WaitInstr,
  TsxInstr, CetInstr, UintrInstr, VmxOp, SvmOp, SnpOp, KeyLockerOp, Confidential

deriving instance Repr, DecidableEq for Lane, Lane32Up, Domain, SsePrecision, Widths, Narrowing,
  SimdMove, MmxMove, PackedOp, LogicOp, PackedUnaryOp, PairwiseOp, PmaddOp, SlidingSumOp, Overflow,
  BitSum, Shifted, SimdInt, IntPredicate, StrLength, Aggregation, Polarity, StrOutput, StrCompare,
  SimdCompare, ShuffleOp, VpermOp, PackSize, SignBlend, SimdShuffle, MaskMove, MaskOp, Opmask,
  FloatOp, Precision, IeeePrecision, Format16, CompareKind, FloatPredicate, FmaOp, AlternatingOp,
  FmaOrder, ComplexOp, HorizontalOp, SimdFloat, Inexact, RoundGrid, Interval, SignKept, Negatives,
  FloatUnaryOp, RangeOp, RangeSign, NanRule, FloatBinaryOp, EstimateOp, SimdMath, Fraction,
  Conversion, Format8, TooLarge, Elements, SimdConvert, AesRound, ScheduleStep, Sha1Stage, ShaOp,
  Sm3Op, Sm4Op, AffineInput, Crypto, TileAddress, TileProduct, RowConversion, TileHint, Amx

deriving instance Repr, DecidableEq for ShortFormat, X87Format, StMem, Pop, X87Op, X87Constant,
  FpremOp, X87Cond, Trigonometric, X87Numeric, X87Layout, X87Instr

deriving instance Repr, DecidableEq for Instr

instance {κ α : Type} [Inhabited α] : Inhabited (Table κ α) := ⟨.const default⟩
instance : Inhabited X87 := ⟨.initial⟩
instance : Inhabited Mxcsr := ⟨.initial⟩
instance : Inhabited Tiles := ⟨.initial⟩
instance : Inhabited Efer := ⟨.initial⟩
instance : Inhabited Debug := ⟨.initial⟩
instance : Inhabited Cet := ⟨.initial⟩
instance : Inhabited Fred := ⟨.initial⟩
instance : Inhabited Uintr := ⟨.initial⟩
instance : Inhabited Virt := ⟨.initial⟩
instance : Inhabited HiddenRegs := ⟨.initial⟩

deriving instance Inhabited for Flags, SystemFlags, Selector, CodeSize, SegmentKind, Segment,
  UserRegs, SystemTable, SystemSegment, Size16To32, Tss, TableRegister, Cr0, Cr3, Cr4, Xcr0, Star,
  Sysenter, SystemRegs, Regs

end X86
