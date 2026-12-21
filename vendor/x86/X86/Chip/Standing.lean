-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Chip

/-! Which processors show each choice. -/

@[expose] public section
namespace X86

/-- Which vendors may show a choice, and the chips on which it never or always occurs. -/
structure Standing where
  (intel amd : Policy)
  (neverOn alwaysOn : List Chip)

def onBoth : Standing := ⟨.may, .may, [], []⟩

def onIntel : Standing := ⟨.may, .never, [], []⟩

def onAmd : Standing := ⟨.never, .may, [], []⟩

def onNeither : Standing := ⟨.never, .never, [], []⟩

def intelChips : List Chip := Vendor.intel.chips

def amdChips : List Chip := Vendor.amd.chips

def everyChip : List Chip := intelChips ++ amdChips

/-- The Intel chips from Sapphire Rapids on, which have shadow stacks and branch tracking. -/
def fromSapphireRapids : List Chip := [.sapphireRapids, .emeraldRapids, .graniteRapids]

def fromIceLake : List Chip := .iceLake :: fromSapphireRapids

/-- The AMD chips that were also tested in kernel mode. -/
def kernelAmdChips : List Chip := [.zen3, .zen4, .zen5]

def kernelChips : List Chip := intelChips ++ kernelAmdChips

/-- A bounded result or a choice between two readings of a manual is never free, nor is a result
on a chip that follows `Chip/Results`. -/
def ChipResult.standing : ChipResult → Standing
  | .rcp | .rsqrt | .rcp14 | .rsqrt14 | .rcpBf16 | .rsqrtBf16 | .sin | .cos | .tan | .atan | .exp2m1
  | .log2 | .log2p1 | .pairedSin | .pairedCos | .looseFunctions
  | .tileSumKeepsDenormal | .bf16FlushesEarly | .bf16DenormalScaled | .bf16InfinityInvalid
  | .bf16ScaleKeepsNan | .bf8SparesInfinity | .hf8SparesInfinity | .biasesAdjacent
  | .biasSkipsDenormal => onNeither
  | .logic | .mul | .imul | .div | .idiv | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr | .bitTest
  | .bsf | .bsr | .tzcnt | .lzcnt | .blsi | .blsmsk | .blsr | .andn | .bextr | .bzhi | .aaa | .aas
  | .daa | .das | .aam | .aad | .rolImm | .rorImm | .shld | .shrd | .longShld | .longShrd | .bswap16
  | .badDecimal => { onBoth with neverOn := everyChip }
  | .remainderStep | .dotNan => { onIntel with neverOn := intelChips }
  | .extrq | .insertq => { onAmd with neverOn := amdChips }
  | .controlMove => { onIntel with neverOn := intelChips }
  | .modeChange => { onIntel with neverOn := intelChips }
  | .leafBeyond => { onBoth with neverOn := kernelChips }
  | .realVerw => { onAmd with neverOn := kernelAmdChips }
  | .failedRandom => onAmd

def Choice.standing : Choice → Standing
  | .free f => f.standing
  -- ## Store buffers
  | .partialForwarding => onBoth
  | .nonTemporalStoresReorder => onBoth
  | .stringStoresReorder => onBoth
  | .repeatedStores => { onBoth with neverOn := [.zen4, .zen5] }
  | .markKeepsBuffer => { onBoth with neverOn := intelChips }
  | .postingKeepsBuffer => onBoth
  -- ## Page walks and cached translations
  | .walkSkipsBuffer => onBoth
  | .faultSkipsBuffer => { onAmd with neverOn := [.zen3, .zen4, .zen5] }
  | .markPassesStore => { onBoth with neverOn := intelChips }
  | .dirtyMarkedApart => onBoth
  | .refusingEntryMarked => onIntel
  | .spuriousPageFault => onIntel
  | .earlyWalkFault => onIntel
  | .loadPassesWalk => onAmd
  -- ## Code fetched early
  | .staleCode => onBoth
  | .patchUndefined => onIntel
  | .staleOwnCode => { onIntel with neverOn := intelChips }
  | .streamedCodeMissed => onBoth
  -- ## Shootdowns and startup signals
  | .invlpgbPassesIssuer => onAmd
  | .invlpgbSplits => onAmd
  | .invlpgbPassesTarget => { onAmd with neverOn := kernelAmdChips }
  | .invlpgbKeepsCode => onAmd
  | .invlpgbSkipsBystander => { onAmd with neverOn := [.zen5] }
  | .invlpgbSkipsOtherAsid => onAmd
  | .invlpgbSeesHighBits => { onAmd with neverOn := [.zen5], alwaysOn := [.zen3, .zen4] }
  | .startupUnordered => onBoth
  | .startupLost => onBoth
  -- ## Tearing
  | .tearInLine => onAmd
  | .tearAligned16 => { onBoth with neverOn := intelChips ++ [.zen2] ++ kernelAmdChips }
  | .tearUnpromised => onBoth
  | .stringElementTears => { onAmd with neverOn := [.zen1, .zen2, .zen4, .zen5] }
  | .gatherElementTears => { onBoth with neverOn := everyChip }
  | .tearInsideLine => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .storeTearsMidLine => { onBoth with neverOn := intelChips }
  | .tearInsideWord => { onBoth with neverOn := everyChip }
  | .tearIntoBytes => { onBoth with neverOn := kernelChips }
  -- ## Order and repeats of the accesses of one instruction
  | .accessesReorder => onBoth
  | .loadsReorder => { onBoth with neverOn := intelChips }
  | .storesReorder => { onBoth with neverOn := kernelChips }
  | .laterFaultFirst => { onBoth with neverOn := everyChip }
  | .partOrderFree => { onBoth with neverOn := kernelChips }
  | .scatterOverlapReorders => { onAmd with neverOn := [.zen4, .zen5] }
  | .stringLoadsReorder => { onBoth with neverOn := intelChips }
  | .nonTemporalLoadsReorder => { onAmd with neverOn := amdChips }
  | .repeatedLoads => { onBoth with neverOn := intelChips ++ [.zen1, .zen2, .zen3, .zen4] }
  | .floatOperandReloaded => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .wideStoresRepeat => { onAmd with neverOn := amdChips }
  | .maskedStoreRestarts => { onAmd with neverOn := [.zen3, .zen5] }
  -- ## Late and repeated translations
  | .partialStoreOnFault => onBoth
  | .tornMoveTranslatesLate => { onBoth with neverOn := [.iceLake, .sapphireRapids, .zen3] }
  | .tornLoadTranslatesLate => { onBoth with neverOn := kernelChips }
  | .rmwTranslatesTwice => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .linesTranslatedApart => { onBoth with neverOn := [.zen3, .zen4, .zen5] }
  | .pagesTranslatedTwice => onBoth
  -- ## What drains the buffer or serializes
  | .mfenceOrdersDataOnly => onIntel
  | .clflushOrdersNothing => onAmd
  | .cr8WriteKeepsBuffer => onBoth
  | .lmswKeepsBuffer => onAmd
  | .pdptesPassStores => onIntel
  | .wrpkruKeepsBuffer => onBoth
  | .apicWriteKeepsBuffer => onBoth
  | .segmentBaseWriteKeepsBuffer => { onAmd with neverOn := [.zen3] }
  | .deliveryKeepsBuffer => onBoth
  | .pageFaultKeepsBuffer => { onBoth with neverOn := fromSapphireRapids }
  | .interruptKeepsPrefetch => onIntel
  -- ## Addresses and segments
  | .offsetCheckedBeforeBase => { onAmd with alwaysOn := kernelAmdChips }
  | .baseChecked64 => { onAmd with alwaysOn := [.zen4, .zen5] }
  | .baseChecked32 => onAmd
  | .basedWrapFaults => { onAmd with neverOn := [.zen5] }
  | .lastByteChecked => onBoth
  | .endFaultsFirst => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4] }
  | .nullSsRaisesGp => { onAmd with neverOn := kernelAmdChips }
  | .taggedSsRaisesGp => { onAmd with neverOn := [.zen4, .zen5] }
  | .taggedPrefixesCount => { onAmd with neverOn := [.zen4], alwaysOn := [.zen5] }
  | .faultTagFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .largestLimitWraps => { onIntel with alwaysOn := intelChips }
  | .basedLimitWraps => { onIntel with neverOn := intelChips }
  | .wrapFree => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .upperHalfApart => { onAmd with neverOn := [.zen2, .zen3] }
  | .wideStoreHalvesApart => { onAmd with alwaysOn := [.zen4] }
  | .alignedWrapFaults => { onAmd with neverOn := [.zen5], alwaysOn := [.zen3, .zen4] }
  | .evexMisreadsRsp => onAmd
  -- ## Alignment
  | .segmentBeforeAlignment => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .endBeforeAlignment => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .firstLaneBeforeAlignment =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen4, .zen5] }
  | .vectorAlignmentChecked =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .wideAlignmentChecked => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskedAlignmentChecked => { onBoth with alwaysOn := intelChips ++ [.zen4, .zen5] }
  | .maskedWholeAligned => { onBoth with neverOn := [.zen4, .zen5], alwaysOn := intelChips }
  | .maskmovAlignmentChecked => { onBoth with neverOn := kernelChips }
  | .idleMoveAligned => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .x87AreaAlignmentChecked =>
    { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .areaAlignmentChecked => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .cmpccxaddAligned => onBoth
  | .movdir64bOffsetAligned => { onBoth with neverOn := fromSapphireRapids ++ [.zen5] }
  | .movdir64bAlignmentFirst => { onBoth with neverOn := fromSapphireRapids ++ [.zen5] }
  | .misalignedBusLock => { onAmd with neverOn := [.zen5] }
  -- ## Invalid and overlong instructions
  | .invalidLengthFree => { onBoth with neverOn := kernelChips }
  | .evexReadAsBound => { onBoth with alwaysOn := [.zen2, .zen3] }
  | .udSkipsOperand => { onBoth with neverOn := intelChips, alwaysOn := amdChips }
  | .overlongFetchesOn =>
    { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] ++ kernelAmdChips }
  | .overlongFetchesNext =>
    { onBoth with neverOn := kernelAmdChips ++ fromSapphireRapids ++ [.zen2] }
  -- ## Reserved bits of an encoding
  | .scalarVexLength => { onIntel with neverOn := intelChips }
  | .pauseWithRexInvalid => { onBoth with neverOn := kernelChips }
  | .cmppsImmediate => { onIntel with neverOn := intelChips }
  | .roundImmediate => { onBoth with neverOn := everyChip }
  | .vpcmpImmediate => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .vgetmantImmediate => { onIntel with neverOn := intelChips }
  | .rangeImmediate => { onIntel with neverOn := intelChips }
  | .minmaxImmediate => onBoth
  | .zeroingIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .broadcastIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .storeEvexBitIgnored => { onAmd with neverOn := [.zen4, .zen5] }
  | .highVectorIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .highMaskIgnored => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .apxMaskIgnored => onBoth
  | .vzeroupperField => { onAmd with neverOn := kernelAmdChips }
  | .tileRowField => onIntel
  | .comxLength => onBoth
  | .msrImmediateW => onBoth
  | .hresetOperand => onBoth
  -- ## Doubtful encodings that run
  | .systemPrefixIgnored => onAmd
  | .kernelPrefixIgnored => { onAmd with alwaysOn := kernelAmdChips }
  | .waitPrefixIgnored => { onAmd with neverOn := kernelAmdChips }
  | .xcrPrefixIgnored => { onAmd with neverOn := kernelAmdChips }
  | .pkruPrefixIgnored => { onAmd with alwaysOn := kernelAmdChips }
  | .clzeroPrefixIgnored =>
    { onAmd with neverOn := [.zen5], alwaysOn := [.zen1, .zen2, .zen3, .zen4] }
  | .rdpruPrefixIgnored => { onAmd with neverOn := [.zen4, .zen5], alwaysOn := [.zen2, .zen3] }
  | .movbeTwoSizes => { onIntel with neverOn := [.skylake, .cascadeLake], alwaysOn := fromIceLake }
  | .lockedVerw => onAmd
  | .lockedRmpupdate => onAmd
  | .lockedCr8WithRex => { onBoth with neverOn := amdChips }
  | .clwbUnderVex => { onIntel with neverOn := fromIceLake }
  | .vpermqWithoutW => { onAmd with alwaysOn := amdChips }
  | .laneMoveWithW => { onAmd with neverOn := amdChips }
  | .tileRowHighRegister => onIntel
  | .bf16TruncationQuiet => onBoth
  | .skinitWithSvmLock => onBoth
  | .tdcallInGuest => onIntel
  -- ## Integer instructions
  | .sarFreesOverflow => { onBoth with neverOn := everyChip }
  | .shiftByZeroSkipsStore => { onBoth with neverOn := everyChip }
  | .bitTestFreesZero => { onAmd with neverOn := amdChips }
  | .bitTestByteAccess => { onBoth with neverOn := everyChip }
  | .zeroScanClearsUpperHalf => { onIntel with neverOn := intelChips }
  | .scanKeepsFlags => { onIntel with neverOn := intelChips }
  | .aasTestsByte => { onAmd with neverOn := amdChips }
  | .digitsApart => { onAmd with neverOn := amdChips }
  | .cmovSkipsLoad => { onAmd with neverOn := amdChips }
  | .failedCmpxchgWrites => { onIntel with neverOn := intelChips }
  | .flagsBeforeStore => onIntel
  | .prefetchwMarks => onAmd
  -- ## Stack and near calls
  | .narrowPopCarries => { onBoth with neverOn := kernelChips }
  | .narrowStackCarries => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .popaSkipsSlot => { onIntel with neverOn := intelChips }
  | .wordsPushedInOrder => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .badCallChecksStack => { onBoth with alwaysOn := kernelChips }
  | .badCallPushes => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .lastBranchFaults => { onAmd with neverOn := [.zen3, .zen4] }
  -- ## Strings and ports
  | .aliasedCopyUndefined => { onBoth with neverOn := [.zen1, .zen2, .zen4] }
  | .repOutlivesCode => { onBoth with neverOn := fromIceLake }
  | .repClearsUpper => { onBoth with neverOn := [.zen2, .zen4, .zen5], alwaysOn := intelChips }
  | .repLoadClearsUpper => { onBoth with neverOn := intelChips ++ [.zen2, .zen4, .zen5] }
  | .repPortClearsUpper => { onBoth with neverOn := [.zen5] }
  | .repMovsRaisesGp => onAmd
  | .repTargetFaultsFirst => { onBoth with neverOn := intelChips }
  | .repProbesTarget => onIntel
  | .cmpsChecksRdiFirst =>
    { onBoth with neverOn := [.zen5], alwaysOn := intelChips ++ [.zen2, .zen3, .zen4] }
  | .repeCmpsbChecksRdiFirst =>
    { onBoth with neverOn := [.zen5], alwaysOn := intelChips ++ [.zen2] }
  | .suspendShowsOldFlags => { onBoth with alwaysOn := intelChips }
  | .stepShowsOldFlags =>
    { onBoth with neverOn := [.zen1, .zen2, .zen4, .zen5], alwaysOn := intelChips }
  | .portOperandFirst => { onAmd with neverOn := amdChips }
  | .emptyPortRepIdle => { onBoth with neverOn := everyChip }
  | .highPortMapRefused => { onBoth with neverOn := kernelChips }
  -- ## Vector arithmetic
  | .vdppsHalvesApart => { onAmd with neverOn := [.zen1, .zen4, .zen5] }
  | .legacyFormRestarts => { onAmd with neverOn := [.zen4, .zen5] }
  | .reduceKeepsDenormal => { onIntel with neverOn := intelChips }
  | .fixupNeverFaults => { onIntel with neverOn := intelChips }
  | .scaleLosesUnderflow =>
    { onIntel with
      neverOn := [.cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids] }
  | .estimateOnlyBounded => { onAmd with neverOn := [.zen4, .zen5] }
  | .halfEstimateFlushes => onAmd
  | .halfStoreFaultsFirst =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .halfFaultFlagsFree => { onBoth with neverOn := kernelChips }
  | .vcvt2ps2phxNeverFaults => onBoth
  | .pcmpstrLengthNarrow => { onAmd with neverOn := amdChips }
  | .pcmpstrFlagsBeforeFault => onAmd
  -- ## Partial and masked operands
  | .vmovddupReadsLess => { onAmd with neverOn := [.zen2, .zen3, .zen4, .zen5] }
  | .unpackReadsHalf => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .halfReadChecksWhole => { onBoth with alwaysOn := kernelAmdChips }
  | .wordShiftReadsAll => { onIntel with neverOn := intelChips }
  | .vcvt2ps2phxReadsAll => onBoth
  | .unselectedLaneTranslated => { onBoth with neverOn := fromIceLake }
  | .maskedLaneFault => { onAmd with neverOn := amdChips }
  | .maskedTriedWhole => { onBoth with neverOn := intelChips }
  | .maskedMadeWhole => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .maskedFaultAnywhere => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskedRangeFirst => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .maskedStoreProbesEnds => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .compressStoresLanes => { onAmd with neverOn := [.zen5], alwaysOn := [.zen4] }
  | .maskmovChecksAll => { onBoth with neverOn := [.zen3, .zen4] }
  | .maskmovHalvesChecked => { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .maskmovUpperFirst =>
    { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5], alwaysOn := intelChips }
  -- ## Gathers, scatters and tile moves
  | .gatherDefersFault => onBoth
  | .laterLanesTried => { onBoth with neverOn := intelChips }
  | .tileStopsForInterrupt => { onIntel with neverOn := fromSapphireRapids }
  | .gatherClearsLowerMask => { onBoth with alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .gatherTidiesMask => { onBoth with neverOn := amdChips, alwaysOn := intelChips }
  | .gatherTidiesUsedMask => { onBoth with neverOn := everyChip }
  | .opmaskTidied => { onBoth with neverOn := intelChips ++ [.zen4, .zen5] }
  | .gatherClearsUnused => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .gatherCutsMask => { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5] }
  | .vexGatherCutsResult => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .evexGatherCutsResult => { onBoth with alwaysOn := intelChips ++ [.zen4, .zen5] }
  | .idleGatherCutsResult => { onBoth with neverOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  -- ## Disabled state
  | .vexNeedsSse => { onAmd with neverOn := kernelAmdChips }
  | .evexNeedsSse => { onAmd with neverOn := [.zen4, .zen5] }
  | .vexMxcsrIgnoresEm => { onAmd with neverOn := kernelAmdChips }
  | .vexMxcsrNeedsAvx => { onAmd with neverOn := kernelAmdChips }
  | .maskmovqNeedsSse => { onAmd with neverOn := kernelAmdChips }
  | .fxsaveWithoutSseFree => { onBoth with neverOn := kernelChips }
  | .repeatCheckedLast => { onBoth with neverOn := fromSapphireRapids ++ kernelAmdChips }
  -- ## x87
  | .outsideDomainFree => { onBoth with neverOn := everyChip }
  | .identityUnderflows => { onIntel with neverOn := intelChips }
  | .partialQuotientFree => { onIntel with neverOn := intelChips }
  | .reservedPrecision => { onBoth with neverOn := everyChip }
  | .unsetCodesFree => { onBoth with neverOn := everyChip }
  | .fcomiKeepsFlags => { onAmd with neverOn := amdChips }
  | .fcomiClearsC1 => { onBoth with neverOn := everyChip }
  | .stoppedCompareSilent => { onBoth with neverOn := everyChip }
  | .denormalLoadStops => { onAmd with neverOn := amdChips }
  | .stoppedStoreChecked =>
    { onBoth with neverOn := intelChips, alwaysOn := [.zen2, .zen3, .zen4, .zen5] }
  | .dataPointerLost => { onBoth with neverOn := everyChip }
  | .errorSignalFree => { onBoth with neverOn := kernelAmdChips }
  | .x87ErrorEndsDelay => onIntel
  -- ## MMX
  | .cvtpi2psEntersMmx => { onBoth with neverOn := everyChip }
  | .cvtpi2pdEntersMmx => { onAmd with neverOn := amdChips }
  | .mmxResetsTopFirst => onIntel
  | .mmxFaultKeepsTop => { onIntel with neverOn := intelChips }
  | .maskmovqFaultKeepsX87 => { onBoth with neverOn := everyChip }
  -- ## Save areas
  | .areaChecksFree => { onBoth with neverOn := kernelChips }
  | .supervisorAreaChecksFree => onBoth
  | .areaEndsChecked => { onBoth with alwaysOn := everyChip }
  | .legacyAreaStartChecked =>
    { onBoth with alwaysOn := intelChips ++ [.zen2, .zen3, .zen4, .zen5] }
  | .areaStartChecked =>
    { onBoth with neverOn := [.zen2, .zen3, .zen4, .zen5], alwaysOn := intelChips }
  | .headerTailChecked => { onBoth with neverOn := kernelChips }
  | .mxcsrCheckFree => { onBoth with neverOn := kernelAmdChips ++ fromIceLake }
  | .savePaddingFree => { onBoth with neverOn := kernelChips }
  | .xfdCheckedFirst => onBoth
  | .areaFieldsJoined => onBoth
  | .faultResetsFields =>
    { onBoth with
      neverOn := [.iceLake, .sapphireRapids, .emeraldRapids, .graniteRapids, .zen4, .zen5] }
  | .restoreClearsSelectors => { onAmd with neverOn := kernelAmdChips }
  | .restoreKeepsPointers => { onAmd with neverOn := amdChips }
  | .pointersWide => { onBoth with neverOn := [.skylake, .cascadeLake, .zen3] }
  | .dataPointerCut => { onIntel with neverOn := fromIceLake }
  -- ## Descriptors and segment loads
  | .nullSelectorKeepsBase => { onAmd with neverOn := [.zen2] }
  | .droppedSegmentKeepsBase => onAmd
  | .selectorFillsSlot => { onIntel with neverOn := intelChips }
  | .kernelSelectorFillsSlot => { onIntel with neverOn := intelChips }
  | .descriptorCheckedWhole => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .markLocksBus => { onBoth with neverOn := [.zen5] }
  | .nullLdtrRefused => { onBoth with neverOn := kernelChips }
  | .tableIndexWraps => { onAmd with alwaysOn := kernelAmdChips }
  | .refusedProbeFaults => { onBoth with neverOn := kernelChips }
  | .larFreesLimit => { onIntel with neverOn := intelChips }
  | .larSkipsSecondEntry => { onIntel with neverOn := intelChips }
  | .larLslSecondEntryInLimit => { onAmd with alwaysOn := kernelAmdChips }
  | .lldtLtrReadTwoEntries => { onIntel with neverOn := intelChips }
  | .arplNeedsWritable => { onBoth with neverOn := everyChip }
  | .systemChecksReorder => onBoth
  | .errorCodeFree => { onBoth with neverOn := kernelChips }
  -- ## Changes of width
  | .upperHalvesLost => { onBoth with neverOn := everyChip }
  | .legacyUpperHalvesLost => { onBoth with neverOn := kernelChips }
  | .initUpperHalvesFree => { onBoth with neverOn := kernelChips }
  | .pagingOffLosesRegisters => { onBoth with neverOn := kernelChips }
  | .upperRspFree => { onBoth with neverOn := kernelChips }
  | .upperRspDropped => onBoth
  | .returnLoadsWideStack => { onIntel with neverOn := intelChips }
  | .gateLoadsWideStack => { onBoth with neverOn := kernelChips }
  | .farTargetWhole => { onIntel with neverOn := intelChips }
  | .narrowTargetCanonical => { onBoth with neverOn := intelChips }
  | .outerTargetCanonical =>
    { onBoth with neverOn := [.skylake, .cascadeLake], alwaysOn := fromIceLake }
  -- ## Far transfers
  | .farCallPushesFirst => { onIntel with neverOn := intelChips }
  | .gateTargetCheckedFirst => { onBoth with neverOn := kernelChips }
  | .gateRightsFree => { onBoth with neverOn := intelChips }
  | .outerStackReadFirst =>
    { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips ++ [.zen2] }
  | .frameFaultsReorder => onBoth
  | .releasedLengthCut => { onIntel with alwaysOn := intelChips }
  | .returnDropsNull => { onBoth with neverOn := kernelChips }
  | .returnDisablesNull => onIntel
  -- ## Delivery
  | .framePushedInOrder => { onBoth with alwaysOn := kernelChips }
  | .framePaddingFree => { onBoth with neverOn := kernelChips }
  | .stackTopChecked => { onBoth with neverOn := kernelChips }
  | .badStackInternal => { onBoth with neverOn := intelChips ++ [.zen3] }
  | .doubleFaultFrameFree => { onBoth with neverOn := kernelChips }
  | .fetchBitNeedsNxe => { onAmd with neverOn := kernelAmdChips }
  | .movSsShadowAfterSti => { onBoth with alwaysOn := kernelChips }
  | .movSsShadowAfterMovSs => onBoth
  | .nmiAfterSti => { onBoth with neverOn := kernelChips }
  | .fredDropsStiDelay => onIntel
  -- ## Tasks
  | .taskCheckedWhole => { onBoth with neverOn := kernelAmdChips }
  | .taskEffectsFree => { onBoth with neverOn := kernelChips }
  | .taskSelectorFillsSlot => { onAmd with neverOn := kernelAmdChips }
  | .taskIretRaisesGp => { onIntel with neverOn := intelChips }
  | .narrowTaskRefused => onBoth
  | .narrowTaskMapFree => { onBoth with neverOn := kernelChips }
  -- ## Virtual-8086 mode and virtual interrupts
  | .vipFaults => { onBoth with alwaysOn := kernelChips }
  | .pviCoversV86 => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .vmeCoversProtectedMode => { onBoth with neverOn := kernelChips }
  | .vifPopfKeepsTf => { onAmd with alwaysOn := kernelAmdChips }
  | .vifIretKeepsTf => { onIntel with alwaysOn := intelChips }
  | .v86RefusalsReorder => { onBoth with neverOn := kernelChips }
  | .v86VectorReadFree => { onBoth with neverOn := kernelChips }
  | .leavingV86DropsBase => { onIntel with neverOn := intelChips }
  | .wideV86TargetRefused => { onBoth with neverOn := kernelChips }
  | .v86SlotsFree => { onBoth with neverOn := kernelChips }
  | .v86IretClearsRf => { onBoth with neverOn := kernelChips }
  -- ## Shadow stacks
  | .shadowOrderFree => { onBoth with neverOn := kernelChips }
  | .returnTargetCheckedFirst => { onBoth with neverOn := kernelAmdChips }
  | .shadowSavesWholeIp => { onIntel with alwaysOn := fromSapphireRapids }
  | .shadowFrameFirst => { onAmd with neverOn := kernelAmdChips }
  | .shadowFramePushedInOrder => { onBoth with alwaysOn := fromSapphireRapids ++ kernelAmdChips }
  | .shadowSlotCheckedFirst => { onBoth with neverOn := fromSapphireRapids }
  | .shadowPaddedAlways => { onBoth with alwaysOn := fromSapphireRapids ++ kernelAmdChips }
  | .shadowReturnCut => { onBoth with neverOn := fromSapphireRapids }
  | .farShadowWhole => { onIntel with alwaysOn := fromSapphireRapids }
  | .highShadowOnReturn => onAmd
  | .highShadowOnJump => { onAmd with neverOn := kernelAmdChips }
  | .tokenBlockChecked => { onBoth with neverOn := kernelAmdChips, alwaysOn := fromSapphireRapids }
  | .bareTokenBlockChecked => { onBoth with neverOn := fromSapphireRapids ++ kernelAmdChips }
  | .taskTokenBlockChecked => { onBoth with neverOn := fromSapphireRapids }
  | .shadowAlignmentChecked => { onBoth with alwaysOn := fromSapphireRapids ++ [.zen3, .zen4] }
  | .wrssAlignedFirst => { onBoth with alwaysOn := fromSapphireRapids ++ [.zen3] }
  | .rstorsspAlignedFirst => { onBoth with neverOn := fromSapphireRapids, alwaysOn := [.zen3] }
  | .wrussAlignedFirst => { onBoth with alwaysOn := fromSapphireRapids }
  | .clrssbsyAlignedFirst => { onBoth with neverOn := fromSapphireRapids }
  | .clrssbsyKeepsStack => { onAmd with neverOn := [.zen5] }
  | .saveprevsspChecksMode => { onBoth with neverOn := kernelAmdChips ++ fromSapphireRapids }
  | .rdsspIn8086Mode => { onBoth with neverOn := fromSapphireRapids }
  -- ## Branch tracking and transactions
  | .directFarUntracked => { onBoth with neverOn := fromSapphireRapids }
  | .endbranchBeforeLength => { onBoth with neverOn := fromSapphireRapids }
  | .legacyMapIgnoresAc => { onBoth with neverOn := fromSapphireRapids }
  | .sysenterCopiesTracker => onIntel
  | .xbeginResetsTracker => { onIntel with alwaysOn := fromSapphireRapids }
  | .xbeginSkipsStep => { onIntel with alwaysOn := intelChips }
  | .lockElided => { onIntel with neverOn := fromIceLake }
  -- ## Breakpoints
  | .debugTrapsInexact => onBoth
  | .plainTrapsInexact => { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] }
  | .systemTrapsInexact => { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake] }
  | .longBreakpointFree => { onBoth with neverOn := kernelChips }
  | .longCodeBreakpoint => { onBoth with neverOn := kernelChips }
  | .disabledPortBreakpoint => onBoth
  | .trapReportFree => { onBoth with neverOn := fromIceLake ++ kernelAmdChips }
  | .disabledSlotsReported =>
    { onIntel with neverOn := fromIceLake, alwaysOn := [.skylake, .cascadeLake] }
  | .nextBreakpointReported => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  | .oldHitsKept => { onBoth with neverOn := kernelChips }
  | .int1KeepsHits => { onBoth with neverOn := intelChips, alwaysOn := kernelAmdChips }
  | .int1KeepsControls => { onBoth with neverOn := intelChips }
  | .debugSetsBusLockBit => { onBoth with neverOn := [.zen5], alwaysOn := fromSapphireRapids }
  | .debugBitsFree => { onBoth with neverOn := kernelAmdChips ++ [.iceLake] }
  -- ## Single steps, held traps and the resume flag
  | .untakenBranchTraps => { onAmd with neverOn := kernelAmdChips }
  | .untakenBranchTrapsIfHeld => onAmd
  | .kernelBranchStepFree => { onBoth with neverOn := kernelChips }
  | .steppedHaltStops => { onBoth with neverOn := intelChips }
  | .steppedWaitStops => { onBoth with neverOn := intelChips ++ [.zen5] }
  | .waitSkipsDebug => { onAmd with neverOn := [.zen4, .zen5], alwaysOn := [.zen3] }
  | .heldStepTraps => { onBoth with neverOn := kernelChips }
  | .heldTrapFree => onBoth
  | .breakpointAfterMovSs => { onAmd with alwaysOn := kernelAmdChips }
  | .trapResumeFlagFree => { onBoth with neverOn := intelChips ++ [.zen3, .zen4] }
  | .suspendKeepsRf => { onAmd with alwaysOn := [.zen4, .zen5] }
  | .portSuspendSetsRf => onAmd
  | .faultClearsRf => { onBoth with neverOn := intelChips }
  | .gdFaultClearsRf => { onBoth with neverOn := kernelAmdChips, alwaysOn := intelChips }
  -- ## Control registers and paging modes
  | .cr0DropsUnused => { onAmd with neverOn := kernelAmdChips }
  | .cr3DropsUnused => { onBoth with neverOn := kernelChips }
  | .smswFreesUpperHalf => { onIntel with neverOn := intelChips }
  | .pdptesRefused => { onBoth with neverOn := intelChips }
  | .writeProtectLoadsPdptes =>
    { onBoth with neverOn := [.skylake, .cascadeLake, .iceLake], alwaysOn := fromSapphireRapids }
  | .controlsKeepTlb => { onBoth with neverOn := kernelChips }
  | .keysKeepTlb => { onBoth with neverOn := kernelAmdChips }
  | .pagingSwitchNeedsIdentity => { onBoth with neverOn := kernelChips }
  | .la57Changes => { onAmd with neverOn := [.zen4, .zen5] }
  -- ## Other system instructions and registers
  | .syscallUnchecked => onAmd
  | .sysenterCsNarrow => { onAmd with neverOn := kernelAmdChips }
  | .syscallMsrHalfCounts => { onIntel with neverOn := intelChips }
  | .userMonitor => onAmd
  | .monitorWatchesCode => onIntel
  | .mwaitIgnoresUpperRcx => { onAmd with neverOn := kernelAmdChips }
  | .rdpruSetsFlags => { onAmd with neverOn := kernelAmdChips }
  | .clzeroFaultsInLine => { onAmd with neverOn := amdChips }
  | .enqcmdTargetFirst => { onIntel with neverOn := fromSapphireRapids }
  | .pvalidateChecksPage => onAmd
  | .rsmChecksLevel => { onBoth with neverOn := kernelChips }
  | .commandBitsUnchecked => { onIntel with neverOn := [.iceLake, .sapphireRapids] }
  -- ## INIT and the APIC
  | .initKeepsCr8 => { onAmd with neverOn := [.zen4, .zen5] }
  | .initKeepsControls => { onAmd with neverOn := kernelAmdChips }
  | .initBeforeStep => { onBoth with neverOn := kernelAmdChips }
  | .initLowered => { onBoth with neverOn := kernelAmdChips ++ [.sapphireRapids] }
  | .pinsLoseMask => { onAmd with neverOn := [.zen4, .zen5] }
  | .earlierVectorFirst => { onAmd with neverOn := [.zen3] }
  | .tprReadPassesCr8 => onIntel
  | .apicErrorsFree => onAmd
  | .apicCornersFree => { onBoth with neverOn := kernelAmdChips }
  | .deadlineWriteInterrupts => onIntel
  | .lastCountFree => onIntel
  -- ## Virtual machines
  | .entryKeepsBuffer => { onBoth with neverOn := kernelAmdChips }
  | .exitKeepsBuffer => { onBoth with neverOn := intelChips }
  | .guestSwitchKeepsPrefetch => onBoth
  | .nestedFaultKeepsPage => { onBoth with neverOn := intelChips }
  | .exitLosesUpperHalves => { onBoth with neverOn := kernelChips }
  | .switchLosesRegisters => { onBoth with neverOn := kernelChips }
  -- ## SVM entries
  | .svmEffectsFree => { onAmd with neverOn := [.zen3, .zen4] }
  | .oddVmcb => { onAmd with neverOn := kernelAmdChips }
  | .wideV86Code => { onAmd with neverOn := kernelAmdChips }
  | .vmrunChecksPdptes => onAmd
  | .wholeSaveArea => { onAmd with neverOn := kernelAmdChips }
  | .spareCleanBitsCount => onAmd
  | .guestInterruptShadowHoldsTraps => onAmd
  | .hostShadowEnds => { onAmd with neverOn := kernelAmdChips }
  | .refusedVmrunSaves => { onAmd with neverOn := kernelAmdChips }
  | .refusedVmrunLoadsFree => { onAmd with neverOn := kernelAmdChips }
  | .refusedVmrunKeepsCopy => { onAmd with neverOn := kernelAmdChips }
  -- ## SVM intercepts and exits
  | .interceptOrder => { onAmd with neverOn := kernelAmdChips }
  | .debugAliasResolved => { onAmd with neverOn := kernelAmdChips }
  | .pauseCountLoose => onAmd
  | .heldEventNotIdle => { onAmd with neverOn := [.zen5] }
  | .iretHostNmisFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .svmReportsFree => { onAmd with neverOn := kernelAmdChips }
  | .invpcidReportFree => { onAmd with neverOn := kernelAmdChips }
  | .exitFetchesCode => { onAmd with neverOn := [.zen3, .zen4] }
  | .shutdownLosesGuest => { onAmd with neverOn := kernelAmdChips }
  | .nullSegmentSavedFree => { onAmd with neverOn := kernelAmdChips }
  | .exitReadsDescriptors => onAmd
  | .debugExitKeepsControls => { onAmd with neverOn := kernelAmdChips }
  | .exitSetsRf => { onAmd with neverOn := [.zen4, .zen5] }
  | .taskExitSetsRf => { onAmd with neverOn := [.zen4, .zen5] }
  | .int1ExitKeepsRf => { onAmd with neverOn := kernelAmdChips }
  -- ## Nested paging and AVIC
  | .invlpgaSparesNested => onAmd
  | .controlsNeedFlush => { onAmd with neverOn := [.zen4, .zen5] }
  | .writeProtectNeedsFlush => { onAmd with neverOn := [.zen4, .zen5] }
  | .nestedFetchMarked => { onAmd with neverOn := kernelAmdChips }
  | .trappedFetchLooksUser => { onAmd with neverOn := [.zen4] }
  | .absentEntryUnmarked => { onAmd with neverOn := kernelAmdChips }
  | .apicPageIgnoresAsid => { onAmd with neverOn := [.zen4, .zen5] }
  | .avicFree => { onAmd with neverOn := [.zen4, .zen5] }
  | .oddAvic => { onAmd with neverOn := [.zen4, .zen5] }
  | .ipiIndexCountsCluster => { onAmd with neverOn := [.zen4], alwaysOn := [.zen5] }
  -- ## VMX entries
  | .sizesAreHostState => { onIntel with neverOn := intelChips }
  | .exitControlsNarrow =>
    { onIntel with
      neverOn := [.skylake, .cascadeLake, .iceLake, .sapphireRapids, .emeraldRapids]
      alwaysOn := [.graniteRapids] }
  | .guestRipWide => { onIntel with neverOn := fromIceLake }
  | .boundsBaseUnchecked => { onIntel with neverOn := intelChips }
  | .failedEntryLoads => { onIntel with neverOn := intelChips }
  | .entryTrimsTpr => onIntel
  | .missingListedMsrFatal => { onIntel with neverOn := fromIceLake }
  | .listsRefusePastApic => { onIntel with neverOn := intelChips }
  | .injectedNmiBlocks => { onIntel with neverOn := intelChips }
  | .injectedControlFaultCounts => { onIntel with neverOn := intelChips }
  | .injectedIntSteps => { onIntel with neverOn := intelChips }
  | .unclearedVmcsLingers => onIntel
  -- ## VMX exits
  | .exitBeforeDeviceFault => { onIntel with neverOn := intelChips }
  | .taskFaultsBeforeExit => { onIntel with neverOn := intelChips }
  | .exitsIgnoreInterruptShadow => { onIntel with neverOn := intelChips }
  | .parkedInitKept => { onIntel with neverOn := intelChips }
  | .wbinvdHeedsRepne =>
    { onIntel with
      neverOn := [.skylake, .cascadeLake, .iceLake, .graniteRapids]
      alwaysOn := [.sapphireRapids, .emeraldRapids] }
  | .inactiveControlsAct => { onIntel with neverOn := intelChips }
  | .vmxReportsFree => { onIntel with neverOn := intelChips }
  | .vmxOptionsReportFree => { onIntel with neverOn := intelChips }
  | .idleExitFieldsFree => { onIntel with neverOn := intelChips }
  | .unusableHidesAddress => { onIntel with neverOn := intelChips }
  | .exitAddressNarrow => { onIntel with neverOn := intelChips }
  | .exitDropsHeldStep => { onIntel with neverOn := intelChips }
  -- ## Timers in guests
  | .timerOfOneStalls => onIntel
  | .timerLossFree => onIntel
  | .timerFollowsCounter => onIntel
  | .instructionTimesOut => onIntel
  | .timeoutLosesGuest => onIntel
  | .timeoutLosesEvent => onIntel
  | .tscMsrUnscaled => { onIntel with neverOn := intelChips }
  | .scaledAdjustFree => { onAmd with neverOn := [.zen5] }
  -- ## EPT and the virtual APIC
  | .suppressIgnored => { onIntel with neverOn := fromSapphireRapids }
  | .apicPageMissed => { onIntel with neverOn := intelChips }
  | .virtualPprInPage => { onIntel with neverOn := intelChips }
  | .notificationHidesRequest => { onIntel with neverOn := fromSapphireRapids }
  | .apicExitsOptional => { onIntel with neverOn := intelChips }
  | .virtualTprNarrow => { onIntel with neverOn := intelChips }

def Vendor.profile : Vendor → Profile
  | .intel => fun d => d.standing.intel
  | .amd => fun d => d.standing.amd

def Standing.settle (s : Standing) (c : Chip) : Policy → Policy
  | .may => if s.neverOn.contains c then .never else if s.alwaysOn.contains c then .always else .may
  | x => x

/-- The profile, settled for each choice that the chip never or always shows. -/
def Profile.seenOn (p : Profile) (c : Chip) : Profile := fun d => d.standing.settle c (p d)

end X86
