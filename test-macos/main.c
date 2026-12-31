/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Native Apple Silicon macOS test harness linking lean-silicon zero-Clang ARM64 Mach-O .o files
   directly against the real production Lean 4 runtime (`libleanshared.dylib`). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Real Lean 4 runtime entrypoints from libleanshared.dylib */
extern void lean_initialize_runtime_module(void);
extern void lean_dec_ref_cold(void *o);

static inline void rt_dec(void *o) {
  if (((uintptr_t)o & 1u) != 0 || o == NULL) return;
  int32_t *rc = (int32_t *)o;
  if (*rc > 1) { (*rc)--; return; }
  if (*rc != 0) lean_dec_ref_cold(o);
}

/* Secret & scalar functions emitted natively by lean-silicon ARM64 backend (Mach-O .o) */
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
    uint64_t b0, uint64_t b1, uint64_t b2, uint64_t b3);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit(
    uint64_t b, uint64_t x, uint64_t y);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask(
    uint64_t m, uint64_t x, uint64_t y);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf(
    uint64_t a, uint64_t b, uint64_t s);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_mix64(
    uint64_t a, uint64_t b, uint64_t c);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_iterMix(
    uint64_t acc, uint64_t count);
extern uint64_t silicon_secret_stack_wipe(
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);
extern uint64_t silicon_ct_mem_eq(const uint8_t *a, const uint8_t *b, uint64_t n);

/* General boxed Lean 4 module emitted natively by lean-silicon ARM64 backend (Mach-O .o) */
extern void *initialize_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures(uint8_t builtin);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testListFbip(uint64_t n);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testTree(uint64_t n);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testClosures(uint64_t n);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testBoxedOption(uint64_t a, uint64_t b);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testNatOps(uint64_t a, uint64_t b);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testArrayOps(uint64_t n);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testStringOps(uint64_t flag);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testByteArray(uint64_t n);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testGlobalsFn(uint64_t x);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testPackedPair(uint64_t x, uint64_t y);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testPackedPairFlag(uint64_t x, uint64_t y);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testTupleLoopBoxes(uint64_t n);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testPackedPairLoop(uint64_t n, uint64_t x, uint64_t y);
extern void *lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_ioCompute(void *tagged_n);

/* ByteArray.ugetUInt64LE / usetUInt64LE / UInt32LE unboxed ARM64 Mach-O module (#9) */
extern void *initialize_ByteArrayLETest(uint8_t builtin);
extern uint64_t ba_le_aligned_unaligned(uint64_t seed);
extern uint64_t ba_le_cow_shared(uint64_t seed);
extern uint64_t ba_le_unique_inplace(uint64_t seed);

/* Stack allocation & frame layout audit module (#2) */
extern uint64_t stack_large_frame_stress(uint64_t x);
extern uint64_t stack_huge_outargs(uint64_t x);
extern uint64_t stack_liveness_80blocks(uint64_t x);
extern uint64_t stack_secret_outargs(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);

/* Zero-copy + ByteSpan + UnboxScalars (both --no-boxed Zero-C and boxed ByteSpan modules) */
extern uint64_t zc_noboxed_suite(uint64_t buf_addr, uint64_t seed);
extern void *initialize_ZeroCopyBoxedTest(uint8_t builtin);
extern uint64_t zc_bytespan_boxed_suite(uint64_t seed);

/* Float / Float32 / FloatArray module emitted natively by lean-silicon ARM64 backend */
extern void *initialize_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures(uint8_t builtin);
extern double lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_f64Arith(double a, double b, double c);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_f64CmpMask(double a, double b);
extern float lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_f32RoundTrip(float a, float b);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_u64HighBitToF64Bits(uint64_t x);
extern double lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_testMixAndCallCrossing(
    uint64_t a, double x, uint64_t b, double y);
extern double lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_vec2NormSq(double x, double y);
extern uint64_t lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_testFloatArrayDot(uint64_t n);

static int failures = 0;

static void check_eq(const char *name, uint64_t got, uint64_t expected) {
  if (got == expected) {
    printf("  [APPLE-SILICON-PASS] %-28s = 0x%016llx (%llu)\n",
           name, (unsigned long long)got, (unsigned long long)got);
  } else {
    fprintf(stderr, "  [APPLE-SILICON-FAIL] %s: got 0x%016llx, expected 0x%016llx\n",
            name, (unsigned long long)got, (unsigned long long)expected);
    failures++;
  }
}

int main(void) {
  printf("=== lean-silicon Native Apple Silicon ARM64 + Real libleanshared.dylib Test ===\n");
  lean_initialize_runtime_module();

  /* 1. Secret & scalar kernels */
  check_eq("ctEq4(equal)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL,
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL),
    1ULL);
  check_eq("ctEq4(diff_arg7)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL,
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 43ULL),
    0ULL);
  check_eq("selectBit(1)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit(1ULL, 0x1111ULL, 0x2222ULL), 0x1111ULL);
  check_eq("selectMask(0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask(0ULL, 0xaaaaULL, 0xbbbbULL), 0xbbbbULL);
  check_eq("carryOf(overflow)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf(0xffffffffffffffffULL, 1ULL, 0ULL), 1ULL);
  {
    uint64_t x = (1ULL + 2ULL) * 0x9e3779b97f4a7c15ULL;
    uint64_t y = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    check_eq("mix64(1,2,3)",
      lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_mix64(1ULL, 2ULL, 3ULL), y ^ 3ULL);
  }
  {
    uint64_t ref = 0xcbf29ce484222325ULL;
    for (uint64_t c = 16; c > 0; c--) ref = (ref ^ c) * 0x100000001b3ULL;
    check_eq("iterMix(16)",
      lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_iterMix(0xcbf29ce484222325ULL, 16ULL), ref);
  }
  check_eq("silicon_secret_stack_wipe",
    silicon_secret_stack_wipe(
      0x1111222233334444ULL, 0x5555666677778888ULL,
      0x9999aaaabbbbccccULL, 0xddddeeeeffff0001ULL),
    0x1111222233334444ULL ^ 0x5555666677778888ULL ^
    0x9999aaaabbbbccccULL ^ 0xddddeeeeffff0001ULL);
  {
    static const uint8_t b1[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
    static const uint8_t b2[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,99};
    check_eq("silicon_ct_mem_eq(eq)", silicon_ct_mem_eq(b1, b1, 16), 1ULL);
    check_eq("silicon_ct_mem_eq(ne)", silicon_ct_mem_eq(b1, b2, 16), 0ULL);
  }

  /* 2. General boxed Lean 4 linked directly against real libleanshared.dylib! */
  printf("--- General Boxed Lean 4 on Real libleanshared.dylib ---\n");
  {
    void *init_res = initialize_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures(1);
    check_eq("initialize_BoxedFixtures.tag", ((const uint8_t *)init_res)[7], 0ULL);
    rt_dec(init_res);
  }
  check_eq("testListFbip(25)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testListFbip(25ULL), 325ULL);
  check_eq("testListFbip(200)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testListFbip(200ULL), 20100ULL);
  check_eq("testTree(15)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testTree(15ULL), 105ULL);
  check_eq("testTree(100)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testTree(100ULL), 4950ULL);
  check_eq("testClosures(10)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testClosures(10ULL), 346ULL);
  check_eq("testBoxedOption(100,0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testBoxedOption(100ULL, 0ULL),
    0xffffffffffffffffULL);
  check_eq("testBoxedOption(12345,67)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testBoxedOption(12345ULL, 67ULL),
    184017ULL);
  check_eq("testNatOps(100,7)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testNatOps(100ULL, 7ULL), 997ULL);
  check_eq("testNatOps(42,42)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testNatOps(42ULL, 42ULL), 2001ULL);
  check_eq("testArrayOps(12)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testArrayOps(12ULL), 5121056ULL);
  check_eq("testStringOps(0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testStringOps(0ULL), 20202ULL);
  check_eq("testStringOps(1)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testStringOps(1ULL), 20200ULL);
  check_eq("testByteArray(32)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testByteArray(32ULL), 3536ULL);
  check_eq("testGlobalsFn(100)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testGlobalsFn(100ULL), 185ULL);
  check_eq("testPackedPair(10,7)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testPackedPair(10ULL, 7ULL),
    (10ULL * 31ULL + 7ULL) + ((0xAULL ^ 7ULL) * 31ULL + (10ULL + 7ULL)) * 7ULL);
  check_eq("testPackedPairFlag(10,7)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testPackedPairFlag(10ULL, 7ULL),
    (10ULL * 31ULL + 7ULL) + (11ULL + 9ULL * 31ULL));
  {
    uint64_t ml = 1ULL, mc = 2ULL, sh = 3ULL;
    for (uint64_t i = 0; i < 10ULL; i++) {
      uint64_t v = (ml + mc + i) ^ sh;
      ml = mc; mc = v; sh += 5ULL;
    }
    check_eq("testTupleLoopBoxes(10)",
      lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testTupleLoopBoxes(10ULL),
      ml + mc + sh);
  }
  {
    uint64_t acc = 0ULL, cur = 5ULL, y = 9ULL;
    for (uint64_t i = 0; i < 8ULL; i++) {
      acc += (cur + i) * 31ULL + (y ^ i);
      cur += 1ULL;
    }
    check_eq("testPackedPairLoop(8,5,9)",
      lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testPackedPairLoop(8ULL, 5ULL, 9ULL),
      acc);
  }
  {
    void *tagged10 = (void *)(uintptr_t)((10ULL << 1) | 1ULL);
    void *io_res = lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_ioCompute(tagged10);
    uint8_t io_tag = ((const uint8_t *)io_res)[7];
    uint64_t io_val = *(const uint64_t *)((const uint8_t *)io_res + 8);
    check_eq("ioCompute(10).tag", io_tag, 0ULL);
    check_eq("ioCompute(10).val", io_val >> 1, 115ULL);
    rt_dec(io_res);
  }

  /* 2b. ByteArray.ugetUInt64LE / usetUInt64LE / UInt32LE on real Apple Silicon ARM64 */
  printf("--- ByteArray LE Unboxed Load/Store on Real Apple Silicon + libleanshared.dylib ---\n");
  {
    void *init_ba = initialize_ByteArrayLETest(1);
    check_eq("initialize_ByteArrayLETest.tag", ((const uint8_t *)init_ba)[7], 0ULL);
    rt_dec(init_ba);
    check_eq("ba_le_aligned_unaligned(0)", ba_le_aligned_unaligned(0ULL), 1ULL);
    check_eq("ba_le_cow_shared(0)", ba_le_cow_shared(0ULL), 1ULL);
    check_eq("ba_le_unique_inplace(0)", ba_le_unique_inplace(0ULL), 1ULL);
  }

  /* 3. Float / Float32 / FloatArray native Apple Silicon ARM64 + real libleanshared.dylib */
  printf("--- Float / Float32 / FloatArray on Real Apple Silicon + libleanshared.dylib ---\n");
  {
    void *init_f = initialize_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures(1);
    check_eq("initialize_FloatFixtures.tag", ((const uint8_t *)init_f)[7], 0ULL);
    rt_dec(init_f);
    double r_arith = lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_f64Arith(3.5, 2.0, 4.0);
    double exp_arith = 8.5; /* sqrt((5.5)*4 - 1.75) + 4 = sqrt(20.25) + 4 = 4.5 + 4 = 8.5 */
    check_eq("f64Arith(3.5,2.0,4.0)==8.5", r_arith == exp_arith ? 1ULL : 0ULL, 1ULL);
    check_eq("f64CmpMask(NaN,1.0)",
      lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_f64CmpMask(__builtin_nan(""), 1.0), 8ULL);
    float r_f32 = lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_f32RoundTrip(1.25f, 2.5f);
    /* s = 3.75, d = 3.75 * 2.5 = 9.375, (9.375 - 1.25) / 2.5 = 8.125 / 2.5 = 3.25 */
    check_eq("f32RoundTrip(1.25,2.5)==3.25f", r_f32 == 3.25f ? 1ULL : 0ULL, 1ULL);
    double r_mix = lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_testMixAndCallCrossing(3ULL, 2.5, 7ULL, 4.25);
    /* r1 = 2.5*3 + 4.25*7 = 37.25; r2 = 4.25*7 + 2.5*3 = 37.25; 74.5 + 2.5 - 4.25 = 72.75 */
    check_eq("testMixAndCallCrossing==72.75", r_mix == 72.75 ? 1ULL : 0ULL, 1ULL);
    double r_vec = lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_vec2NormSq(3.0, 4.0);
    check_eq("vec2NormSq(3,4)==25.0", r_vec == 25.0 ? 1ULL : 0ULL, 1ULL);
    check_eq("testFloatArrayDot(10)==770",
      lp_lean_x2dsilicon_LeanSilicon_Test_FloatFixtures_testFloatArrayDot(10ULL), 770ULL);
  }

  /* 4. Stack allocation & frame layout audit (#2) on real Apple Silicon ARM64 */
  printf("--- Stack Allocation & Frame Layout Audit (#2) on Real Apple Silicon ---\n");
  check_eq("stack_large_frame_stress(1000)", stack_large_frame_stress(1000ULL), 26ULL * 1000ULL + 3699ULL);
  check_eq("stack_huge_outargs(42)", stack_huge_outargs(42ULL), 6ULL * 42ULL + 131ULL);
  check_eq("stack_liveness_80blocks", stack_liveness_80blocks(0x123456789ABC0000ULL), 0x123456789ABC0000ULL + 79ULL);
  check_eq("stack_secret_outargs",
    stack_secret_outargs(0x1111222233334444ULL, 0x5555666677778888ULL,
                         0x9999AAAABBBBCCCCULL, 0xDDDDEEEEFFFF0001ULL),
    0x1111222233334444ULL ^ 0x9999AAAABBBBCCCCULL);

  /* 5. Zero-Copy Systems & UnboxScalars (Volatile, MutByteSlice LE/BE, @* DmaBuf, ByteSpan, UnboxScalars) */
  printf("--- Zero-Copy Systems & UnboxScalars (--no-boxed Zero-C + ByteSpan) ---\n");
  {
    uint8_t zc_buf[128] __attribute__((aligned(16)));
    for (size_t i = 0; i < sizeof(zc_buf); i++) zc_buf[i] = 0xCCu;
    check_eq("zc_noboxed_suite", zc_noboxed_suite((uint64_t)(uintptr_t)zc_buf, 0ULL), 0x5A435F4F4B5F3234ULL);
    check_eq("zc_buf[24..27] zeroRange", *(const uint32_t *)(zc_buf + 24), 0ULL);
    void *init_zc = initialize_ZeroCopyBoxedTest(1);
    check_eq("initialize_ZeroCopyBoxedTest.tag", ((const uint8_t *)init_zc)[7], 0ULL);
    rt_dec(init_zc);
    check_eq("zc_bytespan_boxed_suite(7)", zc_bytespan_boxed_suite(7ULL), 0x425350414E5F4F4BULL);
  }

  if (failures == 0) {
    printf("=== ALL APPLE SILICON ARM64 + REAL libleanshared.dylib TESTS PASSED ===\n");
    return 0;
  }
  fprintf(stderr, "=== APPLE SILICON ARM64 TESTS FAILED (%d) ===\n", failures);
  return 1;
}
