/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Freestanding AArch64 QEMU (`-M virt`, `-cpu max` LSE & `-cpu cortex-a53` ARMv8.0-A)
   test harness executing lean-silicon emitted ELF64 objects. */
#include <stdint.h>
#include <stddef.h>

/* PL011 UART at 0x09000000 on QEMU `-M virt` */
#define PL011_DR (*(volatile uint32_t *)0x09000000UL)

static void serial_putc(char c) {
  PL011_DR = (uint32_t)(uint8_t)c;
}

static void serial_puts(const char *s) {
  while (*s) serial_putc(*s++);
}

static void serial_puthex(uint64_t v) {
  static const char hex[] = "0123456789abcdef";
  serial_puts("0x");
  for (int i = 60; i >= 0; i -= 4) {
    serial_putc(hex[(v >> i) & 0xf]);
  }
}

/* Secret & scalar functions emitted natively by lean-silicon ARM64 ELF64 backend */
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

/* General boxed Lean 4 module (exercises LSE vs ARMv8.0-A LDAXR/STLXR loops on Cortex-A53!) */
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
extern void *lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_ioCompute(void *tagged_n);

/* Zero-C `--no-boxed` cross-module Volatile + MutByteSlice + @* DmaBuf + ByteSpan + UnboxScalars */
extern uint64_t zc_noboxed_suite(uint64_t buf_addr, uint64_t seed);

extern uint64_t lean_rt_live_allocs(void);
extern uint64_t lean_rt_total_allocs(void);
extern uint64_t lean_rt_total_frees(void);
extern void lean_rt_dec(void *o);

static int fail_count = 0;

static void check_eq(const char *name, uint64_t got, uint64_t expected) {
  if (got == expected) {
    serial_puts("  [QEMU-ARM64-PASS] ");
    serial_puts(name);
    serial_puts(" = ");
    serial_puthex(got);
    serial_puts("\n");
  } else {
    serial_puts("  [QEMU-ARM64-FAIL] ");
    serial_puts(name);
    serial_puts(": got ");
    serial_puthex(got);
    serial_puts(", expected ");
    serial_puthex(expected);
    serial_puts("\n");
    fail_count++;
  }
}

int qemu_arm64_test_main(void) {
  serial_puts("=== lean-silicon QEMU AArch64 Bare-Metal Execution Test ===\n");

  check_eq("ctEq4(equal)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL,
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL),
    1ULL);
  check_eq("ctEq4(diff)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL,
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 43ULL),
    0ULL);
  check_eq("selectBit(1)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit(1ULL, 0x1111ULL, 0x2222ULL),
    0x1111ULL);
  check_eq("selectMask(~0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask(0xffffffffffffffffULL, 0xaaaaULL, 0xbbbbULL),
    0xaaaaULL);
  check_eq("carryOf(overflow)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf(0xffffffffffffffffULL, 1ULL, 0ULL),
    1ULL);
  check_eq("silicon_secret_stack_wipe",
    silicon_secret_stack_wipe(
      0x1111222233334444ULL, 0x5555666677778888ULL,
      0x9999aaaabbbbccccULL, 0xddddeeeeffff0001ULL),
    0x1111222233334444ULL ^ 0x5555666677778888ULL ^
    0x9999aaaabbbbccccULL ^ 0xddddeeeeffff0001ULL);
  {
    static const uint8_t buf1[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
    static const uint8_t buf2[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,99};
    check_eq("silicon_ct_mem_eq(equal)", silicon_ct_mem_eq(buf1, buf1, 16), 1ULL);
    check_eq("silicon_ct_mem_eq(diff)",  silicon_ct_mem_eq(buf1, buf2, 16), 0ULL);
  }

  serial_puts("--- General Boxed Lean 4 (LSE / ARMv8.0-A LDAXR+STLXR) ---\n");
  {
    void *init_res = initialize_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures(1);
    uint8_t init_tag = ((const uint8_t *)init_res)[7];
    check_eq("initialize_BoxedFixtures.tag", init_tag, 0ULL);
    lean_rt_dec(init_res);
    check_eq("live_allocs(after init)", lean_rt_live_allocs(), 0ULL);
  }
  check_eq("testListFbip(25)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testListFbip(25ULL), 325ULL);
  check_eq("testTree(15)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testTree(15ULL), 105ULL);
  check_eq("testClosures(10)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testClosures(10ULL), 346ULL);
  check_eq("testBoxedOption(12345,67)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testBoxedOption(12345ULL, 67ULL), 184017ULL);
  check_eq("testNatOps(100,7)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testNatOps(100ULL, 7ULL), 997ULL);
  check_eq("testArrayOps(12)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testArrayOps(12ULL), 5121056ULL);
  check_eq("testStringOps(0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_testStringOps(0ULL), 20202ULL);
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
    void *tagged10 = (void *)(uintptr_t)((10ULL << 1) | 1ULL);
    void *io_res = lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_ioCompute(tagged10);
    uint8_t io_tag = ((const uint8_t *)io_res)[7];
    uint64_t io_val = *(const uint64_t *)((const uint8_t *)io_res + 8);
    check_eq("ioCompute(10).tag", io_tag, 0ULL);
    check_eq("ioCompute(10).val", io_val >> 1, 115ULL);
    lean_rt_dec(io_res);
  }
  check_eq("lean_rt_live_allocs(final)", lean_rt_live_allocs(), 0ULL);

  serial_puts("--- Zero-C --no-boxed Cross-Module Zero-Copy & UnboxScalars ---\n");
  {
    static uint8_t zc_buf[128] __attribute__((aligned(16)));
    for (size_t i = 0; i < sizeof(zc_buf); i++) zc_buf[i] = 0xCCu;
    uint64_t allocs_before = lean_rt_total_allocs();
    uint64_t zc_got = zc_noboxed_suite((uint64_t)(uintptr_t)zc_buf, 0ULL);
    check_eq("zc_noboxed_suite", zc_got, 0x5A435F4F4B5F3234ULL);
    check_eq("zc_noboxed_suite(0_heap_allocs)", lean_rt_total_allocs() - allocs_before, 0ULL);
    check_eq("zc_buf[24..27] zeroRange", *(const uint32_t *)(zc_buf + 24), 0ULL);
  }

  if (fail_count == 0) {
    serial_puts("=== ALL QEMU AARCH64 TESTS PASSED ===\n");
    return 0;
  }
  serial_puts("=== QEMU AARCH64 TESTS FAILED ===\n");
  return 1;
}
