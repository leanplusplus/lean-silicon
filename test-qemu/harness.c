/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Freestanding x86-64 QEMU test harness calling lean-silicon emitted ELF64 functions */
#include <stdint.h>
#include <stddef.h>

/* Serial output on COM1 (0x3f8) */
static inline void outb(uint16_t port, uint8_t val) {
  __asm__ volatile ("outb %0, %1" : : "a"(val), "Nd"(port));
}
static inline uint8_t inb(uint16_t port) {
  uint8_t ret;
  __asm__ volatile ("inb %1, %0" : "=a"(ret) : "Nd"(port));
  return ret;
}

static void serial_putc(char c) {
  while ((inb(0x3f8 + 5) & 0x20) == 0) {}
  outb(0x3f8, (uint8_t)c);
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

/* Functions emitted natively by lean-silicon (via Rattle X86.encode, zero Clang) */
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

/* General boxed Lean 4 module emitted natively by lean-silicon (build/lean_silicon_boxed.o) */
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
extern void *lp_lean_x2dsilicon_LeanSilicon_Test_BoxedFixtures_ioCompute(void *tagged_n);

/* Freestanding lean_rt.c leak counter + release helper */
extern uint64_t lean_rt_live_allocs(void);
extern uint64_t lean_rt_total_allocs(void);
extern uint64_t lean_rt_total_frees(void);
extern void lean_rt_dec(void *o);

/* Zero-C `--no-boxed` cross-module zero-copy + UnboxScalars suite (0 lean_* runtime calls) */
extern uint64_t zc_noboxed_suite(uint64_t buf_addr, uint64_t seed);

static int fail_count = 0;

static void check_eq(const char *name, uint64_t got, uint64_t expected) {
  if (got == expected) {
    serial_puts("  [QEMU-PASS] ");
    serial_puts(name);
    serial_puts(" = ");
    serial_puthex(got);
    serial_puts("\n");
  } else {
    serial_puts("  [QEMU-FAIL] ");
    serial_puts(name);
    serial_puts(": got ");
    serial_puthex(got);
    serial_puts(", expected ");
    serial_puthex(expected);
    serial_puts("\n");
    fail_count++;
  }
}

int qemu_test_main(void) {
  serial_puts("=== lean-silicon QEMU x86-64 Bare-Metal Execution Test ===\n");

  /* 1. ctEq4: 8-arg SysV ABI (6 regs + 2 stack args!) */
  check_eq("ctEq4(equal)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL,
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL),
    1ULL);
  check_eq("ctEq4(diff_stack_arg7)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 42ULL,
      0xdeadbeefcafebabeULL, 0x0123456789abcdefULL, 0xffffffffffffffffULL, 43ULL),
    0ULL);
  check_eq("ctEq4(diff_stack_arg6)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_ctEq4(
      1ULL, 2ULL, 3ULL, 4ULL,
      1ULL, 2ULL, 9ULL, 4ULL),
    0ULL);

  /* 2. selectBit, selectMask, carryOf, mix64 */
  check_eq("selectBit(1)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit(1ULL, 0x1111ULL, 0x2222ULL),
    0x1111ULL);
  check_eq("selectBit(0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectBit(0ULL, 0x1111ULL, 0x2222ULL),
    0x2222ULL);
  check_eq("selectMask(~0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask(0xffffffffffffffffULL, 0xaaaaULL, 0xbbbbULL),
    0xaaaaULL);
  check_eq("selectMask(0)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_selectMask(0ULL, 0xaaaaULL, 0xbbbbULL),
    0xbbbbULL);
  check_eq("carryOf(overflow)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf(0xffffffffffffffffULL, 1ULL, 0ULL),
    1ULL);
  check_eq("carryOf(no_overflow)",
    lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_carryOf(10ULL, 20ULL, 30ULL),
    0ULL);
  {
    uint64_t x = (1ULL + 2ULL) * 0x9e3779b97f4a7c15ULL;
    uint64_t y = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    check_eq("mix64(1,2,3)",
      lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_mix64(1ULL, 2ULL, 3ULL),
      y ^ 3ULL);
  }

  /* 3. Lean LCNF tail-recursive loop: iterMix */
  {
    uint64_t ref = 0xcbf29ce484222325ULL;
    for (uint64_t c = 16; c > 0; c--) {
      ref = (ref ^ c) * 0x100000001b3ULL;
    }
    check_eq("iterMix(16)",
      lp_lean_x2dsilicon_LeanSilicon_Test_Fixtures_iterMix(0xcbf29ce484222325ULL, 16ULL),
      ref);
  }

  /* 4. secretStackWipe */
  check_eq("silicon_secret_stack_wipe",
    silicon_secret_stack_wipe(
      0x1111222233334444ULL, 0x5555666677778888ULL,
      0x9999aaaabbbbccccULL, 0xddddeeeeffff0001ULL),
    0x1111222233334444ULL ^ 0x5555666677778888ULL ^
    0x9999aaaabbbbccccULL ^ 0xddddeeeeffff0001ULL);

  /* 5. Constant-time byte-loop memory equality */
  static const uint8_t buf1[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
  static const uint8_t buf2[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,99};
  check_eq("silicon_ct_mem_eq(equal)", silicon_ct_mem_eq(buf1, buf1, 16), 1ULL);
  check_eq("silicon_ct_mem_eq(diff)",  silicon_ct_mem_eq(buf1, buf2, 16), 0ULL);

  /* 6. General boxed Lean 4 module (55 funcs, 48 globals, RC, FBIP, closures, Array, String, ByteArray, IO) */
  serial_puts("--- General Boxed Lean 4 (lean_silicon_boxed.o) ---\n");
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
  serial_puts("  [QEMU-HEAP] total_allocs=");
  serial_puthex(lean_rt_total_allocs());
  serial_puts(" total_frees=");
  serial_puthex(lean_rt_total_frees());
  serial_puts("\n");

  /* 7. Zero-C `--no-boxed` cross-module Volatile + MutByteSlice + @* DmaBuf + ByteSpan + UnboxScalars */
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
    serial_puts("=== ALL QEMU x86-64 TESTS PASSED ===\n");
    return 0;
  } else {
    serial_puts("=== QEMU x86-64 TESTS FAILED ===\n");
    return 1;
  }
}
