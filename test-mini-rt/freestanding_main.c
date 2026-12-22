// SPDX-License-Identifier: AGPL-3.0-or-later
// Freestanding host harness: links compiled Lean + transitive `Init.*` objects + `emit-mini-rt`
// with ZERO `libleanrt.a`, ZERO `libgmp.a`, ZERO `libuv.a`, and ZERO stubbed `Init` initializers.
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int32_t rc; uint16_t cs_sz; uint8_t other, tag; } O;
typedef struct { O h; O *f[]; } Ctor;
typedef struct { O h; size_t size, cap; O *f[]; } Arr;

#define SC(o) ((uintptr_t)(o) & 1)
#define BOX(n) ((O *)(uintptr_t)(((size_t)(n) << 1) | 1))

uint64_t rt_live = 0;
uint64_t rt_total = 0;

void rt_stop(const char *s) {
  fprintf(stderr, "freestanding stop: %s\n", s);
  exit(3);
}

void *rt_malloc(size_t n) {
  void *p = malloc(n ? n : 8);
  if (!p) rt_stop("out of memory");
  rt_live++;
  rt_total++;
  return p;
}

void rt_free(void *p) {
  if (!p) return;
  rt_live--;
  free(p);
}

int32_t rt_utf8_strict(uint32_t a, uint32_t b, uint32_t c, uint32_t d, size_t n) {
  (void)a; (void)b; (void)c; (void)d; (void)n;
  rt_stop("utf8");
  return 0;
}

extern O *lean_alloc_object(size_t);
extern O *lean_mk_string_unchecked(const char *, size_t, size_t);
extern void lean_dec_ref_cold(O *o);

// Platform/version metadata & Init.Data.Repr cold helpers (no libleanrt.a/libgmp.a/libuv.a)
O *lean_system_platform_nbits(O *u) { (void)u; return BOX(64); }
uint8_t lean_system_platform_osx(O *u) { (void)u; return 1; }
uint8_t lean_system_platform_linux(O *u) { (void)u; return 0; }
uint8_t lean_system_platform_windows(O *u) { (void)u; return 0; }
uint8_t lean_system_platform_emscripten(O *u) { (void)u; return 0; }
O *lean_system_platform_target(O *u) { (void)u; return lean_mk_string_unchecked("freestanding", 12, 12); }
O *lean_version_get_major(O *u) { (void)u; return BOX(4); }
O *lean_version_get_minor(O *u) { (void)u; return BOX(38); }
O *lean_version_get_patch(O *u) { (void)u; return BOX(0); }
uint8_t lean_version_get_is_release(O *u) { (void)u; return 1; }
O *lean_version_get_special_desc(O *u) { (void)u; return lean_mk_string_unchecked("", 0, 0); }
O *lean_get_githash(O *u) { (void)u; return lean_mk_string_unchecked("", 0, 0); }
O *lean_cstr_to_nat(const char *s) { (void)s; return BOX(0); }
O *lean_nat_pow(O *a, O *b) {
  size_t base = SC(a) ? ((uintptr_t)a >> 1) : 0;
  size_t exp = SC(b) ? ((uintptr_t)b >> 1) : 0;
  size_t acc = 1;
  while (exp--) acc *= base;
  return BOX(acc & (((size_t)1 << 63) - 1));
}
O *lean_string_of_usize(size_t n) {
  char buf[32];
  int len = snprintf(buf, sizeof(buf), "%zu", n);
  return lean_mk_string_unchecked(buf, (size_t)len, (size_t)len);
}
O *lean_array_mk(O *list) {
  size_t n = 0;
  for (O *c = list; !SC(c); c = ((Ctor *)c)->f[1]) n++;
  Arr *a = (Arr *)lean_alloc_object(sizeof(Arr) + n * sizeof(O *));
  a->h.rc = 1; a->h.cs_sz = 0; a->h.other = 0; a->h.tag = 246;
  a->size = n; a->cap = n;
  size_t i = 0;
  for (O *c = list; !SC(c); c = ((Ctor *)c)->f[1]) {
    O *elem = ((Ctor *)c)->f[0];
    if (!SC(elem) && elem->rc > 0) elem->rc++;
    a->f[i++] = elem;
  }
  lean_dec_ref_cold(list);
  return &a->h;
}

extern O *runtime_initialize_FreestandingInit(uint8_t builtin);
extern uint64_t fs_run_check(uint8_t tag);

int main(void) {
  O *res = runtime_initialize_FreestandingInit(1);
  if (!res || res->tag != 0) {
    fprintf(stderr, "FAIL: runtime_initialize_FreestandingInit failed\n");
    return 1;
  }
  lean_dec_ref_cold(res);
  uint64_t after_init = rt_live;

  // Warm up lazy `_closed_*` once-cells (marked persistent on first call).
  uint64_t r0 = fs_run_check(0x11);
  if (r0 != 15) {
    fprintf(stderr, "FAIL: warmup fs_run_check returned %llu (expected 15)\n",
            (unsigned long long)r0);
    return 1;
  }
  uint64_t after_warmup = rt_live;
  uint64_t allocs_before = rt_total;

  // Repeated calls must allocate transient objects and free ALL of them (net rt_live delta == 0).
  uint64_t r1 = fs_run_check(0x2A);
  uint64_t r2 = fs_run_check(0x7F);
  uint64_t r3 = fs_run_check(0x00);
  uint64_t r4 = fs_run_check(0xFF);
  if (r1 != 15 || r2 != 15 || r3 != 15 || r4 != 15) {
    fprintf(stderr, "FAIL: fs_run_check returned %llu,%llu,%llu,%llu (expected 15)\n",
            (unsigned long long)r1, (unsigned long long)r2,
            (unsigned long long)r3, (unsigned long long)r4);
    return 1;
  }

  uint64_t transient_allocs = rt_total - allocs_before;
  uint64_t transient_live = rt_live - after_warmup;
  if (transient_allocs == 0) {
    fprintf(stderr, "FAIL: expected non-zero transient heap allocations\n");
    return 1;
  }
  if (transient_live != 0) {
    fprintf(stderr, "FAIL: freestanding memory leak: rt_live=%llu != after_warmup=%llu\n",
            (unsigned long long)rt_live, (unsigned long long)after_warmup);
    return 1;
  }

  printf("freestanding_init: PASS (4/4 calls=15, persistent=%llu [init=%llu], transient_allocs=%llu, transient_live=%llu)\n",
         (unsigned long long)after_warmup, (unsigned long long)after_init,
         (unsigned long long)transient_allocs, (unsigned long long)transient_live);
  return 0;
}
