/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Minimal freestanding lean.h-ABI-exact x86-64 runtime for QEMU verification of lean-silicon */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

typedef struct lean_object {
  int32_t m_rc;
  uint16_t m_cs_sz;
  uint8_t m_other;
  uint8_t m_tag;
} lean_object;

typedef struct {
  lean_object m_header;
  lean_object *m_objs[];
} lean_ctor_object;

typedef struct {
  lean_object m_header;
  void *m_fun;
  uint16_t m_arity;
  uint16_t m_num_fixed;
  lean_object *m_objs[];
} lean_closure_object;

typedef struct {
  lean_object m_header;
  size_t m_size;
  size_t m_capacity;
  lean_object *m_data[];
} lean_array_object;

typedef struct {
  lean_object m_header;
  size_t m_size;
  size_t m_capacity;
  uint8_t m_data[];
} lean_sarray_object;

typedef struct {
  lean_object m_header;
  size_t m_size;
  size_t m_capacity;
  size_t m_length;
  char m_data[];
} lean_string_object;

typedef struct {
  int32_t state;
  int32_t lock;
} lean_once_cell_t;

#define LEAN_MAX_CTOR_TAG 243
#define LEAN_CLOSURE_TAG  245
#define LEAN_ARRAY_TAG    246
#define LEAN_SARRAY_TAG   248
#define LEAN_STRING_TAG   249

static inline int is_scalar(const lean_object *o) {
  return (((uintptr_t)o) & 1u) != 0 || o == NULL;
}

/* Simple 2 MiB static bump heap in .bss with exact live allocation tracking */
#define HEAP_BYTES (2u * 1024u * 1024u)
static uint8_t rt_heap[HEAP_BYTES] __attribute__((aligned(16)));
static size_t rt_heap_pos = 0;
static uint64_t rt_live_allocs = 0;
static uint64_t rt_total_allocs = 0;
static uint64_t rt_total_frees = 0;

uint64_t lean_rt_live_allocs(void) { return rt_live_allocs; }
uint64_t lean_rt_total_allocs(void) { return rt_total_allocs; }
uint64_t lean_rt_total_frees(void) { return rt_total_frees; }

static void rt_trap(void) {
#if defined(__aarch64__)
  static uint64_t args[2] = { 0x20026ULL, 99ULL };
  register uint64_t x0 __asm__("x0") = 0x18ULL;
  register uint64_t x1 __asm__("x1") = (uint64_t)(uintptr_t)args;
  __asm__ volatile ("hlt #0xf000" : : "r"(x0), "r"(x1) : "memory");
  for (;;) { __asm__ volatile ("wfi"); }
#else
  /* Exit QEMU immediately with non-zero failure status (rc = 99) */
  uint32_t val = 99 + 16;
  __asm__ volatile ("outl %0, %1" : : "a"(val), "Nd"((uint16_t)0xf4));
  for (;;) { __asm__ volatile ("hlt"); }
#endif
}

static void rt_bzero(void *dst, size_t n) {
  uint8_t *p = (uint8_t *)dst;
  for (size_t i = 0; i < n; i++) p[i] = 0;
}

static void rt_memcpy(void *dst, const void *src, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  const uint8_t *s = (const uint8_t *)src;
  for (size_t i = 0; i < n; i++) d[i] = s[i];
}

void *lean_alloc_object(size_t sz) {
  size_t aligned = ((sz < 16 ? 16 : sz) + 15u) & ~(size_t)15u;
  if (rt_heap_pos + aligned > HEAP_BYTES) rt_trap();
  void *p = &rt_heap[rt_heap_pos];
  rt_heap_pos += aligned;
  rt_bzero(p, aligned);
  rt_live_allocs++;
  rt_total_allocs++;
  return p;
}

void lean_free_object(lean_object *o) {
  (void)o;
  if (rt_live_allocs > 0) rt_live_allocs--;
  rt_total_frees++;
}

static void rt_inc(lean_object *o) {
  if (is_scalar(o)) return;
  if (o->m_rc > 0) o->m_rc++;
}

void lean_dec_ref_cold(lean_object *o) {
  if (is_scalar(o)) return;
  if (o->m_rc == 0) return; /* persistent / stack-local */
  if (o->m_rc > 1) {
    o->m_rc--;
    return;
  }
  uint8_t tag = o->m_tag;
  if (tag <= LEAN_MAX_CTOR_TAG) {
    lean_ctor_object *c = (lean_ctor_object *)o;
    uint8_t n = o->m_other;
    for (uint8_t i = 0; i < n; i++) lean_dec_ref_cold(c->m_objs[i]);
  } else if (tag == LEAN_CLOSURE_TAG) {
    lean_closure_object *c = (lean_closure_object *)o;
    for (uint16_t i = 0; i < c->m_num_fixed; i++) lean_dec_ref_cold(c->m_objs[i]);
  } else if (tag == LEAN_ARRAY_TAG) {
    lean_array_object *a = (lean_array_object *)o;
    for (size_t i = 0; i < a->m_size; i++) lean_dec_ref_cold(a->m_data[i]);
  }
  lean_free_object(o);
}

void lean_rt_dec(lean_object *o) {
  lean_dec_ref_cold(o);
}

void lean_mark_persistent(lean_object *o) {
  if (is_scalar(o)) return;
  if (o->m_rc == 0) return;
  o->m_rc = 0;
  if (rt_live_allocs > 0) rt_live_allocs--;
  uint8_t tag = o->m_tag;
  if (tag <= LEAN_MAX_CTOR_TAG) {
    lean_ctor_object *c = (lean_ctor_object *)o;
    for (uint8_t i = 0; i < o->m_other; i++) lean_mark_persistent(c->m_objs[i]);
  } else if (tag == LEAN_CLOSURE_TAG) {
    lean_closure_object *c = (lean_closure_object *)o;
    for (uint16_t i = 0; i < c->m_num_fixed; i++) lean_mark_persistent(c->m_objs[i]);
  } else if (tag == LEAN_ARRAY_TAG) {
    lean_array_object *a = (lean_array_object *)o;
    for (size_t i = 0; i < a->m_size; i++) lean_mark_persistent(a->m_data[i]);
  }
}

/* Closure application (`lean_apply_1..4` + exact/partial/over-application) */
typedef lean_object *(*fn1_t)(lean_object *);
typedef lean_object *(*fn2_t)(lean_object *, lean_object *);
typedef lean_object *(*fn3_t)(lean_object *, lean_object *, lean_object *);
typedef lean_object *(*fn4_t)(lean_object *, lean_object *, lean_object *, lean_object *);
typedef lean_object *(*fn5_t)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
typedef lean_object *(*fn6_t)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);

static lean_object *rt_call_exact(void *fn, size_t n, lean_object **args) {
  switch (n) {
    case 1: return ((fn1_t)fn)(args[0]);
    case 2: return ((fn2_t)fn)(args[0], args[1]);
    case 3: return ((fn3_t)fn)(args[0], args[1], args[2]);
    case 4: return ((fn4_t)fn)(args[0], args[1], args[2], args[3]);
    case 5: return ((fn5_t)fn)(args[0], args[1], args[2], args[3], args[4]);
    case 6: return ((fn6_t)fn)(args[0], args[1], args[2], args[3], args[4], args[5]);
    default: rt_trap(); return NULL;
  }
}

static lean_object *rt_apply_n(lean_object *f, size_t k, lean_object **extra) {
  lean_closure_object *c = (lean_closure_object *)f;
  void *fn = c->m_fun;
  uint16_t arity = c->m_arity;
  uint16_t nfixed = c->m_num_fixed;
  size_t total = (size_t)nfixed + k;
  lean_object *all[16];
  if (total > 16) rt_trap();
  for (uint16_t i = 0; i < nfixed; i++) {
    lean_object *fx = c->m_objs[i];
    rt_inc(fx);
    all[i] = fx;
  }
  for (size_t i = 0; i < k; i++) all[nfixed + i] = extra[i];
  lean_dec_ref_cold(f);
  if (total == arity) {
    return rt_call_exact(fn, arity, all);
  } else if (total < arity) {
    lean_closure_object *nc = (lean_closure_object *)lean_alloc_object(sizeof(lean_closure_object) + 8 * total);
    nc->m_header.m_rc = 1;
    nc->m_header.m_other = 0;
    nc->m_header.m_tag = LEAN_CLOSURE_TAG;
    nc->m_fun = fn;
    nc->m_arity = arity;
    nc->m_num_fixed = (uint16_t)total;
    for (size_t i = 0; i < total; i++) nc->m_objs[i] = all[i];
    return (lean_object *)nc;
  } else {
    lean_object *res = rt_call_exact(fn, arity, all);
    return rt_apply_n(res, total - arity, &all[arity]);
  }
}

lean_object *lean_apply_1(lean_object *f, lean_object *a1) {
  lean_object *xs[1] = {a1};
  return rt_apply_n(f, 1, xs);
}
lean_object *lean_apply_2(lean_object *f, lean_object *a1, lean_object *a2) {
  lean_object *xs[2] = {a1, a2};
  return rt_apply_n(f, 2, xs);
}
lean_object *lean_apply_3(lean_object *f, lean_object *a1, lean_object *a2, lean_object *a3) {
  lean_object *xs[3] = {a1, a2, a3};
  return rt_apply_n(f, 3, xs);
}
lean_object *lean_apply_4(lean_object *f, lean_object *a1, lean_object *a2, lean_object *a3, lean_object *a4) {
  lean_object *xs[4] = {a1, a2, a3, a4};
  return rt_apply_n(f, 4, xs);
}

/* Arrays & ByteArrays */
lean_object *lean_array_push(lean_object *o, lean_object *v) {
  lean_array_object *a = (lean_array_object *)o;
  size_t sz = a->m_size;
  size_t cap = a->m_capacity;
  if (o->m_rc == 1 && sz < cap) {
    a->m_data[sz] = v;
    a->m_size = sz + 1;
    return o;
  }
  size_t ncap = cap * 2;
  if (ncap < sz + 4) ncap = sz + 4;
  lean_array_object *na = (lean_array_object *)lean_alloc_object(sizeof(lean_array_object) + 8 * ncap);
  na->m_header.m_rc = 1;
  na->m_header.m_other = 0;
  na->m_header.m_tag = LEAN_ARRAY_TAG;
  na->m_size = sz + 1;
  na->m_capacity = ncap;
  for (size_t i = 0; i < sz; i++) {
    lean_object *e = a->m_data[i];
    if (o->m_rc != 1) rt_inc(e);
    na->m_data[i] = e;
  }
  na->m_data[sz] = v;
  if (o->m_rc == 1) lean_free_object(o);
  else lean_dec_ref_cold(o);
  return (lean_object *)na;
}

lean_object *lean_copy_expand_array_nonlinear(lean_object *o, bool expand) {
  lean_array_object *a = (lean_array_object *)o;
  size_t sz = a->m_size;
  size_t cap = a->m_capacity;
  size_t ncap = expand ? (cap * 2 > sz + 4 ? cap * 2 : sz + 4) : (cap > sz ? cap : sz);
  lean_array_object *na = (lean_array_object *)lean_alloc_object(sizeof(lean_array_object) + 8 * ncap);
  na->m_header.m_rc = 1;
  na->m_header.m_other = 0;
  na->m_header.m_tag = LEAN_ARRAY_TAG;
  na->m_size = sz;
  na->m_capacity = ncap;
  for (size_t i = 0; i < sz; i++) {
    lean_object *e = a->m_data[i];
    rt_inc(e);
    na->m_data[i] = e;
  }
  lean_dec_ref_cold(o);
  return (lean_object *)na;
}

lean_object *lean_byte_array_push(lean_object *o, uint8_t b) {
  lean_sarray_object *a = (lean_sarray_object *)o;
  size_t sz = a->m_size;
  size_t cap = a->m_capacity;
  if (o->m_rc == 1 && sz < cap) {
    a->m_data[sz] = b;
    a->m_size = sz + 1;
    return o;
  }
  size_t ncap = cap * 2;
  if (ncap < sz + 8) ncap = sz + 8;
  lean_sarray_object *na = (lean_sarray_object *)lean_alloc_object(sizeof(lean_sarray_object) + ncap);
  na->m_header.m_rc = 1;
  na->m_header.m_other = 1;
  na->m_header.m_tag = LEAN_SARRAY_TAG;
  na->m_size = sz + 1;
  na->m_capacity = ncap;
  rt_memcpy(na->m_data, a->m_data, sz);
  na->m_data[sz] = b;
  lean_dec_ref_cold(o);
  return (lean_object *)na;
}

/* Strings */
lean_object *lean_mk_string_unchecked(const char *s, size_t sz, size_t len) {
  lean_string_object *o = (lean_string_object *)lean_alloc_object(sizeof(lean_string_object) + sz + 1);
  o->m_header.m_rc = 1;
  o->m_header.m_other = 0;
  o->m_header.m_tag = LEAN_STRING_TAG;
  o->m_size = sz + 1;
  o->m_capacity = sz + 1;
  o->m_length = len;
  rt_memcpy(o->m_data, s, sz);
  o->m_data[sz] = '\0';
  return (lean_object *)o;
}

lean_object *lean_string_append(lean_object *o1, const lean_object *o2) {
  const lean_string_object *s1 = (const lean_string_object *)o1;
  const lean_string_object *s2 = (const lean_string_object *)o2;
  size_t n1 = s1->m_size - 1;
  size_t n2 = s2->m_size - 1;
  size_t n = n1 + n2;
  lean_string_object *r = (lean_string_object *)lean_alloc_object(sizeof(lean_string_object) + n + 1);
  r->m_header.m_rc = 1;
  r->m_header.m_other = 0;
  r->m_header.m_tag = LEAN_STRING_TAG;
  r->m_size = n + 1;
  r->m_capacity = n + 1;
  r->m_length = s1->m_length + s2->m_length;
  rt_memcpy(r->m_data, s1->m_data, n1);
  rt_memcpy(r->m_data + n1, s2->m_data, n2);
  r->m_data[n] = '\0';
  lean_dec_ref_cold(o1);
  return (lean_object *)r;
}

lean_object *lean_string_push(lean_object *o, uint32_t c);
lean_object *lean_string_push_cold(lean_object *o, uint32_t c) {
    return lean_string_push(o, c);
}

lean_object *lean_string_push(lean_object *o, uint32_t c) {
  const lean_string_object *s = (const lean_string_object *)o;
  size_t n = s->m_size - 1;
  /* ASCII fast path + UTF-8 encoding */
  char buf[4];
  size_t clen = 0;
  if (c < 0x80u) {
    buf[0] = (char)c; clen = 1;
  } else if (c < 0x800u) {
    buf[0] = (char)(0xC0u | (c >> 6));
    buf[1] = (char)(0x80u | (c & 0x3Fu));
    clen = 2;
  } else if (c < 0x10000u) {
    buf[0] = (char)(0xE0u | (c >> 12));
    buf[1] = (char)(0x80u | ((c >> 6) & 0x3Fu));
    buf[2] = (char)(0x80u | (c & 0x3Fu));
    clen = 3;
  } else {
    buf[0] = (char)(0xF0u | (c >> 18));
    buf[1] = (char)(0x80u | ((c >> 12) & 0x3Fu));
    buf[2] = (char)(0x80u | ((c >> 6) & 0x3Fu));
    buf[3] = (char)(0x80u | (c & 0x3Fu));
    clen = 4;
  }
  lean_string_object *r = (lean_string_object *)lean_alloc_object(sizeof(lean_string_object) + n + clen + 1);
  r->m_header.m_rc = 1;
  r->m_header.m_other = 0;
  r->m_header.m_tag = LEAN_STRING_TAG;
  r->m_size = n + clen + 1;
  r->m_capacity = n + clen + 1;
  r->m_length = s->m_length + 1;
  rt_memcpy(r->m_data, s->m_data, n);
  rt_memcpy(r->m_data + n, buf, clen);
  r->m_data[n + clen] = '\0';
  lean_dec_ref_cold(o);
  return (lean_object *)r;
}

bool lean_string_eq_cold(const lean_object *o1, const lean_object *o2) {
  const lean_string_object *s1 = (const lean_string_object *)o1;
  const lean_string_object *s2 = (const lean_string_object *)o2;
  if (s1->m_size != s2->m_size) return false;
  for (size_t i = 0; i < s1->m_size; i++) {
    if (s1->m_data[i] != s2->m_data[i]) return false;
  }
  return true;
}

void lean_initialize_runtime_module(void) {}
void lean_initialize(void) {}
lean_object *initialize_Init(uint8_t builtin) {
  (void)builtin;
  lean_object *r = lean_alloc_object(16);
  r->m_rc = 1;
  r->m_other = 1;
  r->m_tag = 0;
  ((lean_ctor_object *)r)->m_objs[0] = (lean_object *)1;
  return r;
}

/* Closed-term once-cells */
lean_object *lean_obj_once_cold(lean_object **loc, lean_once_cell_t *tok, lean_object *(*init)(void)) {
  if (tok->state == 1) return *loc;
  lean_object *v = init();
  lean_mark_persistent(v);
  *loc = v;
  tok->state = 1;
  return v;
}

uint64_t lean_uint64_once_cold(uint64_t *loc, lean_once_cell_t *tok, uint64_t (*init)(void)) {
  if (tok->state == 1) return *loc;
  uint64_t v = init();
  *loc = v;
  tok->state = 1;
  return v;
}

/* Big-Nat slow-path traps (only reachable if values exceed 63-bit tagged Nats) */
lean_object *lean_big_uint64_to_nat(uint64_t n) { (void)n; rt_trap(); return NULL; }
lean_object *lean_big_usize_to_nat(size_t n) { (void)n; rt_trap(); return NULL; }
uint64_t lean_uint64_of_big_nat(const lean_object *a) { (void)a; rt_trap(); return 0; }
uint8_t lean_uint8_of_big_nat(const lean_object *a) { (void)a; rt_trap(); return 0; }
lean_object *lean_nat_big_add(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_big_sub(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_big_mul(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_overflow_mul(size_t a, size_t b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_big_div(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_big_mod(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
bool lean_nat_big_eq(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return false; }
bool lean_nat_big_lt(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return false; }
bool lean_nat_big_le(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return false; }
lean_object *lean_nat_big_land(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_big_lor(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
lean_object *lean_nat_big_xor(lean_object *a, lean_object *b) { (void)a; (void)b; rt_trap(); return NULL; }
