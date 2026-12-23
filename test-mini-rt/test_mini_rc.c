// SPDX-License-Identifier: AGPL-3.0-or-later
// Reference-count, COW, and panic unit tests for lean-silicon's native `emit-mini-rt` object.
// Links ONLY against the `emit-mini-rt --small-nat` object plus the minimal hosted platform hooks
// below (`rt_malloc`, `rt_free`, `rt_stop`, `rt_utf8_strict`) — zero C fallbacks for the tested
// Lean runtime functions.
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

typedef struct { int32_t rc; uint16_t cs_sz; uint8_t other, tag; } O;
typedef struct { O h; O *f[]; } Ctor;
typedef struct { O h; void *fun; uint16_t arity, nfixed; O *f[]; } Clo;
typedef struct { O h; size_t size, cap; O *f[]; } Arr;
typedef struct { O h; size_t size, cap; uint8_t d[]; } SArr;
typedef struct { O h; size_t size, cap, len; char d[]; } Str;
typedef struct { O h; O *value; O *closure; } Thunk;
typedef struct { O h; O *value; } Ref;

// --- Minimal hosted platform hooks required by `emit-mini-rt`
uint64_t rt_live = 0;
uint64_t rt_total = 0;

void rt_stop(const char *s) {
  fprintf(stderr, "stop: %s\n", s);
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

// --- Symbols emitted natively by `lean-silicon emit-mini-rt`
extern O *lean_alloc_object(size_t);
extern O *lean_alloc_sarray(unsigned, size_t, size_t);
extern void lean_dec_ref_cold(O *);
extern O *lean_byte_array_push(O *, uint8_t);
extern O *lean_byte_array_copy_slice(O *, O *, O *, O *, O *, uint8_t);
extern O *lean_mk_string_unchecked(const char *, size_t, size_t);
extern uint8_t lean_string_eq_cold(O *, O *);
extern uint8_t lean_sarray_eq_cold(O *, O *);
extern O *lean_string_to_utf8(O *);
extern O *lean_string_mk(O *);
extern O *lean_string_append(O *, O *);
extern void lean_internal_panic_unreachable(void);
extern void lean_internal_panic_overflow(void);
extern void lean_internal_panic_out_of_memory(void);
extern void lean_scrub_stack(size_t bytes);

#define BOX(n) ((O *)(uintptr_t)(((size_t)(n) << 1) | 1))

#define CHECK(cond, msg) do { \
  if (!(cond)) { \
    fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, msg); \
    exit(1); \
  } \
} while (0)

static O *mk_ctor1(uint8_t tag, O *child) {
  Ctor *c = (Ctor *)lean_alloc_object(sizeof(Ctor) + sizeof(O *));
  c->h.rc = 1; c->h.cs_sz = 0; c->h.other = 1; c->h.tag = tag;
  c->f[0] = child;
  return &c->h;
}

static O *mk_cons(uint32_t ch, O *tail) {
  Ctor *c = (Ctor *)lean_alloc_object(sizeof(Ctor) + 2 * sizeof(O *));
  c->h.rc = 1; c->h.cs_sz = 0; c->h.other = 2; c->h.tag = 1;
  c->f[0] = BOX(ch);
  c->f[1] = tail;
  return &c->h;
}

static O *mk_clo1(O *captured) {
  Clo *c = (Clo *)lean_alloc_object(sizeof(Clo) + sizeof(O *));
  c->h.rc = 1; c->h.cs_sz = 0; c->h.other = 0; c->h.tag = 245;
  c->fun = NULL; c->arity = 2; c->nfixed = 1;
  c->f[0] = captured;
  return &c->h;
}

static O *mk_arr2(O *a, O *b) {
  Arr *r = (Arr *)lean_alloc_object(sizeof(Arr) + 2 * sizeof(O *));
  r->h.rc = 1; r->h.cs_sz = 0; r->h.other = 0; r->h.tag = 246;
  r->size = 2; r->cap = 2;
  r->f[0] = a; r->f[1] = b;
  return &r->h;
}

static O *mk_thunk(O *val, O *clos) {
  Thunk *t = (Thunk *)lean_alloc_object(sizeof(Thunk));
  t->h.rc = 1; t->h.cs_sz = 0; t->h.other = 0; t->h.tag = 251;
  t->value = val;
  t->closure = clos;
  return &t->h;
}

static O *mk_ref(O *val) {
  Ref *r = (Ref *)lean_alloc_object(sizeof(Ref));
  r->h.rc = 1; r->h.cs_sz = 0; r->h.other = 0; r->h.tag = 253;
  r->value = val;
  return &r->h;
}

static O *mk_bytes(const uint8_t *data, size_t size, size_t cap) {
  SArr *a = (SArr *)lean_alloc_sarray(1, size, cap);
  for (size_t i = 0; i < size; i++) a->d[i] = data[i];
  return &a->h;
}

static void test_dec_ref_cold(void) {
  // Scalar and persistent objects are untouched.
  lean_dec_ref_cold(BOX(42));
  CHECK(rt_live == 0, "scalar dec changed rt_live");

  O *pers = mk_ctor1(0, BOX(7));
  pers->rc = 0;
  uint64_t live_pers = rt_live;
  lean_dec_ref_cold(pers);
  CHECK(rt_live == live_pers, "persistent dec freed object");
  pers->rc = 1;
  lean_dec_ref_cold(pers);
  CHECK(rt_live == 0, "restored persistent object leaked");

  // Mixed ctor -> closure -> array -> shared leaf graph.
  O *leaf = lean_mk_string_unchecked("leaf", 4, 4);
  leaf->rc = 2;
  O *arr = mk_arr2(leaf, mk_ctor1(0, BOX(1)));
  O *clo = mk_clo1(arr);
  O *root = mk_ctor1(0, clo);
  root->rc = 2;
  lean_dec_ref_cold(root);
  CHECK(root->rc == 1 && leaf->rc == 2, "shared root dec did not decrement properly");
  lean_dec_ref_cold(root);
  CHECK(rt_live == 1 && leaf->rc == 1, "shared leaf not preserved with rc == 1");
  lean_dec_ref_cold(leaf);
  CHECK(rt_live == 0, "leaf leaked");

  // Thunk (tag 251) and Ref (tag 253) child dropping, including NULL thunk slots.
  O *tv = lean_mk_string_unchecked("tval", 4, 4);
  O *tc = mk_clo1(lean_mk_string_unchecked("tcap", 4, 4));
  O *th1 = mk_thunk(tv, tc);
  O *th2 = mk_thunk(NULL, mk_clo1(BOX(9)));
  O *rf = mk_ref(mk_ctor1(0, th1));
  lean_dec_ref_cold(rf);
  lean_dec_ref_cold(th2);
  CHECK(rt_live == 0, "Thunk/Ref drop leaked");

  // Deep chain (50,000 nodes) verifies iterative drop with no stack overflow.
  O *chain = BOX(0);
  for (int i = 0; i < 50000; i++) chain = mk_ctor1(0, chain);
  CHECK(rt_live == 50000, "chain allocation count mismatch");
  lean_dec_ref_cold(chain);
  CHECK(rt_live == 0, "deep chain leaked");
}

static void test_byte_array_push(void) {
  const uint8_t init[2] = { 10, 20 };
  O *a = mk_bytes(init, 2, 4);
  O *b = lean_byte_array_push(a, 30);
  CHECK(b == a, "exclusive push with spare capacity reallocated");
  CHECK(((SArr *)b)->size == 3 && ((SArr *)b)->d[2] == 30, "exclusive push content wrong");

  O *c = lean_byte_array_push(b, 40);
  O *d = lean_byte_array_push(c, 50);
  CHECK(d != c, "exclusive push at full capacity did not grow");
  CHECK(((SArr *)d)->size == 5 && ((SArr *)d)->d[4] == 50, "grown push content wrong");

  d->rc = 2;
  O *e = lean_byte_array_push(d, 99);
  CHECK(e != d, "shared push mutated in place");
  CHECK(d->rc == 1 && ((SArr *)d)->size == 5 && ((SArr *)d)->d[0] == 10, "shared original corrupted");
  CHECK(((SArr *)e)->size == 6 && ((SArr *)e)->d[5] == 99, "shared copy wrong");
  CHECK(lean_sarray_eq_cold(d, d) == 1 && lean_sarray_eq_cold(d, e) == 0, "sarray_eq_cold wrong");
  lean_dec_ref_cold(d);
  lean_dec_ref_cold(e);
  CHECK(rt_live == 0, "byte_array_push leaked");
}

static void test_byte_array_copy_slice(void) {
  const uint8_t src_data[5] = { 1, 2, 3, 4, 5 };
  const uint8_t dst_data[3] = { 9, 9, 9 };
  O *src = mk_bytes(src_data, 5, 5);
  O *dst = mk_bytes(dst_data, 3, 8);

  O *r1 = lean_byte_array_copy_slice(src, BOX(1), dst, BOX(2), BOX(3), 0);
  CHECK(r1 == dst, "exclusive copy_slice with capacity reallocated");
  CHECK(src->rc == 1, "borrowed src rc changed");
  CHECK(((SArr *)r1)->size == 5, "copy_slice size wrong");
  const uint8_t exp1[5] = { 9, 9, 2, 3, 4 };
  CHECK(memcmp(((SArr *)r1)->d, exp1, 5) == 0, "exclusive copy_slice bytes wrong");

  r1->rc = 2;
  O *r2 = lean_byte_array_copy_slice(src, BOX(2), r1, BOX(99), BOX(99), 0);
  CHECK(r2 != r1, "shared copy_slice mutated in place");
  CHECK(r1->rc == 1 && ((SArr *)r1)->size == 5, "shared dst rc/size corrupted");
  CHECK(((SArr *)r2)->size == 8, "clamped copy_slice size wrong");
  const uint8_t exp2[8] = { 9, 9, 2, 3, 4, 3, 4, 5 };
  CHECK(memcmp(((SArr *)r2)->d, exp2, 8) == 0, "shared copy_slice bytes wrong");

  O *r3 = lean_byte_array_copy_slice(src, BOX(5), r2, BOX(0), BOX(2), 0);
  CHECK(r3 == r2 && ((SArr *)r3)->size == 8, "oob copy_slice changed dst");

  O *r4 = lean_byte_array_copy_slice(src, BOX(0), r3, BOX(0), BOX(0), 0);
  CHECK(r4 == r3 && ((SArr *)r4)->size == 8, "zero-len copy_slice changed dst");

  // Self-copy with growth reallocation (src == dst, rc == 1, cap == size): must not UAF src.
  const uint8_t self_init[4] = { 1, 2, 3, 4 };
  O *self1 = mk_bytes(self_init, 4, 4);
  O *self2 = lean_byte_array_copy_slice(self1, BOX(1), self1, BOX(4), BOX(3), 0);
  CHECK(self2 != self1 && ((SArr *)self2)->size == 7, "self copy_slice growth size wrong");
  const uint8_t exp_self2[7] = { 1, 2, 3, 4, 2, 3, 4 };
  CHECK(memcmp(((SArr *)self2)->d, exp_self2, 7) == 0, "self copy_slice growth bytes wrong");

  // Self-copy overlapping in place (dn > so).
  O *self3 = lean_byte_array_copy_slice(self2, BOX(0), self2, BOX(2), BOX(4), 0);
  CHECK(self3 == self2 && ((SArr *)self3)->size == 7, "self overlap copy_slice reallocated");
  const uint8_t exp_self3[7] = { 1, 2, 1, 2, 3, 4, 4 };
  CHECK(memcmp(((SArr *)self3)->d, exp_self3, 7) == 0, "self overlap copy_slice bytes wrong");

  lean_dec_ref_cold(self3);
  lean_dec_ref_cold(r1);
  lean_dec_ref_cold(r4);
  lean_dec_ref_cold(src);
  CHECK(rt_live == 0, "byte_array_copy_slice leaked");
}

static void test_string_to_utf8(void) {
  O *s1 = lean_mk_string_unchecked("h\xc3\xa9", 3, 2);
  O *b1 = lean_string_to_utf8(s1);
  const uint8_t exp[3] = { 'h', 0xc3, 0xa9 };
  CHECK(((SArr *)b1)->size == 3 && memcmp(((SArr *)b1)->d, exp, 3) == 0, "exclusive to_utf8 wrong");
  lean_dec_ref_cold(b1);
  CHECK(rt_live == 0, "exclusive to_utf8 leaked");

  O *s2 = lean_mk_string_unchecked("", 0, 0);
  s2->rc = 2;
  O *b2 = lean_string_to_utf8(s2);
  CHECK(s2->rc == 1 && ((SArr *)b2)->size == 0, "shared empty to_utf8 wrong");
  lean_dec_ref_cold(b2);
  lean_dec_ref_cold(s2);
  CHECK(rt_live == 0, "shared to_utf8 leaked");
}

static void test_string_mk(void) {
  O *e = lean_string_mk(BOX(0));
  CHECK(((Str *)e)->size == 1 && ((Str *)e)->len == 0 && ((Str *)e)->d[0] == 0, "empty string_mk wrong");
  lean_dec_ref_cold(e);
  CHECK(rt_live == 0, "empty string_mk leaked");

  // 1-, 2-, 3-, and 4-byte UTF-8 codepoints: 'A', U+00E9, U+20AC, U+1D11E.
  O *tail = mk_cons(0x1D11E, BOX(0));
  tail->rc = 2;
  O *list = mk_cons('A', mk_cons(0x00E9, mk_cons(0x20AC, tail)));
  O *s = lean_string_mk(list);
  const char exp[] = { 'A', (char)0xc3, (char)0xa9, (char)0xe2, (char)0x82, (char)0xac,
                       (char)0xf0, (char)0x9d, (char)0x84, (char)0x9e, 0 };
  CHECK(((Str *)s)->len == 4 && ((Str *)s)->size == sizeof(exp), "utf8 string_mk lengths wrong");
  CHECK(memcmp(((Str *)s)->d, exp, sizeof(exp)) == 0, "utf8 string_mk bytes wrong");
  CHECK(tail->rc == 1, "shared tail rc not decremented");
  lean_dec_ref_cold(s);
  lean_dec_ref_cold(tail);
  CHECK(rt_live == 0, "string_mk leaked");
}

static void test_string_append(void) {
  O *a = lean_mk_string_unchecked("ab", 2, 2);
  O *b = lean_mk_string_unchecked("cde", 3, 3);
  O *c = lean_string_append(a, b);
  CHECK(b->rc == 1, "borrowed append rhs rc changed");
  CHECK(((Str *)c)->size == 6 && ((Str *)c)->len == 5 && strcmp(((Str *)c)->d, "abcde") == 0,
        "grown string_append wrong");

  O *d = lean_string_append(c, b);
  CHECK(d == c, "exclusive string_append with spare capacity reallocated");
  CHECK(((Str *)d)->size == 9 && ((Str *)d)->len == 8 && strcmp(((Str *)d)->d, "abcdecde") == 0,
        "in-place string_append wrong");

  d->rc = 2;
  O *e = lean_string_append(d, b);
  CHECK(e != d, "shared string_append mutated in place");
  CHECK(d->rc == 1 && strcmp(((Str *)d)->d, "abcdecde") == 0, "shared append original corrupted");
  CHECK(strcmp(((Str *)e)->d, "abcdecdecde") == 0 && ((Str *)e)->len == 11, "shared append result wrong");
  CHECK(lean_string_eq_cold(d, d) == 1 && lean_string_eq_cold(d, e) == 0, "string_eq_cold wrong");

  O *empty = lean_mk_string_unchecked("", 0, 0);
  O *f = lean_string_append(e, empty);
  CHECK(f == e && strcmp(((Str *)f)->d, "abcdecdecde") == 0 && ((Str *)f)->len == 11, "empty append wrong");

  // Self-append: reallocating and in-place (must preserve NUL terminator).
  O *self_a = lean_mk_string_unchecked("hi", 2, 2);
  O *self_b = lean_string_append(self_a, self_a);
  CHECK(((Str *)self_b)->size == 5 && ((Str *)self_b)->len == 4 &&
        strcmp(((Str *)self_b)->d, "hihi") == 0 && ((Str *)self_b)->d[4] == 0,
        "reallocating self string_append wrong");
  O *self_c = lean_string_append(self_b, self_b);
  CHECK(self_c == self_b && ((Str *)self_c)->size == 9 && ((Str *)self_c)->len == 8 &&
        strcmp(((Str *)self_c)->d, "hihihihi") == 0 && ((Str *)self_c)->d[8] == 0,
        "in-place self string_append corrupted NUL or bytes");

  lean_dec_ref_cold(self_c);
  lean_dec_ref_cold(d);
  lean_dec_ref_cold(f);
  lean_dec_ref_cold(b);
  lean_dec_ref_cold(empty);
  CHECK(rt_live == 0, "string_append leaked");
}

static void expect_panic(void (*fn)(void), const char *expected_stderr, const char *label) {
  int pfd[2];
  CHECK(pipe(pfd) == 0, "pipe failed");
  pid_t pid = fork();
  CHECK(pid >= 0, "fork failed");
  if (pid == 0) {
    close(pfd[0]);
    dup2(pfd[1], STDERR_FILENO);
    close(pfd[1]);
    fn();
    _exit(99);
  }
  close(pfd[1]);
  char buf[128];
  ssize_t n = read(pfd[0], buf, sizeof(buf) - 1);
  close(pfd[0]);
  buf[n > 0 ? n : 0] = 0;
  int status = 0;
  CHECK(waitpid(pid, &status, 0) == pid, "waitpid failed");
  CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 3, label);
  CHECK(strcmp(buf, expected_stderr) == 0, label);
}

static void test_panics(void) {
  expect_panic(lean_internal_panic_unreachable, "stop: unreachable\n", "panic_unreachable");
  expect_panic(lean_internal_panic_overflow, "stop: overflow\n", "panic_overflow");
  expect_panic(lean_internal_panic_out_of_memory, "stop: out of memory\n", "panic_oom");
}

static void test_scrub_stack(void) {
  volatile uint64_t canary_lo = 0x5A5A5A5A5A5A5A5AULL;
  volatile uint64_t canary_hi = 0xA5A5A5A5A5A5A5A5ULL;
  lean_scrub_stack(0);
  lean_scrub_stack(64);
  lean_scrub_stack(1024);
  lean_scrub_stack(4096);
  lean_scrub_stack(UINT64_MAX);
  CHECK(canary_lo == 0x5A5A5A5A5A5A5A5AULL, "lean_scrub_stack clobbered caller canary_lo");
  CHECK(canary_hi == 0xA5A5A5A5A5A5A5A5ULL, "lean_scrub_stack clobbered caller canary_hi");
}

int main(void) {
  test_dec_ref_cold();
  test_byte_array_push();
  test_byte_array_copy_slice();
  test_string_to_utf8();
  test_string_mk();
  test_string_append();
  test_panics();
  test_scrub_stack();
  CHECK(rt_live == 0, "leaked objects remain at exit");
  printf("test_mini_rc: 8 groups passed, rt_live=%llu (total_allocs=%llu)\n",
         (unsigned long long)rt_live, (unsigned long long)rt_total);
  return 0;
}
