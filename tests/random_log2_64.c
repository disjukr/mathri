/* The inputs and the special results of binary64 log2, and with -DMATHRI_TEST_LOG log (`Log2Spec64 f p`,
 * `LogSpec64 f p`): NaN below zero, -inf at +-0, +inf at +inf.
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_log2_64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

#ifdef MATHRI_TEST_LOG
#define MPFR_F mpfr_log
#else
#define MPFR_F mpfr_log2
#endif

#define HARD_POSITIVE
#define SEED 0x6c6f673200u

enum { C_BITS, C_POS, C_ONE, C_NEAR1, C_SUB, C_GRID, C_POW2, C_FIXED, NCLASS };
static const char *names[NCLASS] = {"any word", "any positive word", "[1/2, 2]", "1 + [-2^-20, 2^-20]",
                                    "subnormal", "near 1 + k/128, scaled", "near powers of two",
                                    "fixed cases"};

/* The ends of the domain and of its branches, both sides. */
static const uint64_t fixed[] = {
    0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x0000000000000002,
    0x000fffffffffffff, 0x0010000000000000, 0x0010000000000001, 0x7fefffffffffffff,
    0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000,
    0xbff0000000000000, 0x8000000000000001, 0xffefffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, /* 1 */
    0x4000000000000000, 0x3fe0000000000000, 0x3fe6a09e667f3bcc, 0x3fe6a09e667f3bcd, /* 2, 1/2, sqrt 1/2 */
    0x3ff6a09e667f3bcc, 0x3ff6a09e667f3bcd, 0x3ff6a09e667f3bce,
    0x4024000000000000, 0x408f400000000000, 0x3fb999999999999a,                     /* 10, 1000, 0.1 */
};

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { return c == C_FIXED ? sizeof fixed / sizeof fixed[0] : 0; }

static double input(int cls, uint64_t *st, uint64_t it) {
  double xd;
  switch (cls) {
  case C_BITS: xd = of_bits(next(st)); break;
  case C_POS: xd = of_bits(next(st) & 0x7fefffffffffffffu); break;
  case C_ONE: xd = unif_in(st, 0.5, 2); break;
  case C_NEAR1: xd = 1 + unif_in(st, -0x1p-20, 0x1p-20); break;
  case C_SUB: xd = of_bits(next(st) & 0x000fffffffffffffu); break;
  case C_GRID: {
    /* 1 + k/128 moved by up to 8 ulps, times 2^e: the branch points of the reduction */
    int64_t k = (int64_t)(next(st) % 129), d = (int64_t)(next(st) % 17) - 8;
    int e = (int)(next(st) % 2046) - 1022;
    xd = ldexp(of_bits(bits(1 + (double)k / 128) + (uint64_t)d), e);
    break;
  }
  case C_POW2: {
    /* 2^k, k in [-1074, 1023], moved by up to 2 ulps: the exact results of log2 */
    int k = (int)(next(st) % 2098) - 1074;
    int64_t d = (int64_t)(next(st) % 5) - 2;
    xd = of_bits(bits(ldexp(1, k)) + (uint64_t)d);
    break;
  }
  default: xd = of_bits(fixed[it]); break;
  }
  return xd;
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

static int special(const arg_t *a, U *w) {
  if (isnan(a->x)) { *w = bits(NAN); return S_WORD; }
  if (a->x < 0) { *w = bits(NAN); return S_WORD; }
  if (a->x == 0) { *w = INFW | SIGNW; return S_WORD; }
  if (isinf(a->x)) { *w = INFW; return S_WORD; }
  return S_NONE;
}

#include "onepass_run.h"
