/* The inputs and the special results of binary64 atan, and with -DMATHRI_TEST_ASIN asin, with
 * -DMATHRI_TEST_ACOS acos (`AtanSpec64 f p` and the like): atan(+-inf) = +-RN(pi/2); asin and acos
 * give NaN outside [-1, 1]; atan and asin give +-0 back as they are, acos(1) = +0.
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_atan64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

#if defined(MATHRI_TEST_ASIN)
#define MPFR_F mpfr_asin
#define ODD 1 /* f(+-0) = +-0 */
#define INV 1 /* inverse of sin or cos: the domain is [-1, 1] */
#define SEED 0x6173696e00u
#elif defined(MATHRI_TEST_ACOS)
#define MPFR_F mpfr_acos
#define ODD 0
#define INV 1
#define SEED 0x61636f7300u
#else
#define MPFR_F mpfr_atan
#define ODD 1
#define INV 0
#define SEED 0x6174616e00u
#endif

/* Some classes mean different things for atan and for asin and acos (INV). */
enum { C_BITS, C_DOM, C_WIDE, C_NEAR1, C_TINY, C_SUB, C_AROUND, C_GRID, C_FIXED, NCLASS };
static const char *names[NCLASS] = {
    "any word", "any word, |x| <= 1", INV ? "[-1, 1]" : "log-uniform 2^[-30, 60]",
    INV ? "1 - 2^-k u, k <= 53" : "1 + [-2^-20, 2^-20]", "|x| < 2^-20", "subnormal",
    INV ? "around 1/sqrt 2 and 1/2" : "around 2^-27 and 2^54", "near the table points", "fixed cases"};

/* The ends of the domain, the thresholds and the table points, both signs (see main). */
static const uint64_t fixed[] = {
    0x0000000000000000, 0x0000000000000001, 0x0000000000000002, 0x000fffffffffffff, 0x0010000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0x7fffffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, 0x3ff8000000000000, 0x4000000000000000,
    0x3e40000000000000, 0x3e3fffffffffffff, 0x3e40000000000001, /* 2^-27 */
    0x3e50000000000000, 0x3e4fffffffffffff, 0x3e50000000000001, /* 2^-26 */
    0x3c80000000000000, 0x3c7fffffffffffff, 0x3c80000000000001, /* 2^-55 */
    0x4350000000000000, 0x434fffffffffffff, 0x4350000000000001, /* 2^54 */
    0x3fe6a09e667f3bcc, 0x3fe6a09e667f3bcd, 0x3fe6a09e667f3bce, /* 1/sqrt 2 */
    0x3fb0200000000000, 0x3fb01fffffffffff, 0x3fb0200000000001, /* 2^-4 (1 + 1/64) */
    0x3fb0000000000000, 0x3fafffffffffffff, 0x3fb0000000000001, /* 2^-4 */
    0x3fe0000000000000, 0x3fdfffffffffffff, 0x3fe0000000000001, /* 1/2 */
    0x3fb0100000000000, 0x3fb0300000000000, 0x3fd0000000000000,
};
#define NFIXED (sizeof fixed / sizeof fixed[0])

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { return c == C_FIXED ? 2 * NFIXED : 0; }

/* The word of a class, or an input of the class. */
static double input(int cls, uint64_t *st, uint64_t it) {
  uint64_t r;
  double x;
  switch (cls) {
  case C_BITS: return of_bits(next(st));
  case C_DOM:
    r = next(st) & 0x7fffffffffffffffu;
    r %= 0x3ff0000000000001u;
    return of_bits(r | (next(st) & 0x8000000000000000u));
  case C_WIDE:
    x = INV ? unif_in(st, -1, 1) : ldexp(1 + unif_in(st, 0, 1), (int)(next(st) % 91) - 30);
    return !INV && (next(st) & 1) ? -x : x;
  case C_NEAR1:
    if (INV) x = 1 - ldexp(unif_in(st, 0, 1), -(int)(next(st) % 54));
    else x = 1 + unif_in(st, -0x1p-20, 0x1p-20);
    return (next(st) & 1) ? -x : x;
  case C_TINY: {
    x = ldexp(unif_in(st, 1, 2), -20 - (int)(next(st) % 1055)); /* down to the subnormals */
    return (next(st) & 1) ? -x : x;
  }
  case C_SUB: return of_bits(next(st) & 0x800fffffffffffffu);
  case C_AROUND: {
    int64_t d = (int64_t)(next(st) % 2001) - 1000;
    uint64_t w;
    /* asin and acos: the switch of the atan-based programs (1/sqrt 2) and of the square-root one (1/2) */
    if (INV) w = ((next(st) & 1) ? 0x3fe6a09e667f3bcdu : 0x3fe0000000000000u) + (uint64_t)d;
    else w = ((next(st) & 1) ? 0x3e40000000000000u : 0x4350000000000000u) + (uint64_t)d;
    x = of_bits(w);
    return (next(st) & 1) ? -x : x;
  }
  case C_GRID: {
    /* 2^-4 (1 + k/64), the points of the table of the core (k = 0..192 and on to 1), and the boundaries
     * between them (half a step more); moved by up to 300 ulps. For asin and acos, the same on x. */
    uint64_t k = next(st) % 257, h = next(st) & 1, w;
    int64_t d = (int64_t)(next(st) % 601) - 300;
    w = 0x3fb0000000000000u + (k << 46) + (h << 45); /* k = 256: 1 and its boundary */
    x = of_bits(w + (uint64_t)d);
    return (next(st) & 1) ? -x : x;
  }
  default: x = of_bits(fixed[it >> 1]); return (it & 1) ? -x : x;
  }
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

static int special(const arg_t *a, U *w) {
  double x = a->x;
  if (isnan(x) || (INV && !(fabs(x) <= 1))) { *w = bits(NAN); return S_WORD; }
  if (ODD && x == 0) { *w = bits(x); return S_WORD; }
  if (isinf(x)) { *w = 0x3ff921fb54442d18u | (bits(x) & SIGNW); return S_WORD; }
#ifdef MATHRI_TEST_ACOS
  if (x == 1) { *w = 0; return S_WORD; }
#endif
  return S_NONE;
}

#include "onepass_run.h"
