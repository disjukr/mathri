/* The inputs and the special results of binary64 sin, cos (-DMATHRI_TEST_COS) and tan (-DMATHRI_TEST_TAN)
 * (`SinSpec64 f p` and the like): NaN for NaN and the infinities; sin and tan give +-0 back as they are.
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_sin64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

#ifdef MATHRI_TEST_COS
#define MPFR_F mpfr_cos
#define ODD 0
#elif defined(MATHRI_TEST_TAN)
#define MPFR_F mpfr_tan
#define ODD 1
#else
#define MPFR_F mpfr_sin
#define ODD 1
#endif

#define SEED 0x6d617468726900u

/* A double with a random sign and mantissa and an unbiased exponent in [lo, hi]. */
static double rand_exp(uint64_t *s, int lo, int hi) {
  uint64_t r = next(s);
  uint64_t e = (uint64_t)(lo + (int)(next(s) % (uint64_t)(hi - lo + 1)) + 1023);
  return of_bits((r & 0x800fffffffffffffu) | (e << 52));
}

/* A word moved by a random signed amount below 2^j words, j in [0, 44] uniform: from a few ulps
 * to about 2^-8 relative. */
static double nudge(uint64_t *s, double x) {
  int j = (int)(next(s) % 45);
  int64_t d = (int64_t)(next(s) & ((UINT64_C(1) << j) - 1));
  return of_bits(bits(x) + (uint64_t)((next(s) & 1) ? -d : d));
}

/* C_CW to C_NEARPI64 cover the Cody–Waite reduction of the binary64 sin, cos and tan, below 64
 * (|x| < 64 by word compare), and its border with Payne–Hanek. */
enum { C_BITS, C_SMALL, C_PI, C_NEARPI, C_BORDER, C_HUGE, C_CW, C_AT64, C_NEARPI64, C_FIXED, NCLASS };
static const char *names[NCLASS] = {"any word", "|x| in [2^-30, 2^40)", "[-pi, pi]",
                                    "near k pi/2", "2^-27..2^-25, 2^29..2^31", "|x| >= 2^500",
                                    "|x| in [2^-27, 64)", "[32, 128), near 64", "near k pi/2 < 64",
                                    "fixed hard cases"};

/* The hardest input for the reduction, words near pi/2, pi, 2pi, 3pi/2, and the branch borders. */
static const uint64_t fixed[] = {
    0x7506ac5b262ca1ff, /* 6381956970095103 * 2^797, the double closest to a multiple of pi/2 */
    0x3ff921fb54442d18, 0x400921fb54442d18, 0x401921fb54442d18, 0x4012d97c7f3321d2,
    0x7fefffffffffffff, 0x0000000000000001, 0x000fffffffffffff, 0x0010000000000000,
    0x3e3fffffffffffff, 0x3e40000000000000, 0x3e40000000000001,
    0x3e4fffffffffffff, 0x3e50000000000000, 0x3e50000000000001,
    0x41cfffffffffffff, 0x41d0000000000000, 0x41d0000000000001,
    0x7fe0000000000000, 0x4330000000000000, 0x4330000000000001, 0x3fe0000000000000,
    /* the exceptions of the strict axioms of the interval versions (sin, cos, tan) */
    0x3ebe0000000001c2, 0x3ece000000000708, 0x3fdfe767739d0f6d, 0x4046c6cbc45dc8de,
    0x416b951f1572eba5, 0x3e88000000000009, 0x3e98000000000024, 0x3ea8000000000090,
    0x3eb20000000000f3, 0x3eb8000000000240, 0x3ebe000000000465, 0x3ec20000000003cc,
    0x4056c6cbc45dc8de, 0x7516ac5b262ca1ff, 0x3eadfffffffffc7c, 0x3ebdfffffffff1f0,
    0x0000000000000000, 0x0000000000000000, /* +0 and -0 (odd entries are negated) */
};

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { return c == C_FIXED ? sizeof fixed / sizeof fixed[0] : 0; }

static double input(int cls, uint64_t *st, uint64_t it) {
  static _Thread_local mpfr_t pih, k; /* pi/2 */
  static _Thread_local int have;
  if (!have) {
    have = 1;
    mpfr_inits2(2200, pih, k, (mpfr_ptr)0);
    mpfr_const_pi(pih, MPFR_RNDN);
    mpfr_div_2ui(pih, pih, 1, MPFR_RNDN);
  }
  double xd;
  switch (cls) {
  case C_BITS: xd = of_bits(next(st)); break;
  case C_SMALL: xd = rand_exp(st, -30, 39); break;
  case C_PI: xd = (double)(int64_t)(next(st) >> 11) * 0x1p-53 * 2 * 3.14159265358979311600 - 3.14159265358979311600; break;
  case C_NEARPI: {
    /* the double nearest k pi/2, moved by up to 8 ulps; k up to 2^(10..1023) */
    int nb = 1 + (int)(next(st) % 1020);
    uint64_t r = next(st) >> (nb < 63 ? 64 - nb : 1);
    mpfr_set_ui(k, r ? r : 1, MPFR_RNDN);
    if (nb >= 63) mpfr_mul_2ui(k, k, (unsigned long)(nb - 63), MPFR_RNDN);
    mpfr_mul(k, k, pih, MPFR_RNDN);
    xd = mpfr_get_d(k, MPFR_RNDN);
    if (isinf(xd)) xd = 0x1.fffffffffffffp1023;
    int64_t d = (int64_t)(next(st) % 17) - 8;
    xd = of_bits(bits(xd) + (uint64_t)d);
    if (next(st) & 1) xd = -xd;
    break;
  }
  case C_BORDER: xd = (next(st) & 1) ? rand_exp(st, -28, -26) : rand_exp(st, 29, 30); break;
  case C_HUGE: xd = rand_exp(st, 500, 1023); break;
  case C_CW: xd = rand_exp(st, -27, 5); break;
  case C_AT64: xd = (next(st) & 1) ? rand_exp(st, 5, 6) : nudge(st, (next(st) & 1) ? -64.0 : 64.0); break;
  case C_NEARPI64: {
    /* the double nearest k pi/2, k in [1, 40] (40 pi/2 < 64 < 41 pi/2), nudged */
    mpfr_mul_ui(k, pih, 1 + (unsigned long)(next(st) % 40), MPFR_RNDN);
    xd = nudge(st, mpfr_get_d(k, MPFR_RNDN));
    if (next(st) & 1) xd = -xd;
    break;
  }
  default: xd = of_bits(fixed[it]); if (it & 1) xd = -xd; break;
  }
  return xd;
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

static int special(const arg_t *a, U *w) {
  if (!isfinite(a->x)) { *w = bits(NAN); return S_WORD; }
  if (ODD && a->x == 0) { *w = bits(a->x); return S_WORD; }
  return S_NONE;
}

#include "onepass_run.h"
