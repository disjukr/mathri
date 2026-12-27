/* The inputs and the special results of a binary64 hyperbolic function or its inverse (`SinhSpec64 f p`
 * and the like), chosen by -DMATHRI_TEST_<F>, F one of SINH, COSH, TANH, ASINH, ACOSH, ATANH:
 *   sinh:  |sinh x| >= 2^1024 and +-inf give +-inf; +-0 give +-0;
 *   cosh:  cosh x >= 2^1024 and +-inf give +inf;
 *   tanh:  +-inf give +-1; +-0 give +-0;
 *   asinh: +-inf give +-inf; +-0 give +-0;
 *   acosh: +inf gives +inf, every other input below 1 (-inf included) NaN; acosh(1) = +0;
 *   atanh: +-1 give +-inf, every input outside [-1, 1] NaN; +-0 give +-0;
 * and NaN gives NaN.
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_hyp64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

enum { K_SINH, K_COSH, K_TANH, K_ASINH, K_ACOSH, K_ATANH };
#if defined(MATHRI_TEST_SINH)
#define KIND K_SINH
#define MPFR_F mpfr_sinh
#elif defined(MATHRI_TEST_COSH)
#define KIND K_COSH
#define MPFR_F mpfr_cosh
#elif defined(MATHRI_TEST_TANH)
#define KIND K_TANH
#define MPFR_F mpfr_tanh
#elif defined(MATHRI_TEST_ASINH)
#define KIND K_ASINH
#define MPFR_F mpfr_asinh
#elif defined(MATHRI_TEST_ACOSH)
#define KIND K_ACOSH
#define HARD_POSITIVE
#define MPFR_F mpfr_acosh
#elif defined(MATHRI_TEST_ATANH)
#define KIND K_ATANH
#define MPFR_F mpfr_atanh
#else
#error "build with -DMATHRI_TEST_<F>"
#endif
#define ODD (KIND != K_COSH && KIND != K_ACOSH)
#define SEED (0x68797000u + KIND)

enum { C_BITS, C_WIDE, C_MID, C_FAST, C_NEAR1, C_TINY, C_SUB, C_AROUND, C_FIXED, NCLASS };
static const char *names[NCLASS] = {
    "any word", "log-uniform 2^[-30, 60]", "[-30, 30]", "[-4, 4]", "1 + [-2^-10, 2^-10]", "|x| < 2^-20",
    "subnormal", "around the branch points", "fixed cases"};

/* The branch points of the programs and the ends of the ranges (both signs are taken, see run). */
static const uint64_t around[] = {
    0x3fc0000000000000, /* 1/8 */
    0x3fb0000000000000, /* 1/16 */
    0x403a000000000000, /* 26 */
    0x408633ce8fb9f87e, /* sinh, cosh: overflow */
    0x40330fc1931f09ca, /* tanh: RN = 1 */
    0x41b0000000000000, /* 2^28 */
    0x3e50000000000000, /* 2^-26 */
    0x3ff0000000000000, /* 1 */
    0x3fe0000000000000, /* 1/2 */
    0x4000000000000000, /* 2 */
    0x400b333333333333, /* 3.4 */
    0x4010000000000000, /* 4 */
    0x4044000000000000, /* 40 */
    0x3fb1000000000000, /* 17/256 */
};
#define NAROUND (sizeof around / sizeof around[0])

static const uint64_t fixed[] = {
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff, 0x0010000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0x7fffffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, 0x3fe0000000000000,
    0x408633ce8fb9f87d, 0x408633ce8fb9f87e, 0x40862e42fefa39ef, 0x40862e42fefa39f0,
    0x40330fc1931f09c9, 0x40330fc1931f09ca, 0x403a000000000000, 0x4039ffffffffffff,
    0x3fc0000000000000, 0x3fbfffffffffffff, 0x41b0000000000000, 0x41afffffffffffff,
};
#define NFIXED (sizeof fixed / sizeof fixed[0])

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { return c == C_FIXED ? 2 * NFIXED : 0; }

static double input(int cls, uint64_t *st, uint64_t it) {
  double x;
  switch (cls) {
  case C_BITS: return of_bits(next(st));
  case C_WIDE: x = ldexp(1 + unif_in(st, 0, 1), (int)(next(st) % 91) - 30); break;
  case C_MID: return unif_in(st, -30, 30);
  case C_FAST: return unif_in(st, -4, 4);
  case C_NEAR1: x = 1 + unif_in(st, -0x1p-10, 0x1p-10); break;
  case C_TINY: x = ldexp(unif_in(st, 1, 2), -20 - (int)(next(st) % 1055)); break;
  case C_SUB: return of_bits(next(st) & 0x800fffffffffffffu);
  case C_AROUND: {
    int64_t d = (int64_t)(next(st) % 2001) - 1000;
    x = of_bits(around[next(st) % NAROUND] + (uint64_t)d);
    break;
  }
  default: x = of_bits(fixed[it >> 1]); return (it & 1) ? -x : x;
  }
  return (next(st) & 1) ? -x : x;
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

/* The overflows of sinh and cosh are those of every function (tests/onepass_run.h). */
static int special(const arg_t *a, U *w) {
  double x = a->x;
  U sign = bits(x) & SIGNW;
  if (isnan(x)) *w = bits(NAN);
  else if (x == 0 && ODD) *w = bits(x);
  else if (KIND == K_ACOSH && !(x >= 1)) *w = bits(NAN);
  else if (KIND == K_ACOSH && x == 1) *w = 0;
  else if (KIND == K_ATANH && !(fabs(x) <= 1)) *w = bits(NAN);
  else if (KIND == K_ATANH && fabs(x) == 1) *w = INFW | sign;
  else if (isinf(x))
    *w = KIND == K_TANH ? 0x3ff0000000000000u | sign : KIND == K_COSH || KIND == K_ACOSH ? INFW : INFW | sign;
  else return S_NONE;
  return S_WORD;
}

#include "onepass_run.h"
