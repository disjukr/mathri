/* The inputs and the special results of binary64 sinpi (-DKIND=0), cospi (1) and tanpi (2)
 * (`Mathri.Pi.SinPiSpec64` and the like): NaN for NaN and the infinities; at the zeros and poles, in every
 * rounding mode, the word IEEE 754-2019 9.2.1 gives, computed here apart from MPFR:
 *   sinpi(n) = ±0 with the sign of x;  cospi(n + 1/2) = +0;
 *   tanpi(+n) = +0 (n even), -0 (n odd), tanpi(-n) = -tanpi(n);  tanpi(n + 1/2) = +inf (n even),
 *   -inf (n odd).
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_pi64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

#ifndef KIND
#error "build with -DKIND=0 (sinpi), 1 (cospi) or 2 (tanpi)"
#endif

#if KIND == 0
#define MPFR_F mpfr_sinpi
#elif KIND == 1
#define MPFR_F mpfr_cospi
#else
#define MPFR_F mpfr_tanpi
#endif

#define SEED 0x5eed0000u

/* A double with a random sign and mantissa and an unbiased exponent in [lo, hi]. */
static double rand_exp(uint64_t *s, int lo, int hi) {
  uint64_t r = next(s);
  uint64_t e = (uint64_t)(lo + (int)(next(s) % (uint64_t)(hi - lo + 1)) + 1023);
  return of_bits((r & 0x800fffffffffffffu) | (e << 52));
}

/* A double a few ulps from k/2^j, for a random integer k and j in [0, 8]. */
static double near_grid(uint64_t *s) {
  int j = (int)(next(s) % 9);
  int e = (int)(next(s) % 60);
  double k = (double)(next(s) >> (64 - e - 1));
  double x = ldexp(k, -j);
  int64_t d = (int64_t)(next(s) % 9) - 4;
  uint64_t u = bits(x);
  if (x != 0 || d > 0) u = (uint64_t)((int64_t)u + d);
  x = of_bits(u);
  return (next(s) & 1) ? -x : x;
}

enum { C_BITS, C_MAIN, C_UNIT, C_GRID, C_TINY, C_BIG, C_EXACT, NCLASS };
static const char *names[NCLASS] = {"any word", "|x| in [2^-60, 2^52)", "|x| in [2^-8, 4]",
                                    "near k/2^j", "|x| < 2^-55", "|x| >= 2^50",
                                    "multiples of 1/128"};

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { (void)c; return 0; }

static double input(int c, uint64_t *s, uint64_t it) {
  (void)it;
  switch (c) {
  case C_BITS: return of_bits(next(s));
  case C_MAIN: return rand_exp(s, -60, 51);
  case C_UNIT: return rand_exp(s, -8, 1);
  case C_GRID: return near_grid(s);
  case C_TINY: {
    uint64_t r = next(s) % 4;
    if (r == 0) return of_bits(next(s) & 0x800fffffffffffffu); /* subnormal */
    return rand_exp(s, -1022, -55);
  }
  case C_BIG: return rand_exp(s, 50, 1023);
  default: {
    double k = (double)((int64_t)(next(s) % 2000001) - 1000000);
    return ldexp(k, -(int)(next(s) % 8));
  }
  }
}

/* Whether x (finite) is a zero or pole, and then the IEEE word in *w. */
static int ieee_word(double x, uint64_t *w) {
  uint64_t sign = bits(x) & 0x8000000000000000u;
  double a = fabs(x);
  int integer = floor(a) == a;
  int half = !integer && floor(2 * a) == 2 * a;
  int odd = a < 0x1p53 && ((uint64_t)a & 1);
#if KIND == 0
  if (integer) { *w = sign; return 1; }
#elif KIND == 1
  if (half) { *w = 0; return 1; }
#else
  if (integer) { *w = sign ^ (odd ? 0x8000000000000000u : 0); return 1; }
  /* x = ±(m + 1/2), m = floor(a): n = m for x > 0, n = -m - 1 for x < 0 */
  if (half) { *w = 0x7ff0000000000000u | ((odd ^ (sign != 0)) ? 0x8000000000000000u : 0); return 1; }
#endif
  (void)integer; (void)half; (void)odd; (void)sign;
  return 0;
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

static int special(const arg_t *a, U *w) {
  if (!isfinite(a->x)) { *w = bits(NAN); return S_ALWAYS; }
  return ieee_word(a->x, w) ? S_ALWAYS : S_NONE;
}

#include "onepass_run.h"
