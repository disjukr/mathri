/* The pairs and the special results of binary32 hypotf: in every mode +inf on an infinite input (even with a
 * NaN), else NaN on a NaN, +0 on two zeros. An infinity is also right where a value within 2^p ulp is
 * beyond the largest finite one.
 *
 * The pairs: random words; close exponents; y near sqrt(m^2 - x^2) for a midpoint or a value m (the hard
 * cases of rounding to nearest and of the directed roundings); exact midpoints and values from
 * Pythagorean triples and their neighbours, in the normal and the subnormal range; y much smaller than x,
 * aimed at a midpoint or a value; near the overflow threshold; subnormals; the special words.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_hypotf N THREADS
 * Build: tools/checklib.py (onepass).
 */
#define F32
#define ARGS2
#define INF_OK
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static void check(T x, T y);

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)a;
  return mpfr_hypot(s, x, y, r);
}

/* In every mode. */
static int special(const arg_t *a, U *w) {
  if (isinf(a->x) || isinf(a->y)) *w = INFW;
  else if (isnan(a->x) || isnan(a->y)) *w = bits(NAN);
  else if (a->x == 0 && a->y == 0) *w = 0;
  else return S_NONE;
  return S_ALWAYS;
}

static void pairs(long n, const char *file) {
  (void)file;
  for (long i = 0; i < n; i++) check(of_bits((uint32_t)rnd64()), of_bits((uint32_t)rnd64()));
  /* close exponents */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() & 0x7fffffff;
    uint32_t b = (a & 0x7f800000) + ((uint32_t)rnd64() & 0x01ffffff) - 0x00800000;
    check(of_bits(a), of_bits(b & 0x7fffffff));
  }
  /* near midpoints and values: x random, m a midpoint or a value, y about sqrt(m^2 - x^2) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 280) - 150;
    double X = ldexp((double)(rnd64() % (1u << 24)), e - 24);
    double half = rnd64() & 1 ? 0.5 : 0.0;
    double m = ldexp((double)((rnd64() % (1u << 24)) | (1u << 24)) + half, e - 24 + (int)(rnd64() % 3));
    double Y2 = m * m - X * X;
    if (Y2 <= 0) continue;
    float y0 = (float)sqrt(Y2);
    for (int k = -2; k <= 2; k++) {
      float y = of_bits(bits(y0) + k);
      check((float)X, y);
      check(y, -(float)X);
    }
  }
  /* exact midpoints and values: Pythagorean triples a^2 + b^2 = c^2, c odd with 25 or 24 bits */
  for (long i = 0; i < 2 * n; i++) {
    uint64_t p = 1024 + rnd64() % 3072, q = 1 + rnd64() % (p - 1);
    if (((p ^ q) & 1) == 0) continue;
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (a >= (1u << 24) || b >= (1u << 24) || c >= (1u << 25)) continue;
    int e = (int)(rnd64() % 270) - 150;
    float x = (float)ldexp((double)a, e), y = (float)ldexp((double)b, e);
    check(x, y);
    check(of_bits(bits(x) + 1), y);
    check(x, of_bits(bits(y) - 1));
  }
  /* y much smaller than x, aimed at a midpoint or a value m = x + (k + 1/2 or 1) ulp(x) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 270) - 150;
    uint32_t xi = (uint32_t)(rnd64() % (1u << 23)) | (1u << 23);
    double X = ldexp((double)xi, e);
    int k = (int)(rnd64() % 64);
    long double m = (long double)X + ((long double)k + (rnd64() & 1 ? 0.5L : 1.0L)) * ldexpl(1.0L, e);
    long double Y2 = m * m - (long double)X * X;
    float y0 = (float)sqrtl(Y2);
    for (int j = -3; j <= 3; j++) check((float)X, of_bits(bits(y0) + j));
  }
  /* near binary32 values: x random, c a binary32, y about sqrt(c^2 - x^2) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 280) - 150;
    double X = ldexp((double)(rnd64() % (1u << 24)), e - 24);
    double c = ldexp((double)((rnd64() % (1u << 23)) | (1u << 23)), e - 23 + (int)(rnd64() % 3));
    double Y2 = c * c - X * X;
    if (Y2 <= 0) continue;
    float y0 = (float)sqrt(Y2);
    for (int k = -2; k <= 2; k++) {
      float y = of_bits(bits(y0) + k);
      check((float)X, y);
      check(y, -(float)X);
    }
  }
  /* exact results: Pythagorean triples a^2 + b^2 = c^2 with c below 2^24, and their neighbours */
  for (long i = 0; i < n; i++) {
    uint64_t p = 2 + rnd64() % 2895, q = 1 + rnd64() % (p - 1);
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (c >= (1u << 24)) continue;
    int e = (int)(rnd64() % 270) - 149;
    float x = (float)ldexp((double)a, e), y = (float)ldexp((double)b, e);
    check(x, y);
    check(-y, x);
    check(of_bits(bits(x) + 1), y);
    check(x, of_bits(bits(y) - 1));
  }
  /* exact subnormal results */
  for (uint32_t p = 2; p < 64; p++)
    for (uint32_t q = 1; q < p; q++) {
      uint32_t a = p * p - q * q, b = 2 * p * q;
      for (uint32_t k = 1; k * (p * p + q * q) < (1u << 23); k *= 3) check(of_bits(k * a), of_bits(k * b));
    }
  /* y much smaller than x, aimed at a binary32 x + k ulp(x) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 270) - 150;
    uint32_t xi = (uint32_t)(rnd64() % (1u << 23)) | (1u << 23);
    double X = ldexp((double)xi, e);
    int k = 1 + (int)(rnd64() % 64);
    long double c = (long double)X + (long double)k * ldexpl(1.0L, e);
    long double Y2 = c * c - (long double)X * X;
    float y0 = (float)sqrtl(Y2);
    for (int j = -3; j <= 3; j++) check((float)X, of_bits(bits(y0) + j));
    check((float)X, of_bits(1));
  }
  /* the overflow threshold and subnormals */
  for (long i = 0; i < n; i++) {
    uint32_t a = 0x7f000000 + ((uint32_t)rnd64() & 0x007fffff);
    check(of_bits(a), of_bits(a - ((uint32_t)rnd64() & 0x00ffffff)));
    check(of_bits((uint32_t)rnd64() & 0x00ffffff), of_bits((uint32_t)rnd64() & 0x00ffffff));
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
                                0xffc00000, 0x7f800001, 0x7fbfffff};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(of_bits(sp[i]), of_bits(sp[j]));
}

#include "onepass_run.h"
