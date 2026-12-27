/* The pairs and the special results of binary64 hypot: in every mode +inf on an infinite input (even with a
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
 * Usage: random_hypot N THREADS
 * Build: tools/checklib.py (onepass).
 */
#define ARGS2
#define INF_OK
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static void check(T x, T y);

static mpfr_t mt, mu;

/* y with x^2 + y^2 close to (k·2^e)^2 / 4: k = 2c gives the binary64 c·2^e, k odd a midpoint. */
static double y_for(double X, uint64_t k, int e) {
  mpfr_set_ui(mt, k, MPFR_RNDN);
  mpfr_mul_2si(mt, mt, e - 1, MPFR_RNDN);
  mpfr_sqr(mt, mt, MPFR_RNDN);
  mpfr_set_d(mu, X, MPFR_RNDN);
  mpfr_sqr(mu, mu, MPFR_RNDN);
  mpfr_sub(mt, mt, mu, MPFR_RNDN);
  if (mpfr_sgn(mt) <= 0) return -1;
  mpfr_sqrt(mt, mt, MPFR_RNDN);
  return mpfr_get_d(mt, MPFR_RNDN);
}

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
  mpfr_inits2(400, mt, mu, (mpfr_ptr)0);
  for (long i = 0; i < n; i++) check(of_bits(rnd64()), of_bits(rnd64()));
  /* close exponents */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() & 0x7fffffffffffffffu;
    uint64_t b = (a & 0x7ff0000000000000u) + (rnd64() & 0x003fffffffffffffu) - 0x0010000000000000u;
    check(of_bits(a), of_bits(b & 0x7fffffffffffffffu));
  }
  /* near midpoints m = (2c + 1)·2^(f - 53), comparable sizes */
  for (long i = 0; i < 2 * n; i++) {
    int e = (int)(rnd64() % 2000) - 1000;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t ci = (rnd64() % (1ull << 52)) | (1ull << 52);
    int f = e + (int)(rnd64() % 2);
    double y0 = y_for(X, 2 * ci + (i & 1), f - 52); /* a midpoint or a value */
    if (y0 <= 0 || y0 > X) continue;
    for (int k = -2; k <= 2; k++) {
      double y = of_bits(bits(y0) + k);
      check(X, y);
      check(-y, X);
    }
  }
  /* y much smaller than x, aimed at m = X + (k + 1/2) ulp(X) */
  for (long i = 0; i < 2 * n; i++) {
    int e = (int)(rnd64() % 2000) - 1000;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t k = rnd64() & 1 ? rnd64() % 4 : rnd64() % 64;
    double y0 = y_for(X, 2 * (xi + k) + (i & 1), e - 52); /* a midpoint or a value */
    if (y0 <= 0) continue;
    for (int j = -3; j <= 3; j++) check(X, of_bits(bits(y0) + j));
  }
  /* exact midpoints: a^2 + b^2 = c^2, c odd in [2^53, 2^54), a, b < 2^53 */
  long ntri = 0;
  for (long i = 0; i < 50 * n && ntri < n; i++) {
    uint64_t p = 67108864 + rnd64() % 67108864, q = 1 + rnd64() % (p - 1);
    if (((p ^ q) & 1) == 0) continue;
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (a >= (1ull << 53) || b >= (1ull << 53) || c < (1ull << 53) || c >= (1ull << 54)) continue;
    ntri++;
    int e = (int)(rnd64() % 2000) - 1000;
    double x = ldexp((double)a, e), y = ldexp((double)b, e);
    check(x, y);
    check(of_bits(bits(x) + 1), y);
    check(x, of_bits(bits(y) - 1));
  }
  /* near binary64 values c·2^(f - 52) (k = 2c) and midpoints (k = 2c + 1), comparable sizes */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 2100) - 1070;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t ci = (rnd64() % (1ull << 52)) | (1ull << 52);
    int f = e + (int)(rnd64() % 2);
    double y0 = y_for(X, 2 * ci + (i & 1), f - 52);
    if (y0 <= 0 || y0 > X) continue;
    for (int k = -2; k <= 2; k++) {
      double y = of_bits(bits(y0) + k);
      check(X, y);
      check(-y, X);
    }
  }
  /* y much smaller than x, aimed at X + k ulp(X) or X + (k + 1/2) ulp(X) */
  for (long i = 0; i < 2 * n; i++) {
    int e = (int)(rnd64() % 2100) - 1070;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t k = rnd64() & 1 ? 1 + rnd64() % 4 : 1 + rnd64() % 64;
    double y0 = y_for(X, 2 * (xi + k) + (i & 1), e - 52);
    if (y0 <= 0) continue;
    for (int j = -3; j <= 3; j++) check(X, of_bits(bits(y0) + j));
    check(X, of_bits(1));
  }
  /* exact results: a^2 + b^2 = c^2 with c < 2^53, and their neighbours */
  for (long i = 0; i < n; i++) {
    uint64_t p = 2 + rnd64() % 67108862, q = 1 + rnd64() % (p - 1);
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (c >= (1ull << 53)) continue;
    int e = (int)(rnd64() % 2100) - 1074;
    double x = ldexp((double)a, e), y = ldexp((double)b, e);
    check(x, y);
    check(-y, x);
    check(of_bits(bits(x) + 1), y);
    check(x, of_bits(bits(y) - 1));
  }
  /* exact subnormal results */
  for (uint64_t p = 2; p < 2048; p += 1 + p / 64)
    for (uint64_t q = 1; q < p; q += 1 + q / 16) {
      uint64_t a = p * p - q * q, b = 2 * p * q;
      for (uint64_t k = 1; k * (p * p + q * q) < (1ull << 52); k *= 3) {
        check(of_bits(k * a), of_bits(k * b));
        check(of_bits(k * a + 1), of_bits(k * b));
      }
    }
  /* the overflow threshold, subnormals, and exponent gaps around the clamp */
  for (long i = 0; i < n; i++) {
    uint64_t a = 0x7fe0000000000000u + (rnd64() & 0x000fffffffffffffu);
    check(of_bits(a), of_bits(a - (rnd64() & 0x003fffffffffffffu)));
    check(of_bits(rnd64() & 0x001fffffffffffffu), of_bits(rnd64() & 0x001fffffffffffffu));
    check(of_bits(rnd64() & 0x000fffffffffffffu), of_bits(rnd64() & 0x000fffffffffffffu));
    uint64_t g = rnd64() % 80, w = rnd64() & 0x7fffffffffffffffu;
    check(of_bits(w), of_bits(w > (g << 52) ? w - (g << 52) : w >> g));
  }
  static const uint64_t sp[] = {0, 0x8000000000000000u, 1, 0x8000000000000001u,
                                0x000fffffffffffffu, 0x0010000000000000u, 0x3ff0000000000000u,
                                0x7fefffffffffffffu, 0xffefffffffffffffu, 0x7ff0000000000000u,
                                0xfff0000000000000u, 0x7ff8000000000000u, 0xfff8000000000000u,
                                0x7ff0000000000001u, 0x7ff7ffffffffffffu};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(of_bits(sp[i]), of_bits(sp[j]));
  mpfr_clears(mt, mu, (mpfr_ptr)0);
}

#include "onepass_run.h"
