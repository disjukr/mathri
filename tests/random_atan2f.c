/* The pairs and the special results of binary32 atan2f (Mathri.Atan2), the first argument y.
 * On a zero or an infinity the result is C's value rounded to nearest, as MPFR has it: atan2f(±0, -0), atan2f(±∞, -∞), ….
 *
 * The pairs: random words; close exponents; every quadrant near the axes and the diagonals; the
 * tiny range (x > 0, |y/x| < 2^-26) aimed at a midpoint, and below the clamp (2^-61); the
 * continued-fraction convergents of tan m for random midpoints and binary32 values m (the hard
 * cases of rounding to nearest and of the directed roundings, which fail Ziv's test or the gate of
 * the interval version and run the accurate path) and the closest ones the TMD searches found;
 * subnormals; the special words.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_atan2f N THREADS
 * Build: tools/checklib.py (onepass).
 */
#define F32
#define ARGS2
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static void check(T x, T y);

typedef unsigned __int128 u128;

/* (±y, ±x) */
static void check4(float y, float x) {
  check(y, x);
  check(-y, x);
  check(y, -x);
  check(-y, -x);
}

/* Y·2^e as a float, Y < 2^25 */
static float scaled(uint64_t Y, int e) { return (float)ldexp((double)Y, e); }

/* The convergents p/q of β·2^-d (β = |tan m|) for a random midpoint or binary32 m in [2^-27, π): each pair
   (kp, kq) in [2^23, 2^24)^2, at a random scale, with y = kp·2^(s + d) and x = ±kq·2^s. */
static void hard(mpfr_t m, mpfr_t b, mpfr_t t, mpfr_t pi2) {
  uint32_t w = 0x32000000u + (uint32_t)(rnd64() % (0x40490fdau - 0x32000000u + 1));
  mpfr_set_flt(m, of_bits(w), MPFR_RNDN);
  if (rnd64() & 1) { /* a midpoint (round to nearest), else the value (directed roundings) */
    mpfr_set_flt(t, of_bits(w + 1), MPFR_RNDN);
    mpfr_add(m, m, t, MPFR_RNDN);
    mpfr_mul_2si(m, m, -1, MPFR_RNDN);
  }
  int side = mpfr_cmp(m, pi2) < 0 ? 1 : -1;
  mpfr_tan(b, m, MPFR_RNDN);
  mpfr_abs(b, b, MPFR_RNDN);
  int d = (int)mpfr_get_exp(b) - (int)(rnd64() % 2);
  mpfr_mul_2si(t, b, 100 - d, MPFR_RNDN);
  mpfr_rint(t, t, MPFR_RNDN);
  mpfr_t hi;
  mpfr_init2(hi, 256);
  mpfr_div_2si(hi, t, 64, MPFR_RNDZ);
  mpfr_rint(hi, hi, MPFR_RNDZ);
  uint64_t h = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ); /* unsigned long has 32 bits on Windows */
  mpfr_mul_2si(hi, hi, 64, MPFR_RNDN);
  mpfr_sub(hi, t, hi, MPFR_RNDN);
  uint64_t l = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ);
  mpfr_clear(hi);
  u128 num = ((u128)h << 64) | l, den = (u128)1 << 100;
  uint64_t p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  while (den != 0) {
    u128 aq = num / den, r = num - aq * den;
    if (aq >> 40) break;
    u128 p2 = aq * p1 + p0, q2 = aq * q1 + q0;
    if (q2 >= (1u << 24) || p2 >= (1u << 25)) break;
    uint64_t p = (uint64_t)p2, q = (uint64_t)q2;
    uint64_t mx_ = p > q ? p : q, mn = p < q ? p : q;
    /* p = 0 (the first convergent when β·2^-d < 1) gives y = 0, no hard case: skipped */
    uint64_t klo = mn ? ((1u << 23) + mn - 1) / mn : UINT64_MAX, khi = ((1u << 24) - 1) / mx_;
    if (klo <= khi) {
      uint64_t k = klo + rnd64() % (khi - klo + 1);
      int s = (int)(rnd64() % 200) - 100 - 24;
      float y = scaled(k * p, s + d), x = scaled(k * q, s);
      if (side < 0) x = -x;
      check(y, x);
      check(-y, x);
      check(of_bits(bits(y) + 1), x);
      check(y, of_bits(bits(x) + 1));
    }
    p0 = p1; q0 = q1; p1 = p; q1 = q;
    num = den; den = r;
  }
}

/* The first argument is y. */
static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)a;
  return mpfr_atan2(s, x, y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->x == 0 || a->y == 0 || isinf(a->x) || isinf(a->y) || isnan(a->x) || isnan(a->y) ? S_RN : S_NONE;
}

static void pairs(long n, const char *file) {
  (void)file;
  for (long i = 0; i < n; i++) check(of_bits((uint32_t)rnd64()), of_bits((uint32_t)rnd64()));
  /* close exponents, every quadrant */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() & 0x7fffffff;
    uint32_t b = (a & 0x7f800000) + ((uint32_t)rnd64() & 0x01ffffff) - 0x00800000;
    check4(of_bits(a), of_bits(b & 0x7fffffff));
  }
  /* near the diagonals: |y| within a few ulp of |x| */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() % 0x7f000000 + 0x00800000;
    check4(of_bits(a), of_bits(a + (uint32_t)(rnd64() % 9) - 4));
  }
  /* the ratios 2^-70 … 2^0: the tiny range, the clamp, both sides of the axes */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)(rnd64() % 0x7c000000) + 0x02000000;
    uint32_t sh = (uint32_t)(rnd64() % 71) << 23;
    float big = of_bits(a), small = of_bits(a - sh + ((uint32_t)rnd64() & 0x007fffff) - 0x00400000);
    check4(small, big);
    check4(big, small);
  }
  /* the tiny range aimed at a midpoint: x > 0, y about m·x for a midpoint m < 2^-26 */
  for (long i = 0; i < n; i++) {
    int e = (int)(rnd64() % 34) - 61;
    double m = ldexp((double)((rnd64() % (1u << 23)) | (1u << 23)) + 0.5, e - 23);
    float x = of_bits((uint32_t)(rnd64() % 0x7e800000) + 0x00800000);
    float y0 = (float)(m * (double)x);
    if (y0 == 0 || isinf(y0)) continue;
    for (int k = -2; k <= 2; k++) check(of_bits(bits(y0) + k), x);
  }
  /* the hard cases */
  {
    mpfr_t m, b, t, pi2;
    mpfr_inits2(256, m, b, t, pi2, (mpfr_ptr)0);
    mpfr_const_pi(pi2, MPFR_RNDN);
    mpfr_mul_2si(pi2, pi2, -1, MPFR_RNDN);
    for (long i = 0; i < n / 4; i++) hard(m, b, t, pi2);
    mpfr_clears(m, b, t, pi2, (mpfr_ptr)0);
  }
  /* the ratios closest to a binary32 (Mathri.TMD.atan2f_in_tmd) and to a midpoint (atan2f_tmd) */
  {
    static const double hp[][3] = {{6291459, 4194307, -21}, {6291453, 8388602, -20},
                                   {3145731, 2097155, -20}, {3145725, 2097149, -20},
                                   {12582915, 8388611, -22}, {12582909, 16777210, -21}};
    for (unsigned i = 0; i < sizeof hp / sizeof *hp; i++)
      for (int s = -100; s <= 100; s += 25) {
        float y = (float)ldexp(hp[i][0], (int)hp[i][2] + s), x = (float)ldexp(hp[i][1], s);
        check4(y, x);
      }
  }
  /* subnormals */
  for (long i = 0; i < n; i++) {
    check4(of_bits((uint32_t)rnd64() & 0x007fffff), of_bits((uint32_t)rnd64() & 0x007fffff));
    check4(of_bits((uint32_t)rnd64() & 0x007fffff), of_bits((uint32_t)rnd64() & 0x7fffffff));
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
                                0x7fc00000, 0xffc00000, 0x7f800001, 0x7fbfffff, 0x32800000,
                                0x0c800000, 0x0c000000};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(of_bits(sp[i]), of_bits(sp[j]));
}

#include "onepass_run.h"
