/* The pairs and the special results of binary64 atan2pi (Mathri.Atanpi.Atan2piSpec64), the first argument y.
 * On a zero or an infinity the result is C's value rounded to nearest, as MPFR has it: atan2pi(±0, -0), atan2pi(±∞, -∞), ….
 *
 * The pairs: random words; close exponents; every quadrant near the axes and the diagonals; the
 * ratios 2^-120 … 1, across the tiny range (x > 0, |y/x| ≤ 2^-55) and the clamp; the tiny range
 * aimed at a midpoint of the result, normal or subnormal, and at the least subnormals; the
 * continued-fraction convergents of tan(πm) for random midpoints m (the hard cases of rounding);
 * subnormals, and pairs that need the prescaling (both below 2^-968); the special words. The
 * convergents also aim at binary64 values (the hard cases of the directed modes). An optional file
 * in the format of CORE-MATH's atan2pi.wc (lines `y,x`) adds its hard pairs, with every sign.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_atan2pi N THREADS [FILE]
 * Build: tools/checklib.py (onepass).
 */
#define ARGS2
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static void check(T x, T y);

/* (±y, ±x) */
static void check4(double y, double x) {
  check(y, x);
  check(-y, x);
  check(y, -x);
  check(-y, -x);
}

/* The convergents p/q of β·2^-d (β = |tan(πm)|) for a random midpoint m in [2^-54, 1) (a random
   binary64 m for `exact`): each pair (kp, kq) in [2^52, 2^53)^2, at a random scale, with
   y = kp·2^(s + d) and x = ±kq·2^s. */
static void hard(mpfr_t m, mpfr_t b, mpfr_t t, mpfr_t pi2, int exact) {
  uint64_t w = 0x3c90000000000000u + rnd64() % (0x3fefffffffffffffu - 0x3c90000000000000u);
  mpfr_set_d(m, of_bits(w), MPFR_RNDN);
  if (!exact) {
    mpfr_set_d(t, of_bits(w + 1), MPFR_RNDN);
    mpfr_add(m, m, t, MPFR_RNDN);
    mpfr_mul_2si(m, m, -1, MPFR_RNDN);
  }
  int side = mpfr_cmp(m, pi2) < 0 ? 1 : -1;
  mpfr_tanpi(b, m, MPFR_RNDN);
  mpfr_abs(b, b, MPFR_RNDN);
  int d = (int)mpfr_get_exp(b) - (int)(rnd64() % 2);
  mpfr_mul_2si(t, b, -d, MPFR_RNDN); /* in [1/2, 2) */
  /* continued fraction of t */
  unsigned __int128 p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  for (int it = 0; it < 80; it++) {
    mpfr_t a;
    mpfr_init2(a, mpfr_get_prec(t));
    mpfr_floor(a, t);
    if (mpfr_cmp_ui(a, 1u << 30) > 0) { mpfr_clear(a); break; }
    uint64_t aq = mpfr_get_ui(a, MPFR_RNDZ);
    mpfr_sub(t, t, a, MPFR_RNDN);
    mpfr_clear(a);
    unsigned __int128 p2 = aq * p1 + p0, q2 = aq * q1 + q0;
    if (q2 >= ((unsigned __int128)1 << 53) || p2 >= ((unsigned __int128)1 << 54)) break;
    uint64_t p = (uint64_t)p2, q = (uint64_t)q2;
    uint64_t mxv = p > q ? p : q, mn = p < q ? p : q;
    if (mn > 0) {
      uint64_t klo = ((1ull << 52) + mn - 1) / mn, khi = ((1ull << 53) - 1) / mxv;
      if (klo <= khi) {
        uint64_t k = klo + rnd64() % (khi - klo + 1);
        int s = (int)(rnd64() % 1600) - 800 - 53;
        double y = ldexp((double)(k * p), s + d), x = ldexp((double)(k * q), s);
        if (side < 0) x = -x;
        if (y != 0 && x != 0 && !isinf(y) && !isinf(x)) {
          check(y, x);
          check(-y, x);
          check(of_bits(bits(y) + 1), x);
          check(y, of_bits(bits(x) + 1));
        }
      }
    }
    p0 = p1; q0 = q1; p1 = p2; q1 = q2;
    if (mpfr_zero_p(t)) break;
    mpfr_ui_div(t, 1, t, MPFR_RNDN);
  }
}

/* The first argument is y. */
static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)a;
  return mpfr_atan2pi(s, x, y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->x == 0 || a->y == 0 || isinf(a->x) || isinf(a->y) || isnan(a->x) || isnan(a->y) ? S_RN : S_NONE;
}

static void pairs(long n, const char *file) {
  mpfr_t mt;
  mpfr_init2(mt, 128);
  for (long i = 0; i < n; i++) check(of_bits(rnd64()), of_bits(rnd64()));
  /* close exponents, every quadrant */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() & 0x7fffffffffffffffu;
    uint64_t b = (a & 0x7ff0000000000000u) + (rnd64() & 0x003fffffffffffffu) - 0x0010000000000000u;
    check4(of_bits(a), of_bits(b & 0x7fffffffffffffffu));
  }
  /* near the diagonals: |y| within a few ulp of |x| */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() % 0x7fe0000000000000u + 0x0010000000000000u;
    check4(of_bits(a), of_bits(a + rnd64() % 9 - 4));
  }
  /* the ratios 2^-120 … 2^0: the tiny range, the clamp, both sides of the axes */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() % 0x7f80000000000000u + 0x0780000000000000u;
    uint64_t sh = (rnd64() % 121) << 52;
    double big = of_bits(a),
           small = of_bits(a - sh + (rnd64() & 0x000fffffffffffffu) - 0x0008000000000000u);
    check4(small, big);
    check4(big, small);
  }
  /* the tiny range aimed at a midpoint m of the result, normal (2^-1022 ≤ m ≤ 2^-56) or subnormal:
     x > 0, y about π·m·x */
  {
    mpfr_t pi;
    mpfr_init2(pi, 128);
    mpfr_const_pi(pi, MPFR_RNDN);
    for (long i = 0; i < n; i++) {
      int e = (int)(rnd64() % 1021) - 1076; /* 2^e ≤ m < 2^(e+1), e in [-1076, -56] */
      if (e >= -1022) {
        mpfr_set_ui(mt, (rnd64() & 0x000fffffffffffffu) | 0x0010000000000000u, MPFR_RNDN);
        mpfr_add_d(mt, mt, 0.5, MPFR_RNDN);
        mpfr_mul_2si(mt, mt, e - 52, MPFR_RNDN);
      } else {
        uint64_t k = e < -1074 ? 0 : rnd64() % (1ull << (e + 1074 + 1));
        mpfr_set_ui(mt, k, MPFR_RNDN);
        mpfr_add_d(mt, mt, 0.5, MPFR_RNDN);
        mpfr_mul_2si(mt, mt, -1074, MPFR_RNDN);
      }
      mpfr_mul(mt, mt, pi, MPFR_RNDN);
      /* x large enough for y = π·m·x to be normal */
      double x = of_bits((rnd64() % 0x0500000000000000u) + 0x7a00000000000000u);
      if (e > -600) x = of_bits(rnd64() % 0x7fd0000000000000u + 0x0010000000000000u);
      mpfr_mul_d(mt, mt, x, MPFR_RNDN);
      double y0 = mpfr_get_d(mt, MPFR_RNDN);
      if (y0 == 0 || isinf(y0)) continue;
      for (int k = -2; k <= 2; k++) check(of_bits(bits(y0) + k), x);
    }
    mpfr_clear(pi);
  }
  /* the hard cases */
  {
    mpfr_t m, b, t, pi2;
    mpfr_inits2(512, m, b, t, pi2, (mpfr_ptr)0);
    mpfr_set_d(pi2, 0.5, MPFR_RNDN);
    for (long i = 0; i < n / 16; i++) hard(m, b, t, pi2, 0);
    for (long i = 0; i < n / 16; i++) hard(m, b, t, pi2, 1);
    mpfr_clears(m, b, t, pi2, (mpfr_ptr)0);
  }
  /* subnormals and the prescaling range (both below 2^-968) */
  for (long i = 0; i < n; i++) {
    check4(of_bits(rnd64() & 0x000fffffffffffffu), of_bits(rnd64() & 0x000fffffffffffffu));
    check4(of_bits(rnd64() & 0x000fffffffffffffu), of_bits(rnd64() & 0x7fffffffffffffffu));
    check4(of_bits(rnd64() % 0x0380000000000000u), of_bits(rnd64() % 0x0380000000000000u));
  }
  static const uint64_t sp[] = {0, 0x8000000000000000u, 1, 0x8000000000000001u,
                                0x000fffffffffffffu, 0x0010000000000000u, 0x3ff0000000000000u,
                                0xbff0000000000000u, 0x7fefffffffffffffu, 0xffefffffffffffffu,
                                0x7ff0000000000000u, 0xfff0000000000000u, 0x7ff8000000000000u,
                                0xfff8000000000000u, 0x7ff0000000000001u, 0x7ff7ffffffffffffu,
                                0x0370000000000000u, 0x036fffffffffffffu, 0x0360000000000000u,
                                0x3c90000000000000u, 0x3c80000000000000u, 0x0350000000000000u};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(of_bits(sp[i]), of_bits(sp[j]));
  if (file) {
    FILE *f = fopen(file, "r");
    if (!f) { perror(file); exit(2); }
    char line[256];
    long nh = 0;
    while (fgets(line, sizeof line, f)) {
      double y, x;
      if (line[0] == '#' || sscanf(line, "%la,%la", &y, &x) != 2) continue;
      nh++;
      check4(y, x);
    }
    fclose(f);
    printf("%ld hard pairs\n", nh);
  }
  mpfr_clears(mt, (mpfr_ptr)0);
}

#include "onepass_run.h"
