/* The pairs and the special results of compoundn, of an int64_t n, binary64 or with -DF32 binary32: on
 * n = 0, zeros, x = -1, infinities, NaN and x < -1, those of MPFR's mpfr_compound_si (C's Annex F, F.10.4.2;
 * n = 0 gives 1 even for a NaN). An infinity is also right where a value within 2^p ulp of (1 + x)^n is
 * beyond the largest finite one. The reference has 200 bits: MPFR 4.2.2's mpfr_compound_si misrounds at
 * precision 24 (a wrong rounding direction in its log2p1, fixed on MPFR's master by 7759068dc).
 *
 * The pairs: random words with small n, with n of 32 and of 64 random bits; tiny x with large n
 * (where n·x is moderate, the hard regime of the binary32 search); x = 2^k - 1 (exact powers of
 * two) and x near -1; n = -1, 1, 2 over the whole range; subnormal x; the special words with the
 * special integers; x around the overflow threshold.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_compoundn N THREADS
 * Build: tools/checklib.py (onepass).
 */
#define INTARG
#define INF_OK
#define OVERFLOW_FLAG
#define REF_PREC 200
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static double unif(void) { return unif_in(&st, 0, 1); }
static void check(T x, int64_t y);

/* A random finite word above -1, not zero. */
static T rdom(void) {
  for (;;) {
    T x = of_bits((U)rnd64());
    if (isfinite(x) && x != 0 && x > -1) return x;
  }
}

/* A random n of up to 63 bits, either sign, not zero. */
static long long rbig(void) {
  long long n = (long long)(rnd64() >> (rnd64() % 64 + 1));
  if (n == 0) n = 1;
  return rnd64() & 1 ? -n : n;
}

/* compoundn(x, n) for any 64-bit n. mpfr_compound_si takes a long, which is 32 bits on Windows
   (LLP64): beyond, the special inputs (0, x <= -1, infinities, NaN) go to mpfr_compound_si with an n
   of the same sign, and the others to mpfr_pow_sj on 1 + x, computed exactly. */
static int compound(mpfr_ptr r, mpfr_srcptr x, long long n, mpfr_rnd_t m) {
  if (n >= LONG_MIN && n <= LONG_MAX) return mpfr_compound_si(r, x, (long)n, m);
  if (!mpfr_number_p(x) || mpfr_zero_p(x) || mpfr_cmp_si(x, -1) <= 0)
    return mpfr_compound_si(r, x, n > 0 ? LONG_MAX : LONG_MIN, m);
  mpfr_exp_t emin = mpfr_get_emin(), emax = mpfr_get_emax();
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  mpfr_t t;
  mpfr_init2(t, 1200); /* 1 + x exact for any binary64 x */
  mpfr_add_ui(t, x, 1, MPFR_RNDN);
  mpfr_set_emin(emin);
  mpfr_set_emax(emax);
  int tern = mpfr_pow_sj(r, t, (intmax_t)n, m);
  mpfr_clear(t);
  return tern;
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y;
  return compound(s, x, a->y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->y == 0 || a->x == 0 || a->x == -1 || isinf(a->x) || isnan(a->x) ? S_RN : S_NONE;
}

static int overflow_free(const arg_t *a) { return a->y == 0 || a->x == 0 || a->x == -1 || isinf(a->x); }

static void pairs(long N, const char *file) {
  (void)file;
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    T x = of_bits((U)rnd64());
    check(x, (long long)(r % 41) - 20);
    check(x, (long long)(int32_t)(uint32_t)r);
    check(x, (long long)rnd64());
    check(rdom(), rbig());
  }
  /* tiny x, n with n·log2(1 + x) in [-160, 140]: the results across the whole range */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % (SUBS - 1)) + 1; /* |x| ~ 2^-k */
    T x = (T)ldexp(1.0 + unif(), -k);
    if (rnd64() & 1) x = -x;
    double l = log2(1.0 + (double)x);
    if (x != 0 && x > -1 && l != 0) {
      double t = -160 + 300 * unif();
      double nd = t / l;
      if (fabs(nd) < 0x1p63) check(x, (long long)nd);
    }
  }
  /* x = 2^k - 1 (exact powers of two), x near -1 */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % 40) - 20;
    T x = (T)(ldexp(1.0, k) - 1);
    long long n = (long long)(rnd64() % 400) - 200;
    check(x, n);
    check(of_bits(bits(x) + 1), n);
    check(of_bits(bits(x) - 1), n);
    T y = of_bits(bits((T)-1) - 1 - (U)(rnd64() % 1000)); /* -1 + a few ulp */
    check(y, (long long)(rnd64() % 41) - 20);
    check(y, rbig());
  }
  /* n = +-1, 2 over the whole range */
  for (long i = 0; i < N; i++) {
    T x = rdom();
    check(x, 1);
    check(x, -1);
    check(x, 2);
    check(x, -2);
  }
  /* subnormal x */
  for (long i = 0; i < N; i++) {
    U mant = (U)rnd64() & (((U)1 << (PREC - 1)) - 1);
    T x = of_bits(mant | ((U)(rnd64() & 1) << (sizeof(U) * 8 - 1)));
    check(x, (long long)(rnd64() % 21) - 10);
    check(x, rbig());
  }
  /* special words and integers */
  const T sw[] = {0, -(T)0, INFINITY, -INFINITY, NAN, -NAN, 1, -1, of_bits(1), -of_bits(1), MAXF, -MAXF,
                  2, -2, 0.5, -0.5, -1.5, 3, of_bits(bits((T)-1) - 1), of_bits(bits((T)-1) + 1)};
  static const long long sn[] = {0, 1, -1, 2, -2, 3, -3, 127, 128, -149, -150, 0x1000001,
                                 0x20000000000001, 0x7fffffffffffffff, -0x7fffffffffffffff - 1};
  for (unsigned i = 0; i < sizeof sw / sizeof *sw; i++)
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(sw[i], sn[j]);
  /* results around the overflow threshold 2^EMAX: x next to 2^(EMAX/n) - 1, and the exact ones */
  static const long long on[] = {2, 4, 8, 3, -3, 5, -5, 21, -21, EMAX - 1, 1 - EMAX, EMAX + 1,
                                 -EMAX - 1, 13113, 100001, -100001, 0x20000000000001,
                                 -0x20000000000001};
  for (unsigned i = 0; i < sizeof on / sizeof *on; i++) {
    double e = (double)EMAX / (double)on[i];
    T t = (T)(fabs(e) < 1 ? expm1(e * 0.69314718055994530942) : exp2(e) - 1);
    for (int d = -4; d <= 4; d++) check(of_bits(bits(t) + (U)d), on[i]);
  }
  for (int k = 1; k <= 32; k *= 2) check((T)(ldexp(1.0, -k) - 1), -EMAX / k); /* = 2^EMAX */
}

#include "onepass_run.h"
