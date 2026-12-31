/* The binary64 `logaddexp(x, y) = log(e^x + e^y)` against MPFR (tests/ext.h), on random pairs and on pairs around the
 * curve e^x + e^y = 1, where the result is near 0. */
#include "ext.h"

/* max + log1p(e^(min - max)); where the sum cancels, log1p(expm1(max) + e^min). */
static void ref_logaddexp(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_srcptr a = mpfr_cmp(x, y) >= 0 ? x : y, b = a == x ? y : x;
  mpfr_t s, t;
  mpfr_inits2(700, s, t, (mpfr_ptr)0);
  if (mpfr_sgn(a) < 0 && mpfr_cmp_d(a, -1) > 0) {
    mpfr_expm1(s, a, MPFR_RNDN);
    mpfr_exp(t, b, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
    mpfr_log1p(r, s, MPFR_RNDN);
  } else {
    mpfr_sub(s, b, a, MPFR_RNDN);
    if (mpfr_cmp_d(s, -0x1p40) < 0) mpfr_set_d(s, -0x1p40, MPFR_RNDN);
    mpfr_exp(s, s, MPFR_RNDN);
    mpfr_log1p(s, s, MPFR_RNDN);
    mpfr_add(r, a, s, MPFR_RNDN);
  }
  mpfr_clears(s, t, (mpfr_ptr)0);
}

static void check(double x, double y) {
  mpfr_t a, b, v;
  mpfr_inits2(64, a, b, (mpfr_ptr)0);
  mpfr_init2(v, 320);
  mpfr_set_d(a, x, MPFR_RNDN); mpfr_set_d(b, y, MPFR_RNDN);
  ref_logaddexp(v, a, b);
  volatile double vx = x, vy = y;
  EXT_MODES(volatile double r = mathri_logaddexp_p0k(vx, vy); fesetround(FE_TONEAREST);
            ext_one("mathri_logaddexp_p0k", 64, 0, ext_m, x, y, r, v))
  mpfr_clears(a, b, v, (mpfr_ptr)0);
}

/* The binary64 y around log(1 - e^x), in either order of the arguments, k steps of 2^s ulp off it. */
static void near(double x, int s) {
  static mpfr_t t;
  static int init;
  if (!init) { mpfr_init2(t, 400); init = 1; }
  mpfr_set_d(t, x, MPFR_RNDN);
  mpfr_expm1(t, t, MPFR_RNDN);
  mpfr_neg(t, t, MPFR_RNDN);
  mpfr_log(t, t, MPFR_RNDN);
  double y = mpfr_get_d(t, MPFR_RNDN);
  for (int k = -1; k <= 1; k++) {
    double z = ext_f64(ext_b64(y) + ((uint64_t)(int64_t)k << s));
    check(x, z);
    check(z, x);
  }
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
#define T(lo, hi, lo2, hi2, n) EXT2(64, mathri_logaddexp_p0k, ref_logaddexp, 0, lo, hi, lo2, hi2, n)
  T(-0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  T(-800, 800, -800, 800, 100000);
  T(-40, 40, -40, 40, 100000);
  T(-1, 1, -1, 1, 100000);
  T(-0.694, -0.692, -0.694, -0.692, 50000);
  T(0x1p60, 0x1p68, 0x1p60, 0x1p68, 20000);       /* the border |M| = 2^64 */
  T(-0x1p68, -0x1p60, -0x1p68, -0x1p60, 20000);
  T(-0x1p-1000, 0x1p-1000, -760, -680, 50000);    /* tiny results */
  T(-0x1p-890, 0x1p-890, -760, -600, 50000);
  T(-1, 1, -26, -22, 50000);                      /* the border d = -24 */
  T(-0.1, 0.1, -692, -688, 50000);                /* the border d = -690 */
#undef T
  near(-0x1.62e42fefa39efp-1, 0);
  near(-0x1.62e42fefa39f0p-1, 0);
  for (int i = 0; i < 20000; i++) {
    near(ext_input(64, 2 * i + 2, -0x1.62e43p-1, -0x1p-1074), 0);
    near(ext_input(64, 2 * i + 3, -0x1.62e43p-1, -0x1p-1074), 0);
    near(ext_input(64, 2 * i + 3, -40, -0.5), 0);
    near(ext_input(64, 2 * i + 3, -744, -30), 0);
    near(ext_input(64, 2 * i + 3, -744.4, -680), 0);  /* the maximum below 2^-900 */
    near(ext_input(64, 2 * i + 3, -30, -0.6), 46);    /* around the border of the accurate path */
    near(ext_input(64, 2 * i + 3, -30, -0.6), 48);
  }
  static const double v[] = {0.0, -0.0, 1.0, -3.5, 0x1p-1074, 0x1.fffffffffffffp1023, -0x1.fffffffffffffp1023,
                             INFINITY, -INFINITY};
  for (size_t i = 0; i < sizeof v / sizeof *v; i++) {
    EXT_BITS(mathri_logaddexp_p0k(INFINITY, v[i]), INFINITY);
    EXT_BITS(mathri_logaddexp_p0k(v[i], INFINITY), INFINITY);
    EXT_BITS(mathri_logaddexp_p0k(-INFINITY, v[i]), v[i]);
    EXT_BITS(mathri_logaddexp_p0k(v[i], -INFINITY), v[i]);
    EXT_BITS(mathri_logaddexp_p0k(NAN, v[i]), NAN);
    EXT_BITS(mathri_logaddexp_p0k(v[i], NAN), NAN);
  }
  EXT_BITS(mathri_logaddexp_p0k(NAN, NAN), NAN);
  return ext_done();
}
