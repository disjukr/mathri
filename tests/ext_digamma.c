/* digammaf and digamma, Gamma'(x)/Gamma(x), against MPFR (tests/ext.h), with a check of the reference by the
   recurrence psi(x + 1) = psi(x) + 1/x. */
#include "ext.h"

/* NaN at the negative integers. */
static void ref(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 260);
  if (mpfr_cmp_si(x, 0) < 0 && mpfr_integer_p(x)) mpfr_set_nan(t);
  else mpfr_digamma(t, x, MPFR_RNDN);
  mpfr_set(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

static double worst;
static double worst_at;

/* x < 0 in binary64: an ulp or 2^(p - 53), whichever is larger. */
static void neg(double (*f)(double), const char *name, int p, double x) {
  mpfr_t v, d, a;
  mpfr_inits2(320, v, d, a, (mpfr_ptr)0);
  mpfr_set_d(a, x, MPFR_RNDN);
  ref(v, a);
  for (int m = 0; m < 4; m++) {
    fesetround(ext_modes[m]);
    volatile double y = f(x);
    fesetround(FE_TONEAREST);
    ext_n++;
    if (mpfr_nan_p(v) || !isfinite(mpfr_get_d(v, MPFR_RNDN))) { ext_n--; ext_one(name, 64, p, m, x, 0, y, v); continue; }
    long e = (long)mpfr_get_exp(v) - 53;
    if (e < -53) e = -53;
    mpfr_sub_d(d, v, y, MPFR_RNDN);
    mpfr_div_2si(d, d, e, MPFR_RNDN);
    double err = isfinite(y) ? fabs(mpfr_get_d(d, MPFR_RNDA)) : INFINITY;
    if (err > worst) { worst = err; worst_at = x; }
    if (!(err <= ldexp(1, p)) && ext_nbad++ < 40)
      printf("BAD %s %s: %a gives %a, error %.4g\n", name, ext_mname[m], x, y, err);
  }
  mpfr_clears(v, d, a, (mpfr_ptr)0);
}

/* The double next to the zero between -n - 1 and -n, and its neighbours. */
static void zeros(long n) {
  mpfr_t a, v;
  mpfr_inits2(120, a, v, (mpfr_ptr)0);
  double lo = -(double)n - 1, hi = -(double)n;
  for (;;) {
    double c = lo + (hi - lo) / 2;
    if (c <= lo || c >= hi) break;
    mpfr_set_d(a, c, MPFR_RNDN);
    ref(v, a);
    if (mpfr_sgn(v) < 0) lo = c; else hi = c;
  }
  double x = lo;
  for (int i = 0; i < 6; i++) x = nextafter(x, -INFINITY);
  for (int i = 0; i < 12; i++, x = nextafter(x, INFINITY))
    if (x > -(double)n - 1 && x < -(double)n) neg(mathri_digamma_p0a, "digamma_p0a (zero)", 0, x);
  float fx = (float)lo;
  for (int i = 0; i < 3; i++) fx = nextafterf(fx, -INFINITY);
  for (int i = 0; i < 6; i++, fx = nextafterf(fx, INFINITY)) {
    if (!(fx > -(double)n - 1 && fx < -(double)n)) continue;
    mpfr_set_d(a, fx, MPFR_RNDN);
    ref(v, a);
    EXT_MODES(volatile float y = mathri_digammaf_p0(fx); fesetround(FE_TONEAREST);
              ext_one("digammaf_p0 (zero)", 32, 0, ext_m, fx, 0, y, v))
  }
  mpfr_clears(a, v, (mpfr_ptr)0);
}

static void reference(void) {
  mpfr_t x, y, a, b;
  mpfr_inits2(200, x, y, a, b, (mpfr_ptr)0);
  for (int i = 0; i < 2000; i++) {
    double u = ext_input(64, i, -300, 300);
    if (u == floor(u)) continue;
    mpfr_set_d(x, u, MPFR_RNDN);
    mpfr_add_ui(y, x, 1, MPFR_RNDN);
    ref(a, x);
    ref(b, y);
    mpfr_sub(b, b, a, MPFR_RNDN);
    mpfr_mul(b, b, x, MPFR_RNDN);
    mpfr_sub_ui(b, b, 1, MPFR_RNDN);
    ext_n++;
    if (fabs(mpfr_get_d(b, MPFR_RNDN)) > 0x1p-120 && ext_nbad++ < 40) printf("BAD reference at %a\n", u);
  }
  mpfr_clears(x, y, a, b, (mpfr_ptr)0);
}

int main(void) {
  reference();
  EXT1(32, mathri_digammaf_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT1(32, mathri_digammaf_p0, ref, 0, 0x1p-149, 40, 60000);
  EXT1(32, mathri_digammaf_p0, ref, 0, 1.4616, 1.4617, 4000);
  EXT1(32, mathri_digammaf_p0, ref, 0, -40, 0, 60000);
  EXT1(32, mathri_digammaf_p0, ref, 0, -8388608, -30, 40000);
  EXT1(32, mathri_digammaf_p1, ref, 1, -8, 8, 5000);
  EXT1(64, mathri_digamma_p0a, ref, 0, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  EXT1(64, mathri_digamma_p0a, ref, 0, 0x1p-70, 1, 20000);
  EXT1(64, mathri_digamma_p0a, ref, 0, 1, 20, 60000);
  EXT1(64, mathri_digamma_p0a, ref, 0, 0x1.762d86356be3fp0 - 0x1p-20, 0x1.762d86356be3fp0 + 0x1p-20, 10000);
  EXT1(64, mathri_digamma_p0a, ref, 0, 0x1.762d86356be3fp0 - 0x1p-48, 0x1.762d86356be3fp0 + 0x1p-48, 64);
  EXT1(64, mathri_digamma_p1a, ref, 1, 1, 8, 5000);
  for (long i = 0; i < 60000; i++) neg(mathri_digamma_p0a, "digamma_p0a", 0, ext_input(64, i, -20, 0));
  for (long i = 0; i < 40000; i++) neg(mathri_digamma_p0a, "digamma_p0a", 0, ext_input(64, i, -0x1p53, -14));
  for (long i = 0; i < 10000; i++) neg(mathri_digamma_p0a, "digamma_p0a", 0, ext_input(64, i, -1, -0x1p-1074));
  for (long i = 0; i < 1000; i++) neg(mathri_digamma_p1a, "digamma_p1a", 1, ext_input(64, i, -20, 0));
  for (long n = 0; n < 200; n++) zeros(n);
  for (long i = 0; i < 100; i++) zeros((long)(ext_next() % 8000000));
  neg(mathri_digamma_p0a, "digamma_p0a", 0, -0x1.0b2f02p+6);
  printf("digamma_p0a at x < 0: worst %.4f (ulp or 2^-53) at %a\n", worst, worst_at);
  EXT_BITS(mathri_digammaf_p0(0.0f), -INFINITY);
  EXT_BITS(mathri_digammaf_p0(-0.0f), INFINITY);
  EXT_BITS(mathri_digammaf_p0(-3.0f), NAN);
  EXT_BITS(mathri_digammaf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_digammaf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_digammaf_p0(NAN), NAN);
  EXT_BITS(mathri_digamma_p0a(0.0), -INFINITY);
  EXT_BITS(mathri_digamma_p0a(-0.0), INFINITY);
  EXT_BITS(mathri_digamma_p0a(-1.0), NAN);
  EXT_BITS(mathri_digamma_p0a(-0x1p60), NAN);
  EXT_BITS(mathri_digamma_p0a(INFINITY), INFINITY);
  EXT_BITS(mathri_digamma_p0a(-INFINITY), NAN);
  EXT_BITS(mathri_digamma_p0a(NAN), NAN);
  EXTSAME1_32(mathri_digammaf_p0, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXTSAME1_32(mathri_digammaf_p0, -40, 40, 100000);
  EXTSAME1_64(mathri_digamma_p0a, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  EXTSAME1_64(mathri_digamma_p0a, -40, 40, 100000);
  return ext_done();
}
