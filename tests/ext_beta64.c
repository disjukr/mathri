/* The binary64 beta, B(a, b) = Gamma(a) Gamma(b)/Gamma(a + b), against MPFR (tests/ext.h). */
#include "ext.h"

/* For a, b > 0: exp of the difference of the logarithms of Gamma, whose size (at most 2^11 max(a, b)) costs that
   many bits. */
static void ref(mpfr_t y, const mpfr_t a, const mpfr_t b) {
  mpfr_t s, t, u;
  long e = mpfr_get_exp(a) > mpfr_get_exp(b) ? mpfr_get_exp(a) : mpfr_get_exp(b);
  mpfr_inits2(180 + (e > 0 ? e : 0), s, t, u, (mpfr_ptr)0);
  mpfr_add(s, a, b, MPFR_RNDN);
  mpfr_lngamma(s, s, MPFR_RNDN);
  mpfr_lngamma(t, a, MPFR_RNDN);
  mpfr_lngamma(u, b, MPFR_RNDN);
  mpfr_sub(t, t, s, MPFR_RNDN);
  mpfr_add(t, t, u, MPFR_RNDN);
  mpfr_exp(y, t, MPFR_RNDN);
  mpfr_clears(s, t, u, (mpfr_ptr)0);
}

/* The error in RN, for the report. */
static double worst, worst_a, worst_b;
static void one(double a, double b) {
  mpfr_t x, y, v;
  mpfr_inits2(64, x, y, (mpfr_ptr)0);
  mpfr_init2(v, 160);
  mpfr_set_d(x, a, MPFR_RNDN); mpfr_set_d(y, b, MPFR_RNDN);
  ref(v, x, y);
  volatile double va = a, vb = b;
  EXT_MODES(volatile double r = mathri_beta_p0(va, vb); fesetround(FE_TONEAREST);
            ext_one("mathri_beta_p0", 64, 0, ext_m, a, b, r, v);
            if (ext_m == 0 && isfinite(r) && r > 0x1p-1000) {
              long e = (long)mpfr_get_exp(v) - 53;
              mpfr_sub_d(v, v, r, MPFR_RNDN);
              double d = fabs(ldexp(mpfr_get_d(v, MPFR_RNDA), (int)-e));
              if (d > worst) { worst = d; worst_a = a; worst_b = b; }
              mpfr_add_d(v, v, r, MPFR_RNDN);
            })
  mpfr_clears(x, y, v, (mpfr_ptr)0);
}
static void box(double l1, double h1, double l2, double h2, long n) {
  for (long i = 0; i < n; i++) {
    double a = ext_input(64, i, l1, h1), b = ext_input(64, i < 2 ? i : 2 + (long)(ext_next() >> 2), l2, h2);
    if (i & 1) one(a, b); else one(b, a);
  }
}

int main(void) {
  const double inf = INFINITY, top = 0x1.fffffffffffffp1023, sub = 0x1p-1074;
  box(sub, top, sub, top, 30000);
  box(0x1p-20, 20, 0x1p-20, 20, 40000);
  box(0.5, 2, 0.5, 2, 20000);
  box(1, 16, 1, 16, 20000);
  box(15.9, 16.1, 0x1p-70, 40, 10000);           /* the bound of the asymptotic part */
  box(16, 2000, 0x1p-10, 2000, 30000);
  box(16, 0x1p60, 0x1p-70, 20, 30000);
  box(0x1p60, top, 0x1p-70, 1, 20000);           /* large a: B(a, b) near 1/b and far from it */
  box(0x1p-72, 0x1p-68, 0x1p-72, top, 20000);    /* the bound of the tiny b */
  box(sub, 0x1p-1000, sub, 1, 20000);
  box(sub, 0x1p-1020, sub, 0x1p-1020, 20000);    /* overflow */
  box(0x1p-203, 0x1p-197, 0x1p-203, 0x1p-120, 10000);
  box(500, 560, 500, 560, 20000);                /* underflow */
  box(2000, 2100, 2000, 1e5, 5000);
  EXT2(64, mathri_beta_p1, ref, 1, 0.01, 90, 0.01, 90, 1000);
  printf("beta_p0 in RN: worst %.4f ulp at (%a, %a)\n", worst, worst_a, worst_b);
#define T(a, b, w) EXT_BITS(mathri_beta_p0(a, b), w); EXT_BITS(mathri_beta_p0(b, a), w)
  T(0.0, 0.0, inf); T(-0.0, 0.0, inf); T(-0.0, sub, inf); T(top, -0.0, inf); T(1.0, 0.0, inf);
  T(inf, 0.0, NAN); T(-0.0, inf, NAN);
  T(inf, inf, 0.0); T(inf, sub, 0.0); T(top, inf, 0.0); T(top, top, 0.0);
  T(-1.5, 2.0, NAN); T(2.0, -sub, NAN); T(-inf, 2.0, NAN); T(inf, -inf, NAN); T(0.0, -1.0, NAN); T(-top, inf, NAN);
  T(NAN, 1.0, NAN); T(inf, NAN, NAN); T(0.0, NAN, NAN); T(NAN, -1.0, NAN);
  T(1.0, 1.0, 1.0); T(1.0, 2.0, 0.5); T(sub, sub, inf); T(sub, 1.0, inf); T(0x1p-1022, 1.0, 0x1p1022);
  EXTSAME2_64(mathri_beta_p0, 0x1p-1074, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000);
  EXTSAME2_64(mathri_beta_p0, -1, 40, 0x1p-20, 40, 100000);
  EXTSAME2_64(mathri_beta_p0, 400, 600, 400, 600, 50000);
  return ext_done();
}
