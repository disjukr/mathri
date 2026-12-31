/* gamma_p_invf and gamma_q_invf, the x with P(a, x) = p or Q(a, x) = p, against MPFR (tests/ext.h). */
#include "ext_gammainc.h"

/* The root, by Newton's method on the logarithm of the smaller of P and Q as a function of log x. It starts from the program's result, for a
   large a from the normal distribution, but ends only at a root, of which there is one: where it does not settle the answer is -1, which no result agrees with. */
static void inverse(mpfr_t y, const mpfr_t a, const mpfr_t p, int q) {
  mpfr_t m, l, x, f, d, t, lg;
  float w = q ? mathri_gamma_q_invf_p0(mpfr_get_flt(a, MPFR_RNDN), mpfr_get_flt(p, MPFR_RNDN))
              : mathri_gamma_p_invf_p0(mpfr_get_flt(a, MPFR_RNDN), mpfr_get_flt(p, MPFR_RNDN));
  mpfr_inits2(400, m, l, x, f, d, t, lg, (mpfr_ptr)0);
  if (mpfr_cmp_d(p, 0.5) > 0) { mpfr_ui_sub(m, 1, p, MPFR_RNDN); q = !q; } else mpfr_set(m, p, MPFR_RNDN);
  mpfr_add_ui(t, a, 1, MPFR_RNDN);
  mpfr_lngamma(lg, t, MPFR_RNDN);                                     /* log Gamma(a+1) */
  if (q) mpfr_ui_sub(t, 1, m, MPFR_RNDN); else mpfr_set(t, m, MPFR_RNDN);
  mpfr_log(l, t, MPFR_RNDN); mpfr_add(l, l, lg, MPFR_RNDN); mpfr_div(l, l, a, MPFR_RNDN);
  if (mpfr_cmp_si(l, -300) < 0) {                                    /* x = (P Gamma(a+1))^(1/a) (1 + O(x)) */
    if (mpfr_cmp_si(l, -1000000) < 0) mpfr_set_si(l, -1000000, MPFR_RNDN);
    mpfr_exp(y, l, MPFR_RNDN);
  } else {
    int ok = 0;
    if (mpfr_cmp_ui(a, 1000000) > 0) {                               /* the width sqrt(a) may be below an ulp of a: a -+ sqrt(-2 a log(m)) */
      mpfr_log(t, m, MPFR_RNDN); mpfr_mul_si(t, t, -2, MPFR_RNDN); mpfr_mul(t, t, a, MPFR_RNDN); mpfr_sqrt(t, t, MPFR_RNDN);
      if (q) mpfr_add(t, a, t, MPFR_RNDN); else mpfr_sub(t, a, t, MPFR_RNDN);
      mpfr_log(l, t, MPFR_RNDN);
    } else if (w > 0 && isfinite(w)) { mpfr_set_d(l, w, MPFR_RNDN); mpfr_log(l, l, MPFR_RNDN); }
    for (int i = 0; i < 12 && !ok; i++) {
      mpfr_exp(x, l, MPFR_RNDN);
      both(f, a, x, q);
      mpfr_mul(d, a, l, MPFR_RNDN); mpfr_sub(d, d, x, MPFR_RNDN); mpfr_sub(d, d, lg, MPFR_RNDN);
      mpfr_exp(d, d, MPFR_RNDN); mpfr_mul(d, d, a, MPFR_RNDN); mpfr_div(d, d, f, MPFR_RNDN);        /* |d log F/d log x| */
      mpfr_div(t, f, m, MPFR_RNDN); mpfr_log(t, t, MPFR_RNDN); mpfr_div(t, t, d, MPFR_RNDN);
      if (q) mpfr_add(l, l, t, MPFR_RNDN); else mpfr_sub(l, l, t, MPFR_RNDN);
      ok = mpfr_zero_p(t) || (mpfr_number_p(t) && mpfr_get_exp(t) < -60);
    }
    if (ok) mpfr_exp(y, l, MPFR_RNDN); else mpfr_set_si(y, -1, MPFR_RNDN);
  }
  mpfr_clears(m, l, x, f, d, t, lg, (mpfr_ptr)0);
}
static void ref_p(mpfr_t y, const mpfr_t a, const mpfr_t p) { inverse(y, a, p, 0); }
static void ref_q(mpfr_t y, const mpfr_t a, const mpfr_t p) { inverse(y, a, p, 1); }

#define BOTH(l1, h1, l2, h2, n) \
  EXT2(32, mathri_gamma_p_invf_p0, ref_p, 0, l1, h1, l2, h2, n); \
  EXT2(32, mathri_gamma_q_invf_p0, ref_q, 0, l1, h1, l2, h2, n)
#define ENDS(a, p, x, y) \
  EXT_BITS(mathri_gamma_p_invf_p0(a, p), x); \
  EXT_BITS(mathri_gamma_q_invf_p0(a, p), y)

/* p one of some words below 1 (its logarithm to 1 uniform), and one near a bound of the paths: p = 1/2, Q = Gamma(a, a+1)/Gamma(a) for a < 1. */
static void near32(double lo, double hi, long n) {
  mpfr_t a, x, y;
  mpfr_inits2(64, a, x, (mpfr_ptr)0); mpfr_init2(y, 400);
  for (long i = 0; i < n; i++) {
    volatile float A = (float)ext_input(32, 2 * i, lo, hi);
    double u = (double)(ext_next() >> 11) * 0x1p-53;
    double b = A < 1 ? A * (0.21833 + A * (-0.12521 + A * 0.0427)) : 0.5;
    volatile float X = i % 4 == 0 ? (float)(1 - exp2(-24 * u)) : i % 4 == 1 ? (float)(b * (1 + (u - 0.5) * 0x1p-8)) : i % 4 == 2 ? (float)(A * u) :
      ext_f32(0x3f000000u + (uint32_t)(ext_next() % 9) - 4);
    if (!(X > 0) || !(X < 1)) continue;
    mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
    ref_p(y, a, x);
    EXT_MODES(volatile float w = mathri_gamma_p_invf_p0(A, X); fesetround(FE_TONEAREST); ext_one("mathri_gamma_p_invf_p0", 32, 0, ext_m, A, X, w, y))
    ref_q(y, a, x);
    EXT_MODES(volatile float w = mathri_gamma_q_invf_p0(A, X); fesetround(FE_TONEAREST); ext_one("mathri_gamma_q_invf_p0", 32, 0, ext_m, A, X, w, y))
  }
  mpfr_clears(a, x, y, (mpfr_ptr)0);
}

int main(void) {
  const float inf = INFINITY, top = 0x1.fffffep127f, sub = 0x1p-149f, one = 0x1.fffffep-1f;
  big = 20000;   /* where tests/ext_gammainc.c compares the integral with the series */
  BOTH(0x1p-149, top, sub, one, 4000);
  BOTH(0x1p-20, 1, sub, one, 4000);
  BOTH(0x1p-6, 1, 0x1p-12, one, 4000);
  BOTH(1, 2, sub, one, 3000);
  BOTH(2, 4, sub, one, 3000);
  BOTH(4, 8, sub, one, 3000);
  BOTH(8, 12, sub, one, 3000);
  BOTH(12, 16, sub, one, 3000);
  BOTH(16, 100, sub, one, 4000);
  BOTH(100, 100000, sub, one, 1500);
  BOTH(100000, 0x1p60, sub, one, 1000);
  BOTH(0x1p50, top, sub, one, 500);
  near32(0x1p-149, 1, 4000);
  near32(0x1p-10, 1, 6000);
  near32(1, 32, 6000);
  near32(16, 100000, 1000);
  near32(100000, top, 500);
  EXT2(32, mathri_gamma_p_invf_p1, ref_p, 1, 0.01, 90, 0.01, 0.99, 500);
  EXT2(32, mathri_gamma_q_invf_p1, ref_q, 1, 0.01, 90, 0.01, 0.99, 500);
  for (int i = 0; i < 4; i++) {
    const float a[4] = {sub, 0.75f, 20.0f, top};
    ENDS(a[i], 0.0f, 0.0f, inf);
    ENDS(a[i], -0.0f, 0.0f, inf);
    ENDS(a[i], 1.0f, inf, 0.0f);
    ENDS(a[i], 0x1.000002p0f, NAN, NAN);
    ENDS(a[i], -sub, NAN, NAN);
    ENDS(a[i], -1.0f, NAN, NAN);
    ENDS(a[i], inf, NAN, NAN);
    ENDS(a[i], -inf, NAN, NAN);
    ENDS(a[i], NAN, NAN, NAN);
  }
  for (int i = 0; i < 6; i++) {
    const float a[6] = {0.0f, -0.0f, -sub, -2.0f, inf, -inf};
    ENDS(a[i], 0.5f, NAN, NAN);
    ENDS(a[i], 0.0f, NAN, NAN);
    ENDS(a[i], 1.0f, NAN, NAN);
    ENDS(a[i], NAN, NAN, NAN);
  }
  ENDS(NAN, 0.5f, NAN, NAN);
  ENDS(NAN, 0.0f, NAN, NAN);
  /* the SPMD versions run the same program: the same results as the scalar one */
#define SAME(l1, h1, l2, h2) \
  EXTSAME2_32(mathri_gamma_p_invf_p0, l1, h1, l2, h2, 100000); \
  EXTSAME2_32(mathri_gamma_q_invf_p0, l1, h1, l2, h2, 100000)
  SAME(-top, top, -top, top);
  SAME(sub, top, sub, one);
  SAME(0.01, 100, sub, one);
  SAME(0.01, 2, 0.001, one);
  return ext_done();
}
