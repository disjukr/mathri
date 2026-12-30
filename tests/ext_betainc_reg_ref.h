/* I_x(a, b) = (integral of t^(a-1) (1-t)^(b-1) from 0 to x)/B(a, b) by MPFR, for tests/ext_betainc_reg.c and
 * tests/ext_betainc_reg64.c: finite positive a, b of binary64 and 0 < x < 1. `self` compares its two ways. */
#ifndef MATHRI_TESTS_EXT_BETAINC_REG_REF_H
#define MATHRI_TESTS_EXT_BETAINC_REG_REF_H
#include "ext.h"

/* The largest precision of the results: 1 - I may be as small as the smallest parameter, 2^-1074. */
#define BI_MAX 1340

static double bi_big = 3000; /* the integral from this x (a+b) on */
static long bi_prec;         /* that of the results */

/* The bits that the logarithms lose for parameters of the size of r. */
static long bi_lost(const mpfr_t r) { return mpfr_get_exp(r) > 0 ? mpfr_get_exp(r) : 0; }

/* x^a (1-x)^b/B(a, b), for x <= 1/2. */
static void bi_density(mpfr_t d, const mpfr_t a, const mpfr_t b, const mpfr_t x) {
  mpfr_t s, t, e;
  mpfr_init2(s, 64); mpfr_add(s, a, b, MPFR_RNDU);
  long p = bi_prec + 60 + bi_lost(s);
  mpfr_set_prec(s, p); mpfr_inits2(p, t, e, (mpfr_ptr)0);
  mpfr_log(e, x, MPFR_RNDN); mpfr_mul(e, e, a, MPFR_RNDN);
  mpfr_neg(t, x, MPFR_RNDN); mpfr_log1p(t, t, MPFR_RNDN); mpfr_mul(t, t, b, MPFR_RNDN); mpfr_add(e, e, t, MPFR_RNDN);
  mpfr_add(s, a, b, MPFR_RNDN); mpfr_lngamma(t, s, MPFR_RNDN); mpfr_add(e, e, t, MPFR_RNDN);
  /* Gamma(z) = Gamma(1+z)/z: exact near 0 */
  mpfr_add_ui(s, a, 1, MPFR_RNDN); mpfr_lngamma(t, s, MPFR_RNDN); mpfr_sub(e, e, t, MPFR_RNDN);
  mpfr_add_ui(s, b, 1, MPFR_RNDN); mpfr_lngamma(t, s, MPFR_RNDN); mpfr_sub(e, e, t, MPFR_RNDN);
  mpfr_exp(d, e, MPFR_RNDN);
  mpfr_mul(d, d, a, MPFR_RNDN); mpfr_mul(d, d, b, MPFR_RNDN);
  mpfr_clears(s, t, e, (mpfr_ptr)0);
}

/* I by its series x^a y^b/(a B) (1 + x (a+b)/(a+1) + x^2 (a+b)(a+b+1)/((a+1)(a+2)) + ...), whose terms are positive. */
static void bi_series(mpfr_t p, const mpfr_t a, const mpfr_t b, const mpfr_t x) {
  mpfr_t d, s, t, k, r, q;
  mpfr_inits2(bi_prec, d, s, t, k, r, (mpfr_ptr)0); mpfr_init2(q, 53);
  bi_density(d, a, b, x);
  mpfr_div(d, d, a, MPFR_RNDN);
  mpfr_add(r, a, b, MPFR_RNDN); mpfr_add_ui(k, a, 1, MPFR_RNDN);
  mpfr_set_ui(s, 1, MPFR_RNDN); mpfr_set_ui(t, 1, MPFR_RNDN);
  for (;;) {
    if (mpfr_get_exp(t) < mpfr_get_exp(s) - bi_prec) {
      mpfr_mul(q, x, r, MPFR_RNDN); mpfr_div(q, q, k, MPFR_RNDN);
      if (mpfr_cmp_d(q, 0.9) < 0) break;
    }
    mpfr_mul(t, t, x, MPFR_RNDN); mpfr_mul(t, t, r, MPFR_RNDN); mpfr_div(t, t, k, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
    mpfr_add_ui(r, r, 1, MPFR_RNDN); mpfr_add_ui(k, k, 1, MPFR_RNDN);
  }
  mpfr_mul(p, d, s, MPFR_RNDN);
  mpfr_clears(d, s, t, k, r, q, (mpfr_ptr)0);
}

/* The nodes 1/(1 + exp(-pi sinh h)) and the weights pi/2 cosh h/(1 + cosh(pi sinh h)) of the tanh-sinh rule, h = i/64. */
enum { BI_N = 4 * 64, BI_NODE = 2700 };
static mpfr_t bi_node[2 * BI_N + 1], bi_weight[2 * BI_N + 1];
static void bi_nodes(void) {
  static int done;
  if (done) return;
  done = 1;
  mpfr_t u, v, w;
  mpfr_inits2(BI_NODE, u, v, w, (mpfr_ptr)0);
  for (int i = 0; i <= 2 * BI_N; i++) {
    mpfr_ptr s = bi_node[i], t = bi_weight[i];
    mpfr_init2(s, BI_NODE); mpfr_init2(t, 200);
    mpfr_set_d(u, (i - BI_N) / 64.0, MPFR_RNDN); mpfr_sinh_cosh(v, w, u, MPFR_RNDN);
    mpfr_const_pi(u, MPFR_RNDN); mpfr_mul(v, v, u, MPFR_RNDN); mpfr_mul(w, w, u, MPFR_RNDN);
    mpfr_neg(s, v, MPFR_RNDN); mpfr_exp(s, s, MPFR_RNDN); mpfr_add_ui(s, s, 1, MPFR_RNDN); mpfr_ui_div(s, 1, s, MPFR_RNDN);
    mpfr_cosh(v, v, MPFR_RNDN); mpfr_add_ui(v, v, 1, MPFR_RNDN); mpfr_div(t, w, v, MPFR_RNDN); mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  }
  mpfr_clears(u, v, w, (mpfr_ptr)0);
}

/* The integral from x away from the mode, for a large x (a + b): I (returns 1) or 1 - I (returns 0), by the tanh-sinh rule over 90
   of the lengths in which the integrand falls, or up to 0 or 1; what lies beyond is below 2^-120 of it. */
static int bi_integral(mpfr_t p, const mpfr_t a, const mpfr_t b, const mpfr_t x) {
  mpfr_t d, y, a1, b1, g, h, l, v, s, t, sum;
  bi_nodes();
  mpfr_init2(t, 64); mpfr_add(t, a, b, MPFR_RNDU);
  /* the exponent is a difference of terms up to (a+b)^(1/2) */
  long W = 260 + bi_lost(t);
  mpfr_set_prec(t, W);
  mpfr_inits2(W, y, a1, b1, g, h, l, s, (mpfr_ptr)0);
  mpfr_inits2(200, d, v, sum, (mpfr_ptr)0);
  mpfr_ui_sub(y, 1, x, MPFR_RNDN);
  mpfr_sub_ui(a1, a, 1, MPFR_RNDN); mpfr_sub_ui(b1, b, 1, MPFR_RNDN);
  /* the slope and the curvature of -log of the integrand */
  mpfr_div(g, a1, x, MPFR_RNDN); mpfr_div(t, b1, y, MPFR_RNDN); mpfr_sub(g, g, t, MPFR_RNDN);
  mpfr_div(t, t, y, MPFR_RNDN); mpfr_div(h, a1, x, MPFR_RNDN); mpfr_div(h, h, x, MPFR_RNDN); mpfr_add(h, h, t, MPFR_RNDN);
  int low = mpfr_sgn(g) > 0;
  long keep = bi_prec; bi_prec = 200; bi_density(d, a, b, x); bi_prec = keep;
  mpfr_set_ui(sum, 0, MPFR_RNDN);
  /* far from the mode it is nothing beside 2^-1074 or 1 */
  if (mpfr_zero_p(d) || mpfr_get_exp(d) < -4000) goto end;
  mpfr_abs(g, g, MPFR_RNDN);
  mpfr_set(l, low ? x : y, MPFR_RNDN); mpfr_div_ui(l, l, 90, MPFR_RNDN);
  if (mpfr_sgn(g) > 0) { mpfr_ui_div(t, 1, g, MPFR_RNDN); if (mpfr_cmp(t, l) < 0) mpfr_set(l, t, MPFR_RNDN); }
  if (mpfr_sgn(h) > 0) { mpfr_rec_sqrt(t, h, MPFR_RNDN); if (mpfr_cmp(t, l) < 0) mpfr_set(l, t, MPFR_RNDN); }
  mpfr_mul_ui(l, l, 90, MPFR_RNDN);
  for (int i = 0; i <= 2 * BI_N; i++) {
    mpfr_mul(s, bi_node[i], l, MPFR_RNDN);
    if (low) mpfr_neg(s, s, MPFR_RNDN);
    /* (1 + s/x)^(a-1) (1 - s/y)^(b-1) */
    mpfr_div(t, s, x, MPFR_RNDN); if (mpfr_cmp_si(t, -1) <= 0) continue;
    mpfr_log1p(t, t, MPFR_RNDN); mpfr_mul(g, t, a1, MPFR_RNDN);
    mpfr_div(t, s, y, MPFR_RNDN); mpfr_neg(t, t, MPFR_RNDN); if (mpfr_cmp_si(t, -1) <= 0) continue;
    mpfr_log1p(t, t, MPFR_RNDN); mpfr_mul(t, t, b1, MPFR_RNDN); mpfr_add(g, g, t, MPFR_RNDN);
    mpfr_exp(v, g, MPFR_RNDN); mpfr_mul(v, v, bi_weight[i], MPFR_RNDN); mpfr_add(sum, sum, v, MPFR_RNDN);
  }
  mpfr_div_2ui(sum, sum, 6, MPFR_RNDN);
  mpfr_mul(sum, sum, l, MPFR_RNDN); mpfr_div(sum, sum, x, MPFR_RNDN); mpfr_div(sum, sum, y, MPFR_RNDN);
end:
  mpfr_mul(p, sum, d, MPFR_RNDN);
  mpfr_clears(d, y, a1, b1, g, h, l, v, s, t, sum, (mpfr_ptr)0);
  return low;
}

/* I_x(a, b), relatively to 2^-100, or to 2^-1180 where it is less than 2^-1080. */
static void bi_ref(mpfr_t v, const mpfr_t a, const mpfr_t b, const mpfr_t x) {
  mpfr_t p, y, r;
  mpfr_inits2(BI_MAX, p, r, (mpfr_ptr)0); mpfr_init2(y, 64);
  /* with the smaller of x and 1 - x, exact then: I_x(a, b) = 1 - I_y(b, a) */
  int sw = mpfr_cmp_d(x, 0.5) > 0;
  if (sw) mpfr_ui_sub(y, 1, x, MPFR_RNDN);
  mpfr_srcptr A = sw ? b : a, B = sw ? a : b, X = sw ? y : x;
  mpfr_add(r, a, b, MPFR_RNDN); mpfr_mul(r, r, X, MPFR_RNDN);
  int far = mpfr_cmp_d(r, bi_big) >= 0;
  for (bi_prec = 300;; bi_prec = BI_MAX) {
    int is = far ? bi_integral(p, A, B, X) : (bi_series(p, A, B, X), 1);
    if (is == sw) mpfr_ui_sub(p, 1, p, MPFR_RNDN);
    /* a small 1 - I needs more; the integral is always of the small one of the two */
    if (is != sw || far || bi_prec == BI_MAX || (!mpfr_zero_p(p) && mpfr_get_exp(p) > -150)) break;
  }
  mpfr_set(v, p, MPFR_RNDN);
  mpfr_clears(p, y, r, (mpfr_ptr)0);
}

static double unif(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
/* From lo to hi, every exponent alike. */
static double lud(double lo, double hi) { double t = log2(lo) + unif() * (log2(hi) - log2(lo)); return exp2(t / 2) * exp2(t / 2); }

/* The two ways against each other, for a + b up to 30 000 and, by `big`, a few up to 2^big. */
static void bi_self(int n) {
  mpfr_t a, b, x, y, z;
  mpfr_inits2(400, a, b, x, y, z, (mpfr_ptr)0);
  double keep = bi_big;
  for (int i = 0; i < n; i++) {
    double A = lud(3000, 30000), B = lud(i & 1 ? 1e-3 : 3000, 30000), m = A / (A + B), X = m + (unif() - 0.5) * 40 * sqrt(m * (1 - m) / (A + B));
    if (i % 3 == 0) { B = lud(1e6, 1e300); A = lud(1e-3, 6000); X = A / B * lud(0.5, 8); if (X * (A + B) < 3000 || X * (A + B) > 20000) continue; }
    if (!(X > 0 && X < 1)) continue;
    mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(b, B, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
    bi_big = 1e9; bi_ref(y, a, b, x); bi_big = 1; bi_ref(z, a, b, x); bi_big = keep;
    mpfr_sub(z, z, y, MPFR_RNDN); mpfr_div(z, z, y, MPFR_RNDN);
    ext_n++;
    if (!(fabs(mpfr_get_d(z, MPFR_RNDN)) < 0x1p-90) && ext_nbad++ < 40)
      printf("BAD reference (%a, %a, %a): %g\n", A, B, X, mpfr_get_d(z, MPFR_RNDN));
  }
  mpfr_clears(a, b, x, y, z, (mpfr_ptr)0);
}
#endif
