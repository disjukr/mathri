/* fresnel_s and fresnel_c in binary64 (docs/fresnel.md) against MPFR, tests/ext.h. The reference is written from the
 * definition. With k = pi/2, S(x) = sum (-1)^n k^(2n+1) x^(4n+3)/((2n+1)!(4n+3)) and
 * C(x) = sum (-1)^n k^(2n) x^(4n+1)/((2n)!(4n+1)) for |x| < 12, where the largest term is about e^(k x^2) < 2^327: the
 * temporaries have 1000 bits. From 12 on, the asymptotic series of the auxiliary functions
 * f = 1/(pi x)*(1 - 3/w + 105/w^2 - ...) and g = 1/(pi^2 x^3)*(1 - 15/w + ...), w = (pi x^2)^2, up to their least term,
 * below 2^-300, or to 2^-1000 of the first. */
#include "ext.h"

static void ref_f(mpfr_t y, const mpfr_t x0, int c) {
  int sg = mpfr_sgn(x0);
  if (!sg) { mpfr_set(y, x0, MPFR_RNDN); return; }
  mpfr_t x, k, z, t, u, s, f, g;
  mpfr_inits2(1000, x, k, z, t, u, s, f, g, (mpfr_ptr)0);
  mpfr_abs(x, x0, MPFR_RNDN);
  mpfr_const_pi(k, MPFR_RNDN);
  mpfr_div_2ui(k, k, 1, MPFR_RNDN);
  mpfr_sqr(z, x, MPFR_RNDN);
  mpfr_mul(z, z, k, MPFR_RNDN); /* theta = k x^2, rounded only here */
  if (mpfr_cmp_ui(x, 12) < 0) {
    mpfr_set(t, x, MPFR_RNDN); /* x theta^m/m! */
    mpfr_set_zero(s, 1);
    for (unsigned long m = 0;; m++) {
      if (m) { mpfr_mul(t, t, z, MPFR_RNDN); mpfr_div_ui(t, t, m, MPFR_RNDN); }
      if ((int)(m & 1) != c) { /* odd m for S, even for C */
        mpfr_div_ui(u, t, 2 * m + 1, MPFR_RNDN);
        if (m & 2) mpfr_sub(s, s, u, MPFR_RNDN); else mpfr_add(s, s, u, MPFR_RNDN);
        if (mpfr_cmp_ui(z, m / 2) < 0 && mpfr_get_exp(u) < mpfr_get_exp(s) - 1000) break;
      }
    }
  } else if (mpfr_get_exp(x) > 420) {
    mpfr_set_ui_2exp(s, 1, -1, MPFR_RNDN); /* the rest is below 2^-420 */
  } else {
    mpfr_mul_2ui(u, z, 1, MPFR_RNDN); /* pi x^2 */
    mpfr_set_ui(t, 1, MPFR_RNDN);
    mpfr_set_ui(f, 1, MPFR_RNDN);
    mpfr_set_zero(g, 1);
    mpfr_exp_t last = 1;
    for (unsigned long m = 1;; m++) { /* t = (2m-1)!!/(pi x^2)^m */
      mpfr_mul_ui(t, t, 2 * m - 1, MPFR_RNDN);
      mpfr_div(t, t, u, MPFR_RNDN);
      if (mpfr_get_exp(t) < -1000 || (m > 8 && mpfr_get_exp(t) > last)) break;
      last = mpfr_get_exp(t);
      mpfr_ptr p = m & 1 ? g : f;
      if (m & 2) mpfr_sub(p, p, t, MPFR_RNDN); else mpfr_add(p, p, t, MPFR_RNDN);
    }
    mpfr_mul(t, x, k, MPFR_RNDN);
    mpfr_mul_2ui(t, t, 1, MPFR_RNDN); /* pi x */
    mpfr_div(f, f, t, MPFR_RNDN);
    mpfr_div(g, g, t, MPFR_RNDN);
    /* theta mod 2 pi through x^2 mod 4, both exact */
    mpfr_sqr(z, x, MPFR_RNDN);
    mpfr_set_ui(u, 4, MPFR_RNDN);
    mpfr_fmod(z, z, u, MPFR_RNDN);
    mpfr_mul(z, z, k, MPFR_RNDN);
    mpfr_sin_cos(t, u, z, MPFR_RNDN);
    if (c) { mpfr_mul(f, f, t, MPFR_RNDN); mpfr_mul(g, g, u, MPFR_RNDN); mpfr_sub(s, f, g, MPFR_RNDN); }
    else { mpfr_mul(f, f, u, MPFR_RNDN); mpfr_mul(g, g, t, MPFR_RNDN); mpfr_add(s, f, g, MPFR_RNDN); mpfr_neg(s, s, MPFR_RNDN); }
    mpfr_set_ui_2exp(t, 1, -1, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_set(y, s, MPFR_RNDN);
  if (sg < 0) mpfr_neg(y, y, MPFR_RNDN);
  mpfr_clears(x, k, z, t, u, s, f, g, (mpfr_ptr)0);
}
static void ref_s(mpfr_t y, const mpfr_t x) { ref_f(y, x, 0); }
static void ref_c(mpfr_t y, const mpfr_t x) { ref_f(y, x, 1); }

#define MAXD 0x1.fffffffffffffp1023

#define ALL(fn, ref) \
  EXT1V(64, fn, ref, 0, -8., 8., 20000); \
  EXT1V(64, fn, ref, 0, -1., 1., 20000); \
  EXT1V(64, fn, ref, 0, 5., 40., 20000); \
  EXT1V(64, fn, ref, 0, -0x1.8p21, 0x1.8p21, 20000); \
  EXT1V(64, fn, ref, 0, 0x1p20, 0x1p54, 20000); \
  EXT1V(64, fn, ref, 0, -MAXD, MAXD, 20000); \
  /* the ends of the ranges */ \
  EXT1(64, fn, ref, 0, 0x1.ffffffffffc00p-2, 0x1.0000000000200p-1, 2000); \
  EXT1(64, fn, ref, 0, 0x1.77ffffffffc00p2, 0x1.7800000000400p2, 2000); \
  EXT1(64, fn, ref, 0, 0x1.ffffffffffc00p20, 0x1.0000000000200p21, 2000); \
  EXT1(64, fn, ref, 0, 0x1.ffffffffffc00p52, 0x1.0000000000200p53, 2000); \
  EXT1(64, fn, ref, 0, 0x1p-41, 0x1p-39, 2000); \
  EXT1(64, fn, ref, 0, 0x1p-31, 0x1p-29, 2000); \
  EXT1(64, fn, ref, 0, 0x1p-362, 0x1p-338, 8000); \
  EXT1(64, fn, ref, 0, -0x1p-1021, 0x1p-1021, 4000); \
  EXT_BITS(fn(INFINITY), 0.5); EXT_BITS(fn(-INFINITY), -0.5); EXT_BITS(fn(0.0), 0.0); \
  EXT_BITS(fn(-0.0), -0.0); EXT_BITS(fn(NAN), NAN)

int main(void) {
  ALL(mathri_fresnel_s_p0, ref_s);
  ALL(mathri_fresnel_c_p0, ref_c);
  return ext_done();
}
