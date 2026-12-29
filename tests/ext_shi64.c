/* shi(x) = ∫₀ˣ sinh(t)/t dt in binary64, against Σ_k x^(2k+1)/((2k+1)(2k+1)!) in MPFR (positive terms). Beyond
 * |x| = 1000, where the result overflows by far, against ±2^2000. */
#include "ext.h"

static void ref_shi(mpfr_t y, const mpfr_t x) {
  mpfr_t a, p, s, t;
  if (mpfr_zero_p(x)) { mpfr_set(y, x, MPFR_RNDN); return; }
  mpfr_prec_t prec = mpfr_get_prec(y);
  mpfr_inits2(prec, a, p, s, t, (mpfr_ptr)0);
  if (mpfr_cmpabs(x, (mpfr_set_ui(t, 1000, MPFR_RNDN), t)) > 0) {
    mpfr_set_ui_2exp(y, 1, 2000, MPFR_RNDN);
    mpfr_setsign(y, y, mpfr_signbit(x), MPFR_RNDN);
  } else {
    mpfr_sqr(a, x, MPFR_RNDN);
    mpfr_set(p, x, MPFR_RNDN); /* x^(2k+1)/(2k+1)! */
    mpfr_set_zero(s, 1);
    for (int k = 0;; k++) {
      mpfr_div_ui(t, p, 2 * k + 1, MPFR_RNDN);
      mpfr_add(s, s, t, MPFR_RNDN);
      if (mpfr_cmp_ui(a, 4L * k * k) < 0 && mpfr_get_exp(t) < mpfr_get_exp(s) - (long)prec) break;
      mpfr_mul(p, p, a, MPFR_RNDN);
      mpfr_div_ui(p, p, (2 * k + 2) * (2 * k + 3), MPFR_RNDN);
    }
    mpfr_set(y, s, MPFR_RNDN);
  }
  mpfr_clears(a, p, s, t, (mpfr_ptr)0);
}

#define N 12000
#define MAXD 0x1.fffffffffffffp1023

int main(void) {
  EXT1V(64, mathri_shi_p0, ref_shi, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_shi_p0, ref_shi, 0, -1, 1, N);
  EXT1V(64, mathri_shi_p0, ref_shi, 0, -10, 10, 3 * N);
  EXT1V(64, mathri_shi_p0, ref_shi, 0, -30, 30, N);
  EXT1V(64, mathri_shi_p0, ref_shi, 0, 20, 720, N);
  EXT1V(64, mathri_shi_p0, ref_shi, 0, -720, -20, N);
  EXT1V(64, mathri_shi_p0, ref_shi, 0, 716.5, 718.5, N / 8);
  EXT1V(64, mathri_shi_p1, ref_shi, 1, -10, 10, 5000);
  /* the ends of the intervals and of the ranges */
  for (int j = 0; j <= 80; j++) {
    double w = ldexp(16 + (j & 15), (j >> 4) - 6);
    EXT1(64, mathri_shi_p0, ref_shi, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
    EXT1(64, mathri_shi_p0, ref_shi, 0, nextafter(-w, -INFINITY), nextafter(-w, 0), 6);
  }
  for (int k = 32; k <= 88; k++) {
    double w = k / 4.0 + 0.125;
    EXT1(64, mathri_shi_p0, ref_shi, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
  }
  static const double w[] = {0x1p-1074, 0x1p-1022, 0x1p-27, 22, 718, 1024};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    EXT1(64, mathri_shi_p0, ref_shi, 0, nextafter(w[i], 0), nextafter(w[i], INFINITY), 6);
    EXT1(64, mathri_shi_p0, ref_shi, 0, nextafter(-w[i], -INFINITY), nextafter(-w[i], 0), 6);
  }
  EXT_BITS(mathri_shi_p0(NAN), NAN);
  EXT_BITS(mathri_shi_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_shi_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_shi_p0(0.0), 0.0);
  EXT_BITS(mathri_shi_p0(-0.0), -0.0);
  return ext_done();
}
