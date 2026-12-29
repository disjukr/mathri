/* chif and chi, Chi(x) = γ + ln x + ∫₀ˣ (cosh(t) - 1)/t dt, against γ + ln x + Σ_k x^(2k)/(2k (2k)!) in MPFR, with 80 more
 * bits for the zero at 0.5238…. Beyond x = 1000, where the result overflows by far, against 2^2000. */
#include "ext.h"

static void ref_chi(mpfr_t y, const mpfr_t x) {
  mpfr_t a, p, s, t;
  if (mpfr_nan_p(x) || mpfr_sgn(x) < 0) { mpfr_set_nan(y); return; }
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, -1); return; }
  if (mpfr_cmp_ui(x, 1000) > 0) { mpfr_set_ui_2exp(y, 1, 2000, MPFR_RNDN); return; }
  mpfr_prec_t prec = mpfr_get_prec(y) + 80;
  mpfr_inits2(prec, a, p, s, t, (mpfr_ptr)0);
  mpfr_sqr(a, x, MPFR_RNDN);
  mpfr_div_2ui(p, a, 1, MPFR_RNDN); /* x^(2k)/(2k)! */
  mpfr_set_zero(s, 1);
  for (int k = 1;; k++) {
    mpfr_div_ui(t, p, 2 * k, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
    if (mpfr_cmp_ui(a, 4L * k * k) < 0 && (mpfr_zero_p(t) || mpfr_get_exp(t) < mpfr_get_exp(s) - (long)prec)) break;
    mpfr_mul(p, p, a, MPFR_RNDN);
    mpfr_div_ui(p, p, (2 * k + 1) * (2 * k + 2), MPFR_RNDN);
  }
  mpfr_log(t, x, MPFR_RNDN);
  mpfr_add(s, s, t, MPFR_RNDN);
  mpfr_const_euler(t, MPFR_RNDN);
  mpfr_add(y, s, t, MPFR_RNDN);
  mpfr_clears(a, p, s, t, (mpfr_ptr)0);
}

#define N 12000
#define MAXD 0x1.fffffffffffffp1023
#define ZERO 0x1.0c3278da0d5c1p-1 /* next to the zero */

int main(void) {
  EXT1V(64, mathri_chi_p0, ref_chi, 0, -1, MAXD, N);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 0, 1, N);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 0, 10, 3 * N);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 0, 30, N);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 20, 720, 2 * N);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 716.5, 718.5, N / 8);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 0.5, 0.546875, N);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, ZERO - 0x1p-20, ZERO + 0x1p-20, N / 2);
  EXT1(64, mathri_chi_p0, ref_chi, 0, ZERO - 0x1p-48, ZERO + 0x1p-48, 300);
  EXT1V(64, mathri_chi_p0, ref_chi, 0, 0, 0x1p-1021, N / 4);
  EXT1V(64, mathri_chi_p1, ref_chi, 1, 0, 10, 5000);
  EXT1V(32, mathri_chif_p0, ref_chi, 0, -1, 0x1.fffffep127f, N);
  EXT1V(32, mathri_chif_p0, ref_chi, 0, 0, 1, N);
  EXT1V(32, mathri_chif_p0, ref_chi, 0, 0, 100, N);
  EXT1(32, mathri_chif_p0, ref_chi, 0, 0x1.0c3270p-1f, 0x1.0c327cp-1f, 20);
  EXT1(32, mathri_chif_p1, ref_chi, 1, 0, 10, 5000);
  /* the ends of the intervals and of the ranges */
  for (int j = 0; j <= 80; j++) {
    double w = ldexp(16 + (j & 15), (j >> 4) - 6);
    EXT1(64, mathri_chi_p0, ref_chi, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
  }
  for (int k = 32; k <= 88; k++) {
    double w = k / 4.0 + 0.125;
    EXT1(64, mathri_chi_p0, ref_chi, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
  }
  static const double w[] = {0x1p-1074, 0x1p-1022, 0x1p-27, 22, 718, 1024};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++)
    EXT1(64, mathri_chi_p0, ref_chi, 0, nextafter(w[i], 0), nextafter(w[i], INFINITY), 6);
  EXT1(32, mathri_chif_p0, ref_chi, 0, 93.9f, 94.0f, 10000);
  EXT_BITS(mathri_chi_p0(NAN), NAN);
  EXT_BITS(mathri_chi_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_chi_p0(-INFINITY), NAN);
  EXT_BITS(mathri_chi_p0(0.0), -INFINITY);
  EXT_BITS(mathri_chi_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_chi_p0(-2.5), NAN);
  EXT_BITS(mathri_chif_p0(NAN), NAN);
  EXT_BITS(mathri_chif_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_chif_p0(-INFINITY), NAN);
  EXT_BITS(mathri_chif_p0(0.0f), -INFINITY);
  EXT_BITS(mathri_chif_p0(-0.0f), -INFINITY);
  EXT_BITS(mathri_chif_p0(-2.5f), NAN);
  return ext_done();
}
