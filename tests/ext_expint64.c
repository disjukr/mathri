/* expint in binary64: Ei(x), the principal value of ∫ e^t/t dt from -∞ to x, against mpfr_eint (tests/ext.h), itself
   checked by the series γ + ln|x| + Σ x^k/(k·k!). */
#include "ext.h"

static void ref_expint(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, -1); return; }
  if (mpfr_cmp_si(x, -2000) < 0) { mpfr_set_si_2exp(y, -1, -2800, MPFR_RNDN); return; } /* below every binary64 */
  if (mpfr_cmp_si(x, 2000) > 0) { mpfr_set_ui_2exp(y, 1, 2800, MPFR_RNDN); return; } /* above */
  mpfr_eint(y, x, MPFR_RNDN);
}

static void reference(void) {
  mpfr_t x, y, s, t, u;
  mpfr_inits2(320, x, y, s, t, u, (mpfr_ptr)0);
  for (int i = 0; i < 1000; i++) {
    double v = ext_input(64, i, -30, 30);
    if (v == 0) continue;
    mpfr_set_d(x, v, MPFR_RNDN);
    ref_expint(y, x);
    mpfr_const_euler(s, MPFR_RNDN);
    mpfr_abs(t, x, MPFR_RNDN);
    mpfr_log(t, t, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
    mpfr_set_ui(t, 1, MPFR_RNDN);
    for (int k = 1; k < 300; k++) {
      mpfr_mul(t, t, x, MPFR_RNDN);
      mpfr_div_ui(t, t, k, MPFR_RNDN);
      mpfr_div_ui(u, t, k, MPFR_RNDN);
      mpfr_add(s, s, u, MPFR_RNDN);
    }
    mpfr_sub(s, s, y, MPFR_RNDN);
    ext_n++;
    if (fabs(mpfr_get_d(s, MPFR_RNDN)) > 0x1p-200 && ext_nbad++ < 40) printf("BAD reference at %a\n", v);
  }
  mpfr_clears(x, y, s, t, u, (mpfr_ptr)0);
}

#define N 6000
#define MAXD 0x1.fffffffffffffp1023
#define ZERO 0x1.7d72952b4b5fcp-2 /* next to the zero */

int main(void) {
  reference();
  EXT1V(64, mathri_expint_p0, ref_expint, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, -1, 1, N);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, -10, 10, 3 * N);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, 7, 720, 2 * N);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, -745, -3, 2 * N);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, 0.25, 0.5, N);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, ZERO - 0x1p-20, ZERO + 0x1p-20, N / 2);
  EXT1(64, mathri_expint_p0, ref_expint, 0, ZERO - 0x1p-47, ZERO + 0x1p-47, 300);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, 716, 717.5, N / 4);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, -741, -700, N / 4);
  EXT1V(64, mathri_expint_p0, ref_expint, 0, -0x1p-1021, 0x1p-1021, N / 4);
  EXT1V(64, mathri_expint_p1, ref_expint, 1, -10, 10, 5000);
  /* the ends of the intervals and of the ranges */
  for (int i = 0; i < 144; i++) {
    double w = ldexp(16 + (i & 15), (i >> 4) - 6);
    if (w < 9) { EXT1(64, mathri_expint_p0, ref_expint, 0, nextafter(w, 0), nextafter(w, INFINITY), 6); EXT1(64, mathri_expint_p0, ref_expint, 0, nextafter(-w, -INFINITY), nextafter(-w, 0), 6); }
  }
  static const double w[] = {8, 717, 0x1p-1022, -0x1p-1022, -4, -740, -0.25, 0.25, 0x1p-1074, -0x1p-1074};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++)
    EXT1(64, mathri_expint_p0, ref_expint, 0, nextafter(w[i], -INFINITY), nextafter(w[i], INFINITY), 6);
  EXT_BITS(mathri_expint_p0(0.0), -INFINITY);
  EXT_BITS(mathri_expint_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_expint_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_expint_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_expint_p0(NAN), NAN);
  return ext_done();
}
