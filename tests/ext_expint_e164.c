/* expint_e1 in binary64: E1(x) = ∫ₓ^∞ e^(-t)/t dt, against -mpfr_eint(-x) (tests/ext.h), which tests/ext_expint64.c
   checks by its series. */
#include "ext.h"

static void ref_expint_e1(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, 1); return; }
  if (mpfr_signbit(x)) { mpfr_set_nan(y); return; }
  if (mpfr_cmp_ui(x, 2000) > 0) { mpfr_set_ui_2exp(y, 1, -2800, MPFR_RNDN); return; } /* below every binary64 */
  mpfr_t a;
  mpfr_init2(a, mpfr_get_prec(x));
  mpfr_neg(a, x, MPFR_RNDN);
  mpfr_eint(y, a, MPFR_RNDN);
  mpfr_neg(y, y, MPFR_RNDN);
  mpfr_clear(a);
}

#define N 6000

int main(void) {
  EXT1V(64, mathri_expint_e1_p0, ref_expint_e1, 0, 0x1p-1074, 0x1.fffffffffffffp1023, N);
  EXT1V(64, mathri_expint_e1_p0, ref_expint_e1, 0, 0x1p-40, 5, 2 * N);
  EXT1V(64, mathri_expint_e1_p0, ref_expint_e1, 0, 0.25, 4, 3 * N);
  EXT1V(64, mathri_expint_e1_p0, ref_expint_e1, 0, 3, 745, 3 * N);
  EXT1V(64, mathri_expint_e1_p0, ref_expint_e1, 0, 700, 741, N / 2);
  EXT1V(64, mathri_expint_e1_p0, ref_expint_e1, 0, 0x1p-1074, 0x1p-1021, N / 4);
  EXT1V(64, mathri_expint_e1_p1, ref_expint_e1, 1, 0.1, 10, 5000);
  for (int i = 0; i < 96; i++) {
    double w = ldexp(16 + (i & 15), (i >> 4) - 6);
    EXT1(64, mathri_expint_e1_p0, ref_expint_e1, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
  }
  static const double w[] = {4, 740, 0x1p-1022, 0x1p-1073};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++)
    EXT1(64, mathri_expint_e1_p0, ref_expint_e1, 0, nextafter(w[i], 0), nextafter(w[i], INFINITY), 6);
  EXT_BITS(mathri_expint_e1_p0(NAN), NAN);
  EXT_BITS(mathri_expint_e1_p0(INFINITY), 0.0);
  EXT_BITS(mathri_expint_e1_p0(-INFINITY), NAN);
  EXT_BITS(mathri_expint_e1_p0(0.0), INFINITY);
  EXT_BITS(mathri_expint_e1_p0(-0.0), INFINITY);
  EXT_BITS(mathri_expint_e1_p0(-0x1p-1074), NAN);
  EXT_BITS(mathri_expint_e1_p0(-1.0), NAN);
  EXT_BITS(mathri_expint_e1_p0(-0x1.fffffffffffffp1023), NAN);
  return ext_done();
}
