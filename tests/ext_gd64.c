/* gd in binary64, atan(sinh x), against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* atan(sinh x); from |x| = 100 on, +-(pi/2 - 2 atan(e^-|x|)), where sinh x would overflow MPFR. */
static void ref_gd(mpfr_t y, const mpfr_t x) {
  mpfr_t t, u;
  mpfr_inits2(mpfr_get_prec(y), t, u, (mpfr_ptr)0);
  mpfr_set_ui(t, 100, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) {
    mpfr_sinh(t, x, MPFR_RNDN);
    mpfr_atan(y, t, MPFR_RNDN);
  } else {
    mpfr_abs(t, x, MPFR_RNDN);
    mpfr_neg(t, t, MPFR_RNDN);
    mpfr_exp(t, t, MPFR_RNDN);
    mpfr_atan(u, t, MPFR_RNDN);
    mpfr_mul_2ui(u, u, 1, MPFR_RNDN);
    mpfr_const_pi(y, MPFR_RNDN);
    mpfr_div_2ui(y, y, 1, MPFR_RNDN);
    mpfr_sub(y, y, u, MPFR_RNDN);
    mpfr_setsign(y, y, mpfr_signbit(x), MPFR_RNDN);
  }
  mpfr_clears(t, u, (mpfr_ptr)0);
}

#define N 100000
#define MAXD 0x1.fffffffffffffp1023

int main(void) {
  EXT1V(64, mathri_gd_p0, ref_gd, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, -40, 40, 3 * N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, -1, 1, 2 * N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, 0.375, 0.625, 2 * N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, 0.5, 3, 2 * N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, 36, 39, N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, -0x1p-24, 0x1p-24, N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, 0x1p-27, 0x1p-25, N);
  EXT1V(64, mathri_gd_p0, ref_gd, 0, -0x1p-1022, 0x1p-1022, N);
  EXT_BITS(mathri_gd_p0(0.0), 0.0);
  EXT_BITS(mathri_gd_p0(-0.0), -0.0);
  EXT_BITS(mathri_gd_p0(INFINITY), 0x1.921fb54442d18p0);
  EXT_BITS(mathri_gd_p0(-INFINITY), -0x1.921fb54442d18p0);
  EXT_BITS(mathri_gd_p0(NAN), NAN);
  return ext_done();
}
