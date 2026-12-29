/* logcosh in binary64: log(cosh x), against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* log(1 + sinh(x)^2)/2 loses nothing near 0; from |x| = 1024 on, |x| - log 2. */
static void ref_logcosh(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, mpfr_get_prec(y));
  mpfr_set_ui(t, 1024, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) {
    mpfr_sinh(t, x, MPFR_RNDN);
    mpfr_sqr(t, t, MPFR_RNDN);
    mpfr_log1p(y, t, MPFR_RNDN);
    mpfr_div_2ui(y, y, 1, MPFR_RNDN);
  } else {
    mpfr_const_log2(t, MPFR_RNDN);
    mpfr_abs(y, x, MPFR_RNDN);
    mpfr_sub(y, y, t, MPFR_RNDN);
  }
  mpfr_clear(t);
}

#define N 100000
#define MAXD 0x1.fffffffffffffp1023

int main(void) {
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, -40, 40, 3 * N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, -1, 1, 2 * N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, 0.375, 0.625, 2 * N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, 21, 23, N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, -0x1p-24, 0x1p-24, N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, 0x1p-27, 0x1p-25, N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, -0x1p-505, 0x1p-505, N);
  EXT1V(64, mathri_logcosh_p0, ref_logcosh, 0, 0x1p-540, 0x1p-500, N);
  EXT_BITS(mathri_logcosh_p0(0.0), 0.0);
  EXT_BITS(mathri_logcosh_p0(-0.0), 0.0);
  EXT_BITS(mathri_logcosh_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_logcosh_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_logcosh_p0(NAN), NAN);
  EXT_BITS(mathri_logcosh_p0(MAXD), MAXD);
  return ext_done();
}
