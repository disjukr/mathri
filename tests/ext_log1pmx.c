/* log1pmx, log(1 + x) - x, against MPFR (tests/ext.h). */
#include "ext.h"

/* log(1 + x) - x from the definition, with the bits the subtraction cancels added. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_nan_p(x) || mpfr_cmp_si(x, -1) < 0) { mpfr_set_nan(y); return; }
  if (mpfr_zero_p(x)) { mpfr_set_zero(y, 1); return; }
  if (mpfr_inf_p(x)) { mpfr_set_inf(y, -1); return; }
  long e = mpfr_get_exp(x);
  mpfr_t l;
  mpfr_init2(l, mpfr_get_prec(y) + 100 + (e < 0 ? -2 * e : 2 * e));
  mpfr_log1p(l, x, MPFR_RNDN);
  mpfr_sub(l, l, x, MPFR_RNDN);
  mpfr_set(y, l, MPFR_RNDN);
  mpfr_clear(l);
}

int main(void) {
  const double u = 0x1p-53;
  EXT1V(64, mathri_log1pmx_p0, ref, 0, -1 + u, 0x1.fffffffffffffp1023, 60000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, -1 + u, 10, 400000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, -0.1, 0.1, 400000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, 0x1p-5, 0x1p-3, 300000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, -0x1p-3, -0x1p-5, 300000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, -1 + u, -1 + 0x1p-20, 100000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, 0x1p50, 0x1p70, 100000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, 0x1p-66, 0x1p-62, 50000);
  EXT1V(64, mathri_log1pmx_p0, ref, 0, -0x1p-500, 0x1p-500, 20000);
  EXT1(64, mathri_log1pmx_p1, ref, 1, -0.9, 20, 20000);
  EXT_BITS(mathri_log1pmx_p0(0.0), 0.0);
  EXT_BITS(mathri_log1pmx_p0(-0.0), 0.0);
  EXT_BITS(mathri_log1pmx_p0(-1.0), -INFINITY);
  EXT_BITS(mathri_log1pmx_p0(-1 - 0x1p-52), NAN);
  EXT_BITS(mathri_log1pmx_p0(-0x1.fffffffffffffp1023), NAN);
  EXT_BITS(mathri_log1pmx_p0(INFINITY), -INFINITY);
  EXT_BITS(mathri_log1pmx_p0(-INFINITY), NAN);
  EXT_BITS(mathri_log1pmx_p0(NAN), NAN);
  return ext_done();
}
