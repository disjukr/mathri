/* sinmxf and sinmx, sin(x) - x, against MPFR (tests/ext.h). */
#include "ext.h"

/* sin(x) - x from the definition, with the bits the subtraction cancels added. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_nan_p(x)) { mpfr_set_nan(y); return; }
  if (mpfr_inf_p(x) || mpfr_zero_p(x)) { mpfr_neg(y, x, MPFR_RNDN); return; }
  long e = mpfr_get_exp(x);
  mpfr_t s;
  mpfr_init2(s, mpfr_get_prec(y) + 100 + (e < 0 ? -2 * e : e));
  mpfr_sin(s, x, MPFR_RNDN);
  mpfr_sub(s, s, x, MPFR_RNDN);
  mpfr_set(y, s, MPFR_RNDN);
  mpfr_clear(s);
}

static void f32(void) {
  EXT1V(32, mathri_sinmxf_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_sinmxf_p0, ref, 0, -2.5, 2.5, 400000);
  EXT1V(32, mathri_sinmxf_p0, ref, 0, -100, 100, 400000);
  EXT1V(32, mathri_sinmxf_p0, ref, 0, 2.9, 3.4, 200000); /* where k becomes 1 */
  EXT1V(32, mathri_sinmxf_p0, ref, 0, 0x1p20, 0x1.8p24, 200000);
  EXT1V(32, mathri_sinmxf_p0, ref, 0, -0x1p-40, 0x1p-40, 100000);
  EXT1(32, mathri_sinmxf_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sinmxf_p0(0.0f), -0.0);
  EXT_BITS(mathri_sinmxf_p0(-0.0f), 0.0);
  EXT_BITS(mathri_sinmxf_p0(INFINITY), -INFINITY);
  EXT_BITS(mathri_sinmxf_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinmxf_p0(NAN), NAN);
}

static void f64(void) {
  EXT1V(64, mathri_sinmx_p0, ref, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  EXT1V(64, mathri_sinmx_p0, ref, 0, -2.5, 2.5, 400000);
  EXT1V(64, mathri_sinmx_p0, ref, 0, 1.5, 4, 400000);
  EXT1V(64, mathri_sinmx_p0, ref, 0, -100, 100, 300000);
  EXT1V(64, mathri_sinmx_p0, ref, 0, 0x1p19, 0x1p54, 200000);
  EXT1V(64, mathri_sinmx_p0, ref, 0, -0x1p-24, 0x1p-24, 50000);
  EXT1V(64, mathri_sinmx_p0, ref, 0, 0x1p-362, 0x1p-328, 100000);
  EXT1(64, mathri_sinmx_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sinmx_p0(0.0), -0.0);
  EXT_BITS(mathri_sinmx_p0(-0.0), 0.0);
  EXT_BITS(mathri_sinmx_p0(INFINITY), -INFINITY);
  EXT_BITS(mathri_sinmx_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinmx_p0(NAN), NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
