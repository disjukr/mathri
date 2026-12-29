/* sincosf and sincos against MPFR (tests/ext.h). */
#include "ext.h"

static void ref_sin(mpfr_t y, const mpfr_t x) { mpfr_sin(y, x, MPFR_RNDN); }
static void ref_cos(mpfr_t y, const mpfr_t x) { mpfr_cos(y, x, MPFR_RNDN); }

static void f32(void) {
  EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, -10, 10, 200000);
  EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, -0x1p21, 0x1p21, 100000);
  EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT1SC(32, mathri_sincosf_p1, ref_sin, ref_cos, 1, -10, 10, 10000);
  EXT_BITS(mathri_sincosf_p0(-0.0f).sin, -0.0);
  EXT_BITS(mathri_sincosf_p0(0.0f).sin, 0.0);
  EXT_BITS(mathri_sincosf_p0(-0.0f).cos, 1.0);
  EXT_BITS(mathri_sincosf_p0(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincosf_p0(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincosf_p0(NAN).sin, NAN);
  EXT_BITS(mathri_sincosf_p0(NAN).cos, NAN);
}

static void f64(void) {
  EXT1SC(64, mathri_sincos_p0, ref_sin, ref_cos, 0, -10, 10, 200000);
  EXT1SC(64, mathri_sincos_p0, ref_sin, ref_cos, 0, -0x1p21, 0x1p21, 60000);
  EXT1SC(64, mathri_sincos_p0, ref_sin, ref_cos, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 20000);
  EXT1SC(64, mathri_sincos_p1, ref_sin, ref_cos, 1, -10, 10, 10000);
  EXT_BITS(mathri_sincos_p0(-0.0).sin, -0.0);
  EXT_BITS(mathri_sincos_p0(0.0).sin, 0.0);
  EXT_BITS(mathri_sincos_p0(-0.0).cos, 1.0);
  EXT_BITS(mathri_sincos_p0(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincos_p0(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincos_p0(NAN).sin, NAN);
  EXT_BITS(mathri_sincos_p0(NAN).cos, NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
