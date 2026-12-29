/* rcbrtf and rcbrt, 1/cbrt(x), against MPFR (tests/ext.h). */
#include "ext.h"

static void ref(mpfr_t y, const mpfr_t x) {
  mpfr_t c;
  mpfr_init2(c, mpfr_get_prec(y) + 32);
  mpfr_cbrt(c, x, MPFR_RNDN);
  mpfr_ui_div(y, 1, c, MPFR_RNDN);
  mpfr_clear(c);
}

static void f32(void) {
  EXT1V(32, mathri_rcbrtf_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_rcbrtf_p0, ref, 0, 0.5, 8, 400000);
  EXT1V(32, mathri_rcbrtf_p0, ref, 0, -0x1p-126, 0x1p-126, 100000);
  EXT1(32, mathri_rcbrtf_p1, ref, 1, -8, 8, 20000);
  EXT_BITS(mathri_rcbrtf_p0(0.0f), INFINITY);
  EXT_BITS(mathri_rcbrtf_p0(-0.0f), -INFINITY);
  EXT_BITS(mathri_rcbrtf_p0(INFINITY), 0.0);
  EXT_BITS(mathri_rcbrtf_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_rcbrtf_p0(NAN), NAN);
}

static void f64(void) {
  EXT1V(64, mathri_rcbrt_p0, ref, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 300000);
  EXT1V(64, mathri_rcbrt_p0, ref, 0, 0.5, 8, 400000);
  EXT1V(64, mathri_rcbrt_p0, ref, 0, -0x1p-1022, 0x1p-1022, 100000);
  EXT1(64, mathri_rcbrt_p1, ref, 1, -8, 8, 20000);
  EXT_BITS(mathri_rcbrt_p0(0.0), INFINITY);
  EXT_BITS(mathri_rcbrt_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_rcbrt_p0(INFINITY), 0.0);
  EXT_BITS(mathri_rcbrt_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_rcbrt_p0(NAN), NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
