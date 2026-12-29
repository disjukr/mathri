/* rerff and rerf, 1/erf(x), against MPFR (tests/ext.h): random arguments, the subnormal ones whose
 * reciprocal overflows, the arguments of erf's flat part, and the hardest binary32 cases. */
#include "ext.h"

/* Rounded away from +-1 in both steps: far out the nearest 1/erf(x) of any precision is 1, which is not above 1. */
static void ref(mpfr_t y, const mpfr_t x) {
  mpfr_t e;
  mpfr_init2(e, mpfr_get_prec(y) + 32);
  mpfr_erf(e, x, MPFR_RNDZ);
  mpfr_ui_div(y, 1, e, MPFR_RNDA);
  mpfr_clear(e);
}

static void f32(void) {
  static const uint32_t near[] = {0x34fbe645, 0x356ede52, 0x3643eb50, 0x3668d505, 0x36694c19, 0x37862ec1, 0x37dd38d0,
    0x38eb3a28, 0x392427ca, 0x3be69ab5, 0x3c2f51e8, 0x3cf0788b, 0x3d6994c8, 0x3dd037bb, 0x3eba8f3b, 0x3f747619,
    0x4032c898, 0x406c3c40, /* the words of the axiom */
    0x001c5bf7, 0x001c5bf8, 0x001c5bf9, 0x001c5bfa, 0x407fffff, 0x40780000, 0x4077ffff};
  for (size_t i = 0; i < sizeof near / sizeof *near; i++)
    for (int s = 0; s < 2; s++) {
      float x = s ? -ext_f32(near[i]) : ext_f32(near[i]);
      EXT1(32, mathri_rerff_cr, ref, EXT_CR, x, x, 1);
      EXT1IN(32, mathri_rerff_in, ref, x, x, 1);
    }
  EXT1V(32, mathri_rerff_cr, ref, EXT_CR, 0x1p-149, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_rerff_cr, ref, EXT_CR, -5, -0x1p-149, 400000);
  EXT1V(32, mathri_rerff_cr, ref, EXT_CR, 0.01, 4.5, 400000);
  EXT1V(32, mathri_rerff_cr, ref, EXT_CR, 0x1p-149, 0x1p-126, 100000);
  EXT1V(32, mathri_rerff_p0, ref, 0, 0x1.8p-128, 5, 20000);
  EXT1IN(32, mathri_rerff_in, ref, 0x1p-149, 0x1.fffffep127, 200000);
  EXT1IN(32, mathri_rerff_in, ref, -5, -0x1p-149, 200000);
  EXT1IN(32, mathri_rerff_in, ref, 0x1p-149, 0x1p-126, 50000);
  EXT_BITS(mathri_rerff_cr(0.0f), INFINITY);
  EXT_BITS(mathri_rerff_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_rerff_cr(INFINITY), 1.0);
  EXT_BITS(mathri_rerff_cr(-INFINITY), -1.0);
  EXT_BITS(mathri_rerff_cr(NAN), NAN);
  EXT_BITS(mathri_rerff_in(0.0f).lo, INFINITY);
  EXT_BITS(mathri_rerff_in(0.0f).hi, INFINITY);
  EXT_BITS(mathri_rerff_in(-0.0f).lo, -INFINITY);
  EXT_BITS(mathri_rerff_in(-0.0f).hi, -INFINITY);
  EXT_BITS(mathri_rerff_in(INFINITY).lo, 1.0);
  EXT_BITS(mathri_rerff_in(INFINITY).hi, 1.0);
  EXT_BITS(mathri_rerff_in(-INFINITY).lo, -1.0);
  EXT_BITS(mathri_rerff_in(-INFINITY).hi, -1.0);
  EXT_BITS(mathri_rerff_in(NAN).lo, NAN);
  EXT_BITS(mathri_rerff_in(NAN).hi, NAN);
}

static void f64(void) {
  EXT1V(64, mathri_rerf_p0, ref, 0, 0x1p-1074, 0x1.fffffffffffffp1023, 300000);
  EXT1V(64, mathri_rerf_p0, ref, 0, -7, -0x1p-1074, 300000);
  EXT1V(64, mathri_rerf_p0, ref, 0, 0.001, 6.5, 400000);
  EXT1V(64, mathri_rerf_p0, ref, 0, 0x1p-70, 0x1p-20, 100000);
  EXT1V(64, mathri_rerf_p0, ref, 0, 0x1p-1074, 0x1p-1020, 100000);
  EXT_BITS(mathri_rerf_p0(0.0), INFINITY);
  EXT_BITS(mathri_rerf_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_rerf_p0(INFINITY), 1.0);
  EXT_BITS(mathri_rerf_p0(-INFINITY), -1.0);
  EXT_BITS(mathri_rerf_p0(NAN), NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
