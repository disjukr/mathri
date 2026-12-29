/* riemann_zetaf and riemann_zeta against MPFR's zeta (tests/ext.h), over the whole line: the main range, the region of
 * the overflow, the neighbours of the trivial zeros and of the pole, the special inputs. */
#include "ext.h"

static void ref_zeta(mpfr_t y, const mpfr_t x) { /* 160 bits, relative also beside the zeros */
  mpfr_t t;
  mpfr_init2(t, 160);
  mpfr_zeta(t, x, MPFR_RNDN);
  mpfr_set(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

#define P0(lo, hi, n) EXT1V(32, mathri_riemann_zetaf_p0, ref_zeta, 0, lo, hi, (n) / 4)
#define D0(lo, hi, n) EXT1V(64, mathri_riemann_zeta_p0, ref_zeta, 0, lo, hi, (n) / 4)

static void f64(void) {
  D0(-269, 55, 60000); D0(-8, 8, 40000); D0(55, 0x1.fffffffffffffp1023, 1000); D0(-300, -150, 20000);
  D0(0.5, 0x1.fffffffffffffp-1, 10000); D0(0x1.0000000000001p0, 2, 10000); D0(-0x1p-1074, 0x1p-50, 2000);
  for (int c = -290; c <= 57; c++) /* the ends of the rows and the even integers */
    for (int k = -3; k <= 3; k++) {
      double x = ext_f64(ext_b64((double)c) + (uint64_t)(int64_t)k);
      if (c == 0) x = k * 0x1p-1074;
      if (x != 1) EXT1(64, mathri_riemann_zeta_p0, ref_zeta, 0, x, x, 1);
    }
  /* zeros and overflow: the sign of sin(pi*x/2) */
  uint64_t u = ext_b64(-270.0);
  for (int i = 0; i < 40000; i++, u += 0x00001a3b5c7d9e1full) {
    double x = ext_f64(u);
    if (x < -0x1p56) break;
    double r = fmod(-x, 4), y = mathri_riemann_zeta_p0(x);
    EXT_BITS(y, r == 0 || r == 2 ? 0.0 : r < 2 ? -INFINITY : INFINITY);
  }
  for (int i = 0; i < 48; i++) {
    double x = -0x1p53 - 8 + i, r = fmod(-x, 4), y = mathri_riemann_zeta_p0(x);
    EXT_BITS(y, r == 0 || r == 2 ? 0.0 : r < 2 ? -INFINITY : INFINITY);
  }
  for (int n = 1; n <= 200; n++) ext_n++, ext_nbad += mathri_riemann_zeta_p0(-2.0 * n) != 0;
  EXT_BITS(mathri_riemann_zeta_p0(1.0), INFINITY); EXT_BITS(mathri_riemann_zeta_p0(0.0), -0.5);
  EXT_BITS(mathri_riemann_zeta_p0(-0.0), -0.5); EXT_BITS(mathri_riemann_zeta_p0(INFINITY), 1.0);
  EXT_BITS(mathri_riemann_zeta_p0(-INFINITY), NAN); EXT_BITS(mathri_riemann_zeta_p0(NAN), NAN);
}

int main(void) {
  f64();
  P0(-80, 32, 60000); P0(-8, 8, 40000); P0(32, 0x1.fffffep127, 2000); P0(-120, -30, 20000);
  P0(0.5, 0x1.fffffep-1, 10000); P0(0x1.000002p0, 2, 10000); P0(-0x1p-149, 0x1p-20, 2000);
  for (int c = -100; c <= 34; c++) /* the ends of the rows and the even integers */
    for (int k = -3; k <= 3; k++) {
      float x = ext_f32((uint32_t)(ext_b32((float)c) + (uint32_t)k));
      if (c == 0) x = (float)k * 0x1p-149f;
      if (x != 1) EXT1(32, mathri_riemann_zetaf_p0, ref_zeta, 0, x, x, 1);
    }
  /* where every binary32 is an integer the reference is zero or infinite */
  for (uint32_t u = 0xc2a00001u; u < 0xff800000u; u += 104729) {
    float x = ext_f32(u), y = mathri_riemann_zetaf_p0(x);
    double r = fmod(-(double)x, 4);
    EXT_BITS(y, r == 0 || r == 2 ? 0.0 : r < 2 ? -INFINITY : INFINITY);
  }
  for (int n = 1; n <= 40; n++) ext_n++, ext_nbad += mathri_riemann_zetaf_p0(-2.0f * n) != 0;
  EXT_BITS(mathri_riemann_zetaf_p0(1.0f), INFINITY); EXT_BITS(mathri_riemann_zetaf_p0(0.0f), -0.5);
  EXT_BITS(mathri_riemann_zetaf_p0(-0.0f), -0.5); EXT_BITS(mathri_riemann_zetaf_p0(INFINITY), 1.0);
  EXT_BITS(mathri_riemann_zetaf_p0(-INFINITY), NAN); EXT_BITS(mathri_riemann_zetaf_p0(NAN), NAN);
  return ext_done();
}
