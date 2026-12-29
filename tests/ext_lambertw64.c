/* The binary64 lambertw0 and lambertwm1 against MPFR (tests/ext_lambertw.h, tests/ext.h). */
#include "ext_lambertw.h"

#define W0(lo, hi, n) EXT1(64, mathri_lambertw0_p0, ref_lambertw0, 0, lo, hi, n)
#define WM1(lo, hi, n) EXT1(64, mathri_lambertwm1_p0, ref_lambertwm1, 0, lo, hi, n)

#define E1 0x1.78b56362cef37p-2 /* the largest binary64 below 1/e */

int main(void) {
  /* the words around the ends of the programs' parts, and around -1/e */
  static const uint64_t ends[] = {0x3c30000000000000, 0xbc30000000000000, 0x3fb0000000000000, 0xbfb0000000000000,
    0xbfd0000000000000, 0x7fefffffffffffe0, 0x0000000000000001, 0x8000000000000001, 0x0010000000000000,
    0x8010000000000000, 0x4005bf0a8b145769, 0x3ff0000000000000, 0xbfc78b56362cef38, 0xbfd78b56362cef10};
  for (size_t i = 0; i < sizeof ends / sizeof *ends; i++)
    for (int k = -40; k <= 40; k++) {
      double h = ext_f64(ends[i] + (uint64_t)k);
      if (h != h || isinf(h) || h < -E1) continue;
      W0(h, h, 1);
      if (h < 0) WM1(h, h, 1);
    }
  W0(-E1, 0x1.fffffffffffffp1023, 200000); W0(-E1, -0.367879441, 20000); W0(-E1, -0.25, 100000);
  W0(-0.25, -0.0625, 100000); W0(-0.0625, 0.0625, 100000); W0(0.0625, 100, 200000);
  W0(100, 0x1.fffffffffffffp1023, 100000); W0(0x1p-70, 0x1p-50, 20000); W0(-0x1p-50, -0x1p-70, 20000);
  WM1(-E1, -0x1p-1074, 200000); WM1(-E1, -0.367879441, 20000); WM1(-E1, -0.1839397, 100000);
  WM1(-0.1839398, -0x1p-40, 200000); WM1(-0x1p-1020, -0x1p-1074, 50000);
  EXT_BITS(mathri_lambertw0_p0(0.0), 0.0); EXT_BITS(mathri_lambertw0_p0(-0.0), -0.0);
  EXT_BITS(mathri_lambertw0_p0(INFINITY), INFINITY); EXT_BITS(mathri_lambertw0_p0(-INFINITY), NAN);
  EXT_BITS(mathri_lambertw0_p0(ext_f64(0xbfd78b56362cef38)), NAN); EXT_BITS(mathri_lambertw0_p0(-1.0), NAN);
  EXT_BITS(mathri_lambertw0_p0(-0x1.fffffffffffffp1023), NAN); EXT_BITS(mathri_lambertw0_p0(NAN), NAN);
  EXT_BITS(mathri_lambertwm1_p0(-0.0), -INFINITY); EXT_BITS(mathri_lambertwm1_p0(0.0), NAN);
  EXT_BITS(mathri_lambertwm1_p0(0x1p-1074), NAN); EXT_BITS(mathri_lambertwm1_p0(1.0), NAN);
  EXT_BITS(mathri_lambertwm1_p0(ext_f64(0xbfd78b56362cef38)), NAN); EXT_BITS(mathri_lambertwm1_p0(-1.0), NAN);
  EXT_BITS(mathri_lambertwm1_p0(INFINITY), NAN); EXT_BITS(mathri_lambertwm1_p0(-INFINITY), NAN);
  EXT_BITS(mathri_lambertwm1_p0(NAN), NAN);
  EXTSAME1_64(mathri_lambertw0_p0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  EXTSAME1_64(mathri_lambertw0_p0, -0.37, 20, 100000);
  EXTSAME1_64(mathri_lambertwm1_p0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  EXTSAME1_64(mathri_lambertwm1_p0, -0.37, 0, 100000);
  return ext_done();
}
