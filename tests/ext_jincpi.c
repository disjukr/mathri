/* jincpif and jincpi against 2·J_1(πx)/(πx) with MPFR's mpfr_j1 (checked by tests/ext_besselj.c), πx to 400 bits; for the large x
 * of binary64 to 1300 bits, of which the largest x takes 1024 before the point. */
#include "ext_bessel.h"

static void ref_jincpi(mpfr_t y, const mpfr_t x) {
  mpfr_t t, u;
  if (mpfr_zero_p(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  mpfr_init2(t, mpfr_get_exp(x) > 180 ? 1300 : 400), mpfr_init2(u, 170);
  mpfr_const_pi(t, MPFR_RNDN);
  mpfr_mul(t, t, x, MPFR_RNDN);
  mpfr_j1(u, t, MPFR_RNDN);
  mpfr_mul_2ui(u, u, 1, MPFR_RNDN);
  mpfr_div(u, u, t, MPFR_RNDN);
  mpfr_set(y, u, MPFR_RNDN);
  mpfr_clears(t, u, (mpfr_ptr)0);
}

#define MAX32 0x1.fffffep127
static void f32_0(void) {
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 0x1p-149, MAX32, 40000);
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 0x1p-31, 0x1p-9, 20000);
}
static void f32_1(void) {
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 0.001, 20, 60000);
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 7.5, 8, 20000);
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 0.158, 0.16, 10000);
}
static void f32_2(void) {
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 8, 1000, 20000);
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, 0x1p10, 0x1p26, 30000);
  /* the two floats about each of the first 200 zeros, and k + 1/4, where only the phase is left */
  for (int k = 1; k <= 200; k++) {
    EXT1S(32, mathri_jincpif_p0, ref_jincpi, k + 0.18, k + 0.26, 60);
    EXT1S(32, mathri_jincpif_p0, ref_jincpi, k + 0.25, k + 0.25, 16);
  }
}
static void f32_3(void) {
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, -MAX32, -0x1p-149, 20000);
  EXT1S(32, mathri_jincpif_p0, ref_jincpi, -20, 20, 20000);
  EXT_BITS(mathri_jincpif_p0(0.0f), 1.0);
  EXT_BITS(mathri_jincpif_p0(-0.0f), 1.0);
  EXT_BITS(mathri_jincpif_p0(INFINITY), 0.0);
  EXT_BITS(mathri_jincpif_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_jincpif_p0(NAN), NAN);
}

#define MAX64 0x1.fffffffffffffp1023
static void f64_0(void) {
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p-1074, MAX64, 40000);
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p-1074, 0x1p-1020, 10000);
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p-32, 0x1p-24, 20000);       /* 1 below 2^-28 */
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p-28, 0.0625, 20000);        /* the first row */
}
static void f64_1(void) {
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0.001, 16, 60000);
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 15.9, 16, 20000);               /* the last row and the far path */
  /* the ends of the rows */
  for (int i = 0; i < 128; i++) EXT1S(64, mathri_jincpi_p0, ref_jincpi, (2 * i + 1) / 16.0 * (1 - 0x1p-50), (2 * i + 1) / 16.0 * (1 + 0x1p-50), 40);
}
static void f64_2(void) {
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 15.9375, 1000, 30000);
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 1000, 0x1p50, 30000);
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p48, 0x1p54, 20000);         /* the last fractions; integers */
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p54, 0x1p62, 10000);         /* the shift past the word */
}
static void f64_3(void) {
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p676, 0x1p720, 30000);       /* subnormal results, then 0 */
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, 0x1p1022, MAX64, 10000);
  for (double x = 0x1p52; x < 0x1p716; x *= 2) EXT1(64, mathri_jincpi_p0, ref_jincpi, 0, x, x, 1);
}
/* next to the zeros, about k + 1/4 + 3/(8 pi^2 k): the doubles nearest to them, and the range of the long path */
static void f64_zeros(double k0, double k1, double f) {
  for (double k = k0; k < k1; k = fmax(k + 1, floor(k * f))) {
    double z = k + 0.25;
    EXT1S(64, mathri_jincpi_p0, ref_jincpi, z - 0.005, z + 0.04 / k + 0.005, 48);
    EXT1(64, mathri_jincpi_p0, ref_jincpi, 0, z, z, 1);
  }
}
/* the zeros themselves, by Newton's method in the reference, and 16 doubles on each side */
static void f64_near(double k0, double k1, double f) {
  mpfr_t x, y;
  mpfr_inits2(170, x, y, (mpfr_ptr)0);
  for (double k = k0; k < k1; k = fmax(k + 1, floor(k * f))) {
    double a = k + 0.2, b = k + 0.3;
    mpfr_set_d(x, a, MPFR_RNDN), ref_jincpi(y, x);
    int s = mpfr_sgn(y);
    while (nextafter(a, b) < b) {
      double c = a + (b - a) / 2;
      mpfr_set_d(x, c, MPFR_RNDN), ref_jincpi(y, x);
      if (mpfr_sgn(y) == s) a = c; else b = c;
    }
    for (int i = 0; i < 16; i++, a = nextafter(a, 0), b = nextafter(b, INFINITY)) {
      EXT1(64, mathri_jincpi_p0, ref_jincpi, 0, a, a, 1);
      EXT1(64, mathri_jincpi_p0, ref_jincpi, 0, b, b, 1);
    }
  }
  mpfr_clears(x, y, (mpfr_ptr)0);
}
static void f64_4(void) { f64_zeros(1, 400, 1); f64_near(1, 200, 1); }
static void f64_5(void) { f64_zeros(400, 0x1p49, 1.17); f64_near(200, 0x1p47, 1.17); }
static void f64_6(void) {
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, -MAX64, -0x1p-1074, 20000);
  EXT1S(64, mathri_jincpi_p0, ref_jincpi, -20, 20, 20000);
  EXT_BITS(mathri_jincpi_p0(0.0), 1.0);
  EXT_BITS(mathri_jincpi_p0(-0.0), 1.0);
  EXT_BITS(mathri_jincpi_p0(0x1p-1074), 1.0);
  EXT_BITS(mathri_jincpi_p0(INFINITY), 0.0);
  EXT_BITS(mathri_jincpi_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_jincpi_p0(NAN), NAN);
}

int main(void) {
  EXT_PARTS(f32_0, f32_1, f32_2, f32_3, f64_0, f64_1, f64_2, f64_3, f64_4, f64_5, f64_6);
  return ext_done();
}
