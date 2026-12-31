/* cif and ci, Ci(x) = γ + ln x + ∫₀ˣ (cos(t) - 1)/t dt, against tests/ref_sici.h. The programs keep more than their promise
 * (docs/ci.md): an ulp of Ci(x) or, for 8 ≤ x < 2^120, 2^-55/x (binary64) or 2^-52/x (binary32) if that is larger, which it is only
 * close to the zeros of Ci: `ci_one` accepts such an error, and `ext_one` judges the rest. */
#include "ext.h"
#include "ref_sici.h"

static void ref_ci(mpfr_t y, const mpfr_t x) {
  if (mpfr_nan_p(x) || mpfr_sgn(x) < 0) { mpfr_set_nan(y); return; }
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, -1); return; }
  ref_sici(1, y, x);
}

static void ci_one(const char *name, int bits, int acc, int m, double a, double b, double y, const mpfr_t v) {
  if (a >= 8 && a < 0x1p120 && isfinite(y)) {
    mpfr_t d;
    mpfr_init2(d, 320);
    mpfr_sub_d(d, v, y, MPFR_RNDA);
    mpfr_mul_d(d, d, a, MPFR_RNDA);
    int ok = fabs(mpfr_get_d(d, MPFR_RNDA)) <= ldexp(1, acc - (bits == 32 ? 52 : 55));
    mpfr_clear(d);
    if (ok) { ext_n++; return; }
  }
  ext_one(name, bits, acc, m, a, b, y, v);
}
#define ext_one ci_one

#define N 12000
#define MAXD 0x1.fffffffffffffp1023

/* the first zeros of Ci, rounded */
static const double zeros[] = {
  0x1.3ba69b6517559p-1, 0x1.b12cd2f74f769p+1, 0x1.9b54c00fa1b8fp+2, 0x1.30d1839f3c745p+3,
  0x1.9497ef8561c15p+3, 0x1.f8a6b44f8838bp+3, 0x1.2e6dfdba7e1e7p+4, 0x1.6094077363e73p+4,
  0x1.92c15973002ecp+4, 0x1.c4f39873a2ae2p+4, 0x1.f72953186d859p+4, 0x1.14b0cd789bdbep+5,
  0x1.2dcde7ad9d486p+5, 0x1.46ebc01f3b034p+5, 0x1.600a2e85f27f3p+5, 0x1.79291533626c6p+5,
  0x1.92485dcea0b41p+5, 0x1.ab67f73306c6ap+5, 0x1.c487d40247b82p+5, 0x1.dda7e9a8b0691p+5,
  0x1.f6c82fac1daacp+5, 0x1.07f44f9684c77p+6, 0x1.14849944f4ea4p+6, 0x1.2114f28d43647p+6,
  0x1.3a299635fb19bp+8, 0x1.88b2f9a0347aap+11, 0x1.32cbd0fbb1945p+18};

int main(void) {
  EXT1V(64, mathri_ci_p0a, ref_ci, 0, -1, MAXD, N);
  EXT1V(64, mathri_ci_p0a, ref_ci, 0, 0, 1, N);
  EXT1V(64, mathri_ci_p0a, ref_ci, 0, 0, 9, 2 * N);
  EXT1V(64, mathri_ci_p0a, ref_ci, 0, 7, 60, 2 * N);
  EXT1V(64, mathri_ci_p0a, ref_ci, 0, 8, 1000, N);
  EXT1V(64, mathri_ci_p0a, ref_ci, 0, 8, 0x1p60, 2 * N);
  EXT1V(64, mathri_ci_p1a, ref_ci, 1, 0, 10, 5000);
  EXT1V(32, mathri_cif_p0a, ref_ci, 0, -1, 0x1.fffffep127f, N);
  EXT1V(32, mathri_cif_p0a, ref_ci, 0, 0, 1, N);
  EXT1V(32, mathri_cif_p0a, ref_ci, 0, 0, 100, N);
  EXT1(32, mathri_cif_p1a, ref_ci, 1, 0, 10, 5000);
  for (unsigned i = 0; i < sizeof zeros / sizeof *zeros; i++) {
    double z = zeros[i], e = nextafter(z, 1e9) - z;
    EXT1V(64, mathri_ci_p0a, ref_ci, 0, z - 0x1p-6, z + 0x1p-6, 1000);
    EXT1V(64, mathri_ci_p0a, ref_ci, 0, z - 0x1p-24, z + 0x1p-24, 1000);
    EXT1(64, mathri_ci_p0a, ref_ci, 0, z - 40 * e, z + 40 * e, 200);
    EXT1(32, mathri_cif_p0a, ref_ci, 0, z - 0x1p-18, z + 0x1p-18, 100);
  }
  /* the ends of the intervals and of the ranges */
  for (int j = 0; j <= 80; j++) {
    double w = ldexp(16 + (j & 15), (j >> 4) - 6);
    EXT1(64, mathri_ci_p0a, ref_ci, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
  }
  static const double w[] = {0x1p-1074, 0x1p-1022, 0x1p-27, 0x1p30, 0x1p53, 0x1p59, 0x1p120, 0x1p1023};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++)
    EXT1(64, mathri_ci_p0a, ref_ci, 0, nextafter(w[i], 0), nextafter(w[i], INFINITY), 6);
  EXT_BITS(mathri_ci_p0a(NAN), NAN);
  EXT_BITS(mathri_ci_p0a(INFINITY), 0.0);
  EXT_BITS(mathri_ci_p0a(-INFINITY), NAN);
  EXT_BITS(mathri_ci_p0a(0.0), -INFINITY);
  EXT_BITS(mathri_ci_p0a(-0.0), -INFINITY);
  EXT_BITS(mathri_ci_p0a(-2.5), NAN);
  EXT_BITS(mathri_cif_p0a(NAN), NAN);
  EXT_BITS(mathri_cif_p0a(INFINITY), 0.0f);
  EXT_BITS(mathri_cif_p0a(-INFINITY), NAN);
  EXT_BITS(mathri_cif_p0a(0.0f), -INFINITY);
  EXT_BITS(mathri_cif_p0a(-0.0f), -INFINITY);
  EXT_BITS(mathri_cif_p0a(-2.5f), NAN);
  return ext_done();
}
