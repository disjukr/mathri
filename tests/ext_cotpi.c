/* cotpif and cotpi, cot(pi*x), against MPFR (tests/ext.h): random arguments of every range, the neighbours of the
 * integers and of the half-integers, and the signs of the poles and the zeros. */
#include "ext.h"

/* cot(pi*x) from the definition, after the exact reduction x - 2*rint(x/2); at the poles and the zeros the
 * signs of 1/tanPi. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (!mpfr_number_p(x)) { mpfr_set_nan(y); return; }
  mpfr_t r, p;
  mpfr_init2(r, 1200); mpfr_init2(p, mpfr_get_prec(y) + 1200);
  mpfr_set_ui(p, 2, MPFR_RNDN);
  mpfr_remainder(r, x, p, MPFR_RNDN); /* in [-1, 1], exact */
  int neg = mpfr_signbit(x) != 0;
  if (mpfr_zero_p(r)) mpfr_set_inf(y, neg ? -1 : 1);
  else if (mpfr_cmpabs_ui(r, 1) == 0) mpfr_set_inf(y, neg ? 1 : -1);
  else if (mpfr_cmp_d(r, 0.5) == 0) mpfr_set_zero(y, 1);
  else if (mpfr_cmp_d(r, -0.5) == 0) mpfr_set_zero(y, -1);
  else {
    mpfr_const_pi(p, MPFR_RNDN);
    mpfr_mul(p, p, r, MPFR_RNDN);
    mpfr_cot(y, p, MPFR_RNDN);
  }
  mpfr_clears(r, p, (mpfr_ptr)0);
}

/* the signs of the zeros and the infinities too */
static void at32(float x) {
  mpfr_t a, v;
  mpfr_init2(a, 64); mpfr_init2(v, 400);
  mpfr_set_d(a, x, MPFR_RNDN); ref(v, a);
  if (mpfr_zero_p(v) || mpfr_inf_p(v)) EXT_BITS(mathri_cotpif_p0(x), mpfr_get_d(v, MPFR_RNDN));
  else EXT1(32, mathri_cotpif_p0, ref, 0, x, x, 1);
  mpfr_clears(a, v, (mpfr_ptr)0);
}
static void at64(double x) {
  mpfr_t a, v;
  mpfr_init2(a, 64); mpfr_init2(v, 2400);
  mpfr_set_d(a, x, MPFR_RNDN); ref(v, a);
  if (mpfr_zero_p(v) || mpfr_inf_p(v)) EXT_BITS(mathri_cotpi_p0(x), mpfr_get_d(v, MPFR_RNDN));
  else EXT1(64, mathri_cotpi_p0, ref, 0, x, x, 1);
  mpfr_clears(a, v, (mpfr_ptr)0);
}

static void f32(void) {
  EXT1V(32, mathri_cotpif_p0, ref, 0, 0x1p-129, 0x1.fffffep127, 200000);
  EXT1V(32, mathri_cotpif_p0, ref, 0, -0x1.fffffep127, -0x1p-129, 200000);
  EXT1V(32, mathri_cotpif_p0, ref, 0, -1, 1, 400000);
  EXT1V(32, mathri_cotpif_p0, ref, 0, 0.4375, 0.5625, 200000);
  EXT1V(32, mathri_cotpif_p0, ref, 0, -300, 300, 300000);
  EXT1(32, mathri_cotpif_p1, ref, 1, -20, 20, 20000);
  for (int n = 0; n <= 4000; n++)
    for (int s = 0; s < 2; s++) {
      float x = (float)(n * 0.5) * (s ? -1.0f : 1.0f);
      at32(x);
      if (n) { at32(nextafterf(x, INFINITY)); at32(nextafterf(x, -INFINITY)); }
    }
  for (int e = 11; e < 128; e++)
    for (int k = -3; k <= 3; k++) {
      float x = ext_f32(ext_b32(ldexpf(1, e)) + (uint32_t)k);
      at32(x); at32(-x);
    }
  EXT1V(32, mathri_cotpif_p0, ref, 0, 0x1p-149, 0x1p-127, 100000); /* 1/(pi*x) overflows below 0x1.45f3p-130 */
  EXT1V(32, mathri_cotpif_p0, ref, 0, -0x1p-127, -0x1p-149, 100000);
  for (uint32_t w = 1; w < 0x80000; w += 1 + w / 16) { /* an overflow */
    EXT_BITS(mathri_cotpif_p0(ext_f32(w)) >= 0x1.fffffep127f, 1);
    EXT_BITS(mathri_cotpif_p0(-ext_f32(w)) <= -0x1.fffffep127f, 1);
  }
  EXT_BITS(mathri_cotpif_p0(INFINITY), NAN);
  EXT_BITS(mathri_cotpif_p0(-INFINITY), NAN);
  EXT_BITS(mathri_cotpif_p0(NAN), NAN);
}

static void f64(void) {
  EXT1V(64, mathri_cotpi_p0, ref, 0, 0x1p-1025, 0x1.fffffffffffffp1023, 100000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, -0x1.fffffffffffffp1023, -0x1p-1025, 100000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, -1, 1, 300000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, 0.4375, 0.5625, 100000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, -300, 300, 200000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, 0x1p-64, 0x1p-56, 50000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, 0x1p40, 0x1p53, 200000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, -0x1p54, -0x1p41, 200000);
  EXT1V(64, mathri_cotpi_p0, ref, 0, 0x1p-1025, 0x1p-1018, 50000);
  EXT1(64, mathri_cotpi_p1, ref, 1, -20, 20, 20000);
  for (int n = 0; n <= 4000; n++)
    for (int s = 0; s < 2; s++) {
      double x = n * 0.5 * (s ? -1 : 1);
      at64(x);
      if (n) { at64(nextafter(x, INFINITY)); at64(nextafter(x, -INFINITY)); }
    }
  for (int e = 11; e < 1024; e++)
    for (int k = -5; k <= 5; k++) {
      double x = ext_f64(ext_b64(ldexp(1, e)) + (uint64_t)(int64_t)k);
      at64(x); at64(-x);
    }
  EXT1V(64, mathri_cotpi_p0, ref, 0, 0x1p-1074, 0x1p-1023, 100000); /* the same below 0x1.45f3p-1026 */
  EXT1V(64, mathri_cotpi_p0, ref, 0, -0x1p-1023, -0x1p-1074, 100000);
  for (uint64_t w = 1; w < UINT64_C(0x1000000000000); w += 1 + w / 16) { /* an overflow */
    EXT_BITS(mathri_cotpi_p0(ext_f64(w)), INFINITY);
    EXT_BITS(mathri_cotpi_p0(-ext_f64(w)), -INFINITY);
  }
  EXT_BITS(mathri_cotpi_p0(INFINITY), NAN);
  EXT_BITS(mathri_cotpi_p0(-INFINITY), NAN);
  EXT_BITS(mathri_cotpi_p0(NAN), NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
