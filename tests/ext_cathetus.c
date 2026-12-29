/* cathetusf and cathetus, sqrt(x^2 - y^2), against MPFR (tests/ext.h). */
#include "ext.h"

/* v, rounded toward zero and then to odd: a float or double is below or above the root exactly when it is
 * below or above v. */
static void to_odd(mpfr_t v, int inexact) {
  if (inexact && mpfr_min_prec(v) < mpfr_get_prec(v)) mpfr_nextabove(v);
}

static void ref(mpfr_t v, const mpfr_t x, const mpfr_t z) {
  mpfr_t d;
  if (mpfr_inf_p(z) || mpfr_nan_p(x) || mpfr_nan_p(z)) { mpfr_set_nan(v); return; }
  if (mpfr_inf_p(x)) { mpfr_set_inf(v, 1); return; }
  mpfr_init2(d, mpfr_get_prec(v) + 64);
  int t = mpfr_fmms(d, x, x, z, z, MPFR_RNDZ); /* x*x - z*z, one rounding */
  t |= mpfr_sqrt(v, d, MPFR_RNDZ);
  to_odd(v, t);
  if (mpfr_zero_p(v)) mpfr_set_zero(v, 1);
  mpfr_clear(d);
}

/* |y| <= |x|: y a random fraction of x, or a few ulps below it. */
#define NEAR(bits, fn, acc, lo, hi, n) do { \
    EXT_VARS(bits); \
    for (long i = 0; i < (n); i++) { \
      volatile EXT_T##bits a = (EXT_T##bits)ext_input(bits, i | 2, lo, hi); \
      double f = (double)(ext_next() >> 11) * 0x1p-53; \
      if (i & 1) f = 1 - (double)(ext_next() % 9) * (bits == 32 ? 0x1p-24 : 0x1p-53); \
      else if (i & 2) f = ldexp(f, -(int)(ext_next() % 80)); \
      volatile EXT_T##bits b = (EXT_T##bits)(a * f); \
      mpfr_set_d(ext_x, a, MPFR_RNDN); mpfr_set_d(ext_z, b, MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
      EXT_MODES(volatile EXT_T##bits y = fn(a, b); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, a, b, y, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)

/* Pythagorean triples: exact results, and midpoints of floats when the leg has 25 bits. */
static void triples(void) {
  EXT_VARS(32);
  for (long i = 0; i < 100000; i++) {
    long m = 2 + (long)(ext_next() % 4000), k = 1 + (long)(ext_next() % (uint64_t)(m - 1));
    float a = (float)(m * m + k * k), b = (float)(i & 1 ? 2 * m * k : m * m - k * k);
    mpfr_set_d(ext_x, a, MPFR_RNDN); mpfr_set_d(ext_z, b, MPFR_RNDN); ref(ext_v, ext_x, ext_z);
    EXT_MODES(volatile float y = mathri_cathetusf_cr(a, b); fesetround(FE_TONEAREST);
              ext_one("mathri_cathetusf_cr", 32, EXT_CR, ext_m, a, b, y, ext_v))
  }
  EXT_FREE;
}

/* The interval version: triples, and y a few ulps below x. */
static void intervals(void) {
  EXT_VARS(32);
  for (long i = 0; i < 300000; i++) {
    float a, b;
    if (i < 100000) {
      long m = 2 + (long)(ext_next() % 4000), k = 1 + (long)(ext_next() % (uint64_t)(m - 1));
      a = (float)(m * m + k * k);
      b = (float)(i & 1 ? 2 * m * k : m * m - k * k);
    } else {
      uint32_t u = (uint32_t)ext_next() & 0x7fffffffu, d = (uint32_t)(ext_next() % (i & 1 ? 5 : 100000));
      if (i & 2) u &= 0x00ffffffu; /* subnormals and the lowest binade */
      if (u >= 0x7f800000u) u -= 0x00800000u;
      a = ext_f32(u);
      b = ext_f32(u > d ? u - d : 0);
    }
    mpfr_set_d(ext_x, a, MPFR_RNDN); mpfr_set_d(ext_z, b, MPFR_RNDN); ref(ext_v, ext_x, ext_z);
    EXT_MODES(mathri_f32_in y = mathri_cathetusf_in(a, b); fesetround(FE_TONEAREST);
              ext_in("mathri_cathetusf_in", 32, ext_m, a, b, y.lo, y.hi, ext_v))
  }
  EXT_FREE;
}

static void f32(void) {
  intervals();
  EXT2IN(32, mathri_cathetusf_in, ref, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXT2IN(32, mathri_cathetusf_in, ref, -8, 8, -8, 8, 100000);
  EXT_BITS(mathri_cathetusf_in(5.0f, 3.0f).lo, 4.0);
  EXT_BITS(mathri_cathetusf_in(5.0f, 3.0f).hi, 4.0);
  EXT_BITS(mathri_cathetusf_in(3.0f, -3.0f).lo, 0.0);
  EXT_BITS(mathri_cathetusf_in(3.0f, -3.0f).hi, 0.0);
  EXT_BITS(mathri_cathetusf_in(3.0f, 5.0f).lo, NAN);
  EXT_BITS(mathri_cathetusf_in(-INFINITY, 5.0f).hi, INFINITY);
  EXT_BITS(mathri_cathetusf_in(NAN, 0.0f).hi, NAN);
  EXT2(32, mathri_cathetusf_cr, ref, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  NEAR(32, mathri_cathetusf_cr, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, 400000);
  NEAR(32, mathri_cathetusf_cr, EXT_CR, 1, 16, 400000);
  NEAR(32, mathri_cathetusf_cr, EXT_CR, -0x1p-125, 0x1p-125, 200000);
  triples();
  EXT_BITS(mathri_cathetusf_cr(5.0f, 3.0f), 4.0);
  EXT_BITS(mathri_cathetusf_cr(-5.0f, -4.0f), 3.0);
  EXT_BITS(mathri_cathetusf_cr(3.0f, -3.0f), 0.0);
  EXT_BITS(mathri_cathetusf_cr(0.0f, -0.0f), 0.0);
  EXT_BITS(mathri_cathetusf_cr(3.0f, 5.0f), NAN);
  EXT_BITS(mathri_cathetusf_cr(INFINITY, 5.0f), INFINITY);
  EXT_BITS(mathri_cathetusf_cr(-INFINITY, -5.0f), INFINITY);
  EXT_BITS(mathri_cathetusf_cr(INFINITY, INFINITY), NAN);
  EXT_BITS(mathri_cathetusf_cr(5.0f, INFINITY), NAN);
  EXT_BITS(mathri_cathetusf_cr(INFINITY, NAN), NAN);
  EXT_BITS(mathri_cathetusf_cr(NAN, 0.0f), NAN);
  EXT_BITS(mathri_cathetusf_cr(1.0f, NAN), NAN);
}

static void f64(void) {
  EXT2(64, mathri_cathetus_p0, ref, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  NEAR(64, mathri_cathetus_p0, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 300000);
  NEAR(64, mathri_cathetus_p0, 0, 1, 16, 300000);
  NEAR(64, mathri_cathetus_p0, 0, 0x1p-302, 0x1p-298, 100000);
  NEAR(64, mathri_cathetus_p0, 0, 0x1p298, 0x1p302, 100000);
  NEAR(64, mathri_cathetus_p0, 0, -0x1p-1020, 0x1p-1020, 200000);
  NEAR(64, mathri_cathetus_p0, 0, 0x1p1022, 0x1.fffffffffffffp1023, 100000);
  EXT_BITS(mathri_cathetus_p0(5.0, 3.0), 4.0);
  EXT_BITS(mathri_cathetus_p0(-5.0, -4.0), 3.0);
  EXT_BITS(mathri_cathetus_p0(3.0, -3.0), 0.0);
  EXT_BITS(mathri_cathetus_p0(0.0, -0.0), 0.0);
  EXT_BITS(mathri_cathetus_p0(3.0, 5.0), NAN);
  EXT_BITS(mathri_cathetus_p0(INFINITY, 5.0), INFINITY);
  EXT_BITS(mathri_cathetus_p0(-INFINITY, -5.0), INFINITY);
  EXT_BITS(mathri_cathetus_p0(INFINITY, INFINITY), NAN);
  EXT_BITS(mathri_cathetus_p0(5.0, INFINITY), NAN);
  EXT_BITS(mathri_cathetus_p0(INFINITY, NAN), NAN);
  EXT_BITS(mathri_cathetus_p0(NAN, 0.0), NAN);
  EXT_BITS(mathri_cathetus_p0(1.0, NAN), NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
