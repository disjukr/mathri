/* hypot3f and hypot3, sqrt(x^2 + y^2 + z^2), against MPFR (tests/ext.h). */
#include "ext.h"

/* v, rounded toward zero and then to odd: a float or double is below or above the root exactly when it is
 * below or above v. */
static void to_odd(mpfr_t v, int inexact) {
  if (inexact && mpfr_min_prec(v) < mpfr_get_prec(v)) mpfr_nextabove(v);
}

static void ref(mpfr_t v, const mpfr_t x, const mpfr_t z, const mpfr_t u) {
  mpfr_t a, b, s;
  mpfr_ptr terms[3];
  if (mpfr_inf_p(x) || mpfr_inf_p(z) || mpfr_inf_p(u)) { mpfr_set_inf(v, 1); return; }
  if (mpfr_nan_p(x) || mpfr_nan_p(z) || mpfr_nan_p(u)) { mpfr_set_nan(v); return; }
  mpfr_inits2(128, a, b, s, (mpfr_ptr)0); /* squares of doubles are exact in 106 bits */
  mpfr_t c;
  mpfr_init2(c, 128);
  mpfr_sqr(a, x, MPFR_RNDN);
  mpfr_sqr(b, z, MPFR_RNDN);
  mpfr_sqr(c, u, MPFR_RNDN);
  terms[0] = a; terms[1] = b; terms[2] = c;
  mpfr_set_prec(s, mpfr_get_prec(v));
  int t = mpfr_sum(s, terms, 3, MPFR_RNDZ); /* one rounding of the exact sum */
  t |= mpfr_sqrt(v, s, MPFR_RNDZ);
  to_odd(v, t);
  mpfr_clears(a, b, c, s, (mpfr_ptr)0);
}

/* The three of the same magnitude: b and c random fractions of a, or close to it. */
#define NEAR(bits, fn, acc, lo, hi, n) do { \
    EXT_VARS(bits); mpfr_t u; mpfr_init2(u, 64); \
    for (long i = 0; i < (n); i++) { \
      volatile EXT_T##bits a = (EXT_T##bits)ext_input(bits, i | 2, lo, hi); \
      double f = (double)(ext_next() >> 11) * 0x1p-53, g = (double)(ext_next() >> 11) * 0x1p-53; \
      if (i & 2) g = ldexp(g, -(int)(ext_next() % 80)); \
      if (i & 4) f = 1 - (double)(ext_next() % 9) * 0x1p-52; \
      volatile EXT_T##bits b = (EXT_T##bits)(a * f), c = (EXT_T##bits)(a * g); \
      volatile EXT_T##bits p = i % 3 == 0 ? a : b, q = i % 3 == 0 ? b : i % 3 == 1 ? a : c, r = i % 3 == 2 ? a : c; \
      mpfr_set_d(ext_x, p, MPFR_RNDN); mpfr_set_d(ext_z, q, MPFR_RNDN); mpfr_set_d(u, r, MPFR_RNDN); \
      ref(ext_v, ext_x, ext_z, u); \
      EXT_MODES(volatile EXT_T##bits y = fn(p, q, r); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, p, q, y, ext_v)) \
    } \
    mpfr_clear(u); EXT_FREE; \
  } while (0)

/* Quadruples x^2 + y^2 + z^2 = w^2: exact results, and midpoints of floats when w has 25 bits. */
static void quads(void) {
  EXT_VARS(32);
  mpfr_t u;
  mpfr_init2(u, 64);
  for (long i = 0; i < 100000; i++) {
    /* (m^2+n^2-p^2-q^2, 2(mq+np), 2(nq-mp)) has norm m^2+n^2+p^2+q^2 */
    long m = (long)(ext_next() % 3000), n = (long)(ext_next() % 3000), p = (long)(ext_next() % 1000), q = (long)(ext_next() % 1000);
    float a = (float)(m * m + n * n - p * p - q * q), b = (float)(2 * (m * q + n * p)), c = (float)(2 * (n * q - m * p));
    mpfr_set_d(ext_x, a, MPFR_RNDN); mpfr_set_d(ext_z, b, MPFR_RNDN); mpfr_set_d(u, c, MPFR_RNDN);
    ref(ext_v, ext_x, ext_z, u);
    EXT_MODES(volatile float y = mathri_hypot3f_cr(a, b, c); fesetround(FE_TONEAREST);
              ext_one("mathri_hypot3f_cr", 32, EXT_CR, ext_m, a, b, y, ext_v))
    EXT_MODES(mathri_f32_in y = mathri_hypot3f_in(a, b, c); fesetround(FE_TONEAREST);
              ext_in("mathri_hypot3f_in", 32, ext_m, a, b, y.lo, y.hi, ext_v))
  }
  mpfr_clear(u);
  EXT_FREE;
}

#define M32 0x1.fffffep127
#define M64 0x1.fffffffffffffp1023

static void f32(void) {
  EXT3V(32, mathri_hypot3f_cr, ref, EXT_CR, -M32, M32, -M32, M32, -M32, M32, 80000);
  EXT3V(32, mathri_hypot3f_cr, ref, EXT_CR, -8, 8, -8, 8, -8, 8, 80000);
  NEAR(32, mathri_hypot3f_cr, EXT_CR, -M32, M32, 300000);
  NEAR(32, mathri_hypot3f_cr, EXT_CR, 1, 16, 300000);
  NEAR(32, mathri_hypot3f_cr, EXT_CR, -0x1p-125, 0x1p-125, 200000);
  quads();
  EXT3IN(32, mathri_hypot3f_in, ref, -M32, M32, -M32, M32, -M32, M32, 100000);
  EXT3IN(32, mathri_hypot3f_in, ref, -8, 8, -8, 8, -8, 8, 200000);
  /* results around the largest finite value */
  EXT3IN(32, mathri_hypot3f_in, ref, 0x1p126, 0x1.8p127, 0x1p126, 0x1.8p127, 0x1p126, 0x1.8p127, 100000);
  EXT3V(32, mathri_hypot3f_cr, ref, EXT_CR, 0x1p126, 0x1.8p127, 0x1p126, 0x1.8p127, 0x1p126, 0x1.8p127, 80000);
  EXT_BITS(mathri_hypot3f_in(2.0f, -3.0f, 6.0f).lo, 7.0);
  EXT_BITS(mathri_hypot3f_in(2.0f, -3.0f, 6.0f).hi, 7.0);
  EXT_BITS(mathri_hypot3f_in(0.0f, -0.0f, 0.0f).hi, 0.0);
  EXT_BITS(mathri_hypot3f_in(M32, M32, 0.0f).lo, M32);
  EXT_BITS(mathri_hypot3f_in(M32, M32, 0.0f).hi, INFINITY);
  EXT_BITS(mathri_hypot3f_in(NAN, 1.0f, -INFINITY).lo, INFINITY);
  EXT_BITS(mathri_hypot3f_in(NAN, 1.0f, 2.0f).lo, NAN);
  EXT_BITS(mathri_hypot3f_cr(2.0f, -3.0f, 6.0f), 7.0);
  EXT_BITS(mathri_hypot3f_cr(0.0f, -0.0f, -0.0f), 0.0);
  EXT_BITS(mathri_hypot3f_cr(INFINITY, NAN, 1.0f), INFINITY);
  EXT_BITS(mathri_hypot3f_cr(NAN, -INFINITY, NAN), INFINITY);
  EXT_BITS(mathri_hypot3f_cr(NAN, NAN, INFINITY), INFINITY);
  EXT_BITS(mathri_hypot3f_cr(NAN, 0.0f, 0.0f), NAN);
  EXT_BITS(mathri_hypot3f_cr(1.0f, 2.0f, NAN), NAN);
}

static void f64(void) {
  EXT3V(64, mathri_hypot3_p0, ref, 0, -M64, M64, -M64, M64, -M64, M64, 80000);
  EXT3V(64, mathri_hypot3_p0, ref, 0, -8, 8, -8, 8, -8, 8, 80000);
  NEAR(64, mathri_hypot3_p0, 0, -M64, M64, 300000);
  NEAR(64, mathri_hypot3_p0, 0, 1, 16, 300000);
  NEAR(64, mathri_hypot3_p0, 0, 0x1p-302, 0x1p-298, 100000);
  NEAR(64, mathri_hypot3_p0, 0, 0x1p298, 0x1p302, 100000);
  NEAR(64, mathri_hypot3_p0, 0, -0x1p-1020, 0x1p-1020, 200000);
  NEAR(64, mathri_hypot3_p0, 0, 0x1p1022, M64, 100000);
  EXT_BITS(mathri_hypot3_p0(2.0, -3.0, 6.0), 7.0);
  EXT_BITS(mathri_hypot3_p0(0.0, -0.0, -0.0), 0.0);
  EXT_BITS(mathri_hypot3_p0(INFINITY, NAN, 1.0), INFINITY);
  EXT_BITS(mathri_hypot3_p0(NAN, -INFINITY, NAN), INFINITY);
  EXT_BITS(mathri_hypot3_p0(NAN, NAN, INFINITY), INFINITY);
  EXT_BITS(mathri_hypot3_p0(NAN, 0.0, 0.0), NAN);
  EXT_BITS(mathri_hypot3_p0(1.0, 2.0, NAN), NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
