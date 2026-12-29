/* zetaf(s, q) and zeta(s, q), the Hurwitz zeta function, against its definition with MPFR (tests/ext.h): the sum of the first
 * terms and Euler and Maclaurin's formula for the rest, over the finite domain, along the curves where the result
 * leaves the format, beside the pole, and at the special inputs. */
#include <float.h>
#include "ext.h"

#define PREC 200
#define TERMS 30
static mpfr_t bern[TERMS + 1]; /* B_2k/(2k)! = (-1)^(k+1) 2 zeta(2k)/(2 pi)^(2k) */

static void init_bern(void) {
  mpfr_t p, w;
  mpfr_inits2(PREC, p, w, (mpfr_ptr)0);
  mpfr_const_pi(p, MPFR_RNDN); mpfr_mul_2ui(p, p, 1, MPFR_RNDN); mpfr_sqr(p, p, MPFR_RNDN);
  mpfr_set_ui(w, 2, MPFR_RNDN);
  for (int k = 1; k <= TERMS; k++) {
    mpfr_init2(bern[k], PREC);
    mpfr_div(w, w, p, MPFR_RNDN);
    mpfr_zeta_ui(bern[k], 2 * (unsigned long)k, MPFR_RNDN);
    mpfr_mul(bern[k], bern[k], w, MPFR_RNDN);
    if (k % 2 == 0) mpfr_neg(bern[k], bern[k], MPFR_RNDN);
  }
  mpfr_clears(p, w, (mpfr_ptr)0);
}

static void ref_zeta(mpfr_t y, const mpfr_t s, const mpfr_t q) {
  mpfr_t sum, t, x, m, r;
  mpfr_inits2(PREC, sum, t, x, r, (mpfr_ptr)0);
  mpfr_init2(m, 64);
  mpfr_neg(m, s, MPFR_RNDN);
  mpfr_set_ui(sum, 0, MPFR_RNDN);
  double sd = mpfr_get_d(s, MPFR_RNDU);
  int big = sd > 1100; /* there the first terms are all */
  long n = 40 + (big ? 0 : (long)sd);
  for (long i = 0; i < n; i++) {
    mpfr_add_si(x, q, i, MPFR_RNDN);
    mpfr_pow(t, x, m, MPFR_RNDN);
    mpfr_add(sum, sum, t, MPFR_RNDN);
    if (mpfr_cmp(x, s) < 0 && mpfr_get_exp(t) < mpfr_get_exp(sum) - 170) { big = 1; break; } /* the rest is below 4 t */
  }
  if (!big) {
    mpfr_add_si(x, q, n, MPFR_RNDN);
    mpfr_pow(t, x, m, MPFR_RNDN);                                                   /* x^-s */
    mpfr_sub_ui(r, s, 1, MPFR_RNDN); mpfr_div(r, x, r, MPFR_RNDN);
    mpfr_mul(r, r, t, MPFR_RNDN); mpfr_add(sum, sum, r, MPFR_RNDN);                 /* x^(1-s)/(s-1) */
    mpfr_div_2ui(r, t, 1, MPFR_RNDN); mpfr_add(sum, sum, r, MPFR_RNDN);
    mpfr_mul(t, t, s, MPFR_RNDN); mpfr_div(t, t, x, MPFR_RNDN);                     /* s x^(-s-1) */
    for (int k = 1; k <= TERMS; k++) {
      mpfr_mul(r, t, bern[k], MPFR_RNDN); mpfr_add(sum, sum, r, MPFR_RNDN);
      for (int j = 2 * k - 1; j <= 2 * k; j++) {
        mpfr_add_si(r, s, j, MPFR_RNDN); mpfr_div(r, r, x, MPFR_RNDN); mpfr_mul(t, t, r, MPFR_RNDN);
      }
    }
  }
  mpfr_set(y, sum, MPFR_RNDN);
  mpfr_clears(sum, t, x, m, r, (mpfr_ptr)0);
}

/* The SPMD versions, on L pairs at a time (tests/ext.h has them for one argument only). */
#define LANES(bits, L, fn, lo, hi, lo2, hi2, n) do { \
    EXT_VARS(bits); \
    for (long i = 4; i < (n); i += L) { \
      mathri_f##bits##x##L a, b, y; \
      for (int k = 0; k < L; k++) { \
        a[k] = (EXT_T##bits)ext_input(bits, i + k, lo, hi); \
        b[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, lo2, hi2); \
      } \
      EXT_MODES(y = fn##_x##L(a, b); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, a[k], MPFR_RNDN); mpfr_set_d(ext_z, b[k], MPFR_RNDN); ref_zeta(ext_v, ext_x, ext_z); \
          ext_one(#fn "_x" #L, bits, 0, ext_m, a[k], b[k], y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)
#define P0(lo, hi, lo2, hi2, n) do { \
    EXT2(32, mathri_zetaf_p0, ref_zeta, 0, lo, hi, lo2, hi2, n); LANES(32, 4, mathri_zetaf_p0, lo, hi, lo2, hi2, (n) / 32); \
    LANES(32, 8, mathri_zetaf_p0, lo, hi, lo2, hi2, (n) / 32); LANES(32, 16, mathri_zetaf_p0, lo, hi, lo2, hi2, (n) / 32); \
  } while (0)

#define D0(lo, hi, lo2, hi2, n) do { \
    EXT2(64, mathri_zeta_p0, ref_zeta, 0, lo, hi, lo2, hi2, n); LANES(64, 2, mathri_zeta_p0, lo, hi, lo2, hi2, (n) / 32); \
    LANES(64, 4, mathri_zeta_p0, lo, hi, lo2, hi2, (n) / 32); LANES(64, 8, mathri_zeta_p0, lo, hi, lo2, hi2, (n) / 32); \
  } while (0)

static double unit(void) { return ext_next() * 0x1p-64; }

static void binary64(void) {
  const double one = 1 + DBL_EPSILON, min = 0x1p-1074, max = DBL_MAX;
  D0(one, 20, 0x1p-20, 100, 60000);
  D0(one, 5, 0x1p-9, 15, 40000);
  D0(one, 2048, 0x1p-3, 10, 20000);
  D0(one, 400, 0.5, 1000, 20000);
  D0(one, 1 + 0x1p-20, min, max, 20000);
  D0(one, 40, min, max, 20000);
  D0(200, 3000, 0.5, 2, 5000);
  D0(1000, max, 1 - 0x1p-20, 1 + 0x1p-20, 5000);
  D0(one, max, min, max, 20000);
  /* q^-s near the ends of binary64, the slow path's gate and the powers that are dropped */
  static const double e[] = {1024, 890, 880, -624, -1022, -1074, -1136};
  for (int i = 0; i < 4000; i++) {
    double s = exp2(unit() * 11.5) + 0x1p-20;
    for (int k = 0; k < 7; k++) {
      double q = exp2(-(e[k] + (unit() - 0.5) * 2) / s);
      if (s > 1 && q >= min && q <= max) EXT2(64, mathri_zeta_p0, ref_zeta, 0, s, s, q, q, 1);
    }
  }
  /* where the formula changes: q = 14, q = 1, q = 1/256, q = 2^75, 3/8 q = s, s = 2048 */
  static const double at[] = {14, 1, 1.0 / 256, 0x1p75, 0x1p-1022};
  for (int i = 0; i < 4000; i++) {
    double s = exp2(unit() * 6) + 0x1p-30, d = 1 + (unit() - 0.5) * exp2(-52 * unit());
    if (s > 1) for (int k = 0; k < 5; k++) EXT2(64, mathri_zeta_p0, ref_zeta, 0, s, s, at[k] * d, at[k] * d, 1);
    double q = 14 + unit() * exp2(unit() * 12), t = 0.375 * q * d;
    if (t > 1) EXT2(64, mathri_zeta_p0, ref_zeta, 0, t, t, q, q, 1);
    double v = 2048 * d, w = exp2((unit() - 0.5) * 1.1);
    EXT2(64, mathri_zeta_p0, ref_zeta, 0, v, v, w, w, 1);
  }
#define Z mathri_zeta_p0
  static const double odd[] = {1, 2.5, 3000, 0x1p-52, INFINITY};
  for (int i = 0; i < 5; i++) {
    const volatile double s = 1 + odd[i];
    EXT_BITS(Z(1, odd[i]), INFINITY); EXT_BITS(Z(0.5, odd[i]), NAN); EXT_BITS(Z(-INFINITY, odd[i]), NAN);
    EXT_BITS(Z(-2, odd[i]), NAN); EXT_BITS(Z(NAN, odd[i]), NAN); EXT_BITS(Z(s, INFINITY), 0.0);
    EXT_BITS(Z(s, 0.0), INFINITY); EXT_BITS(Z(s, -0.0), INFINITY); EXT_BITS(Z(s, -1), INFINITY); EXT_BITS(Z(s, -7), INFINITY);
    EXT_BITS(Z(s, -0x1p1000), INFINITY); EXT_BITS(Z(s, -0x1.ffffffffffffep51), INFINITY); EXT_BITS(Z(s, -0x1.fffffffffffffp51), NAN);
    EXT_BITS(Z(s, -0.5), NAN); EXT_BITS(Z(s, -2.25), NAN); EXT_BITS(Z(s, -0x1p-1074), NAN); EXT_BITS(Z(s, -INFINITY), NAN);
    EXT_BITS(Z(s, NAN), NAN);
  }
  EXT_BITS(Z(1, -0.5), INFINITY); EXT_BITS(Z(1, 0), INFINITY); EXT_BITS(Z(1, NAN), NAN); EXT_BITS(Z(1, -INFINITY), INFINITY);
  EXT_BITS(Z(INFINITY, 0.75), INFINITY); EXT_BITS(Z(INFINITY, 1), 1.0); EXT_BITS(Z(INFINITY, 1.5), 0.0);
#undef Z
}

#define ONE 0x1.000002p0
#define MAX 0x1.fffffep127

int main(void) {
  init_bern();
  P0(ONE, 20, 0x1p-20, 100, 20000);
  P0(ONE, 260, 0x1p-3, 10, 10000);
  P0(ONE, 1.001, 0x1p-149, MAX, 10000);
  P0(ONE, 40, 0x1p-149, MAX, 10000);
  P0(200, 1000, 0.5, 2, 2000);
  P0(1000, MAX, 0x1.ffff00p-1, 0x1.0001p0, 5000);
  P0(ONE, MAX, 0x1p-149, MAX, 10000);
  for (int i = 0; i < 4000; i++) { /* q^-s near 2^128, 2^-126 and 2^-149 */
    float s = (float)exp2(ext_next() * 0x1p-64 * 10) + 0x1p-20f;
    static const double e[3] = {128, -126, -149};
    for (int k = 0; k < 3; k++) {
      float q = (float)exp2(-(e[k] + (ext_next() * 0x1p-64 - 0.5) * 2) / s);
      if (s > 1 && q <= MAX) EXT2(32, mathri_zetaf_p0, ref_zeta, 0, s, s, q, q, 1);
    }
  }
#define Z mathri_zetaf_p0
  static const float odd[] = {1, 2.5f, 300, 0x1p-149f, INFINITY};
  for (int i = 0; i < 5; i++) {
    const volatile float s = 1 + odd[i];
    EXT_BITS(Z(1, odd[i]), INFINITY); EXT_BITS(Z(0.5f, odd[i]), NAN); EXT_BITS(Z(-INFINITY, odd[i]), NAN);
    EXT_BITS(Z(-2, odd[i]), NAN); EXT_BITS(Z(NAN, odd[i]), NAN); EXT_BITS(Z(s, INFINITY), s == 1 ? INFINITY : 0.0);
    if (s == 1) continue;
    EXT_BITS(Z(s, 0.0f), INFINITY); EXT_BITS(Z(s, -0.0f), INFINITY); EXT_BITS(Z(s, -1), INFINITY); EXT_BITS(Z(s, -7), INFINITY);
    EXT_BITS(Z(s, -0x1p100f), INFINITY); EXT_BITS(Z(s, -0x1.fffffcp22f), INFINITY); EXT_BITS(Z(s, -0x1.fffffep22f), NAN);
    EXT_BITS(Z(s, -0.5f), NAN); EXT_BITS(Z(s, -2.25f), NAN); EXT_BITS(Z(s, -0x1p-149f), NAN); EXT_BITS(Z(s, -INFINITY), NAN);
    EXT_BITS(Z(s, NAN), NAN);
  }
  EXT_BITS(Z(1, -0.5f), INFINITY); EXT_BITS(Z(1, 0), INFINITY); EXT_BITS(Z(1, NAN), NAN); EXT_BITS(Z(1, -INFINITY), INFINITY);
  EXT_BITS(Z(INFINITY, 0.75f), INFINITY); EXT_BITS(Z(INFINITY, 1), 1.0); EXT_BITS(Z(INFINITY, 1.5f), 0.0);
  binary64();
  return ext_done();
}
