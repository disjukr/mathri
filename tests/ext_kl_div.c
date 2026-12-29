/* kl_divf and kl_div, x log(x/y) - x + y, against MPFR (tests/ext.h). Besides random pairs, pairs with x/y near 1, which random
 * ones never have: there the function is about (x - y)^2/(2x). */
#include "ext.h"

static void ref(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_div(r, x, y, MPFR_RNDN);
  mpfr_log(r, r, MPFR_RNDN);
  mpfr_mul(r, r, x, MPFR_RNDN);
  mpfr_sub(r, r, x, MPFR_RNDN);
  mpfr_add(r, r, y, MPFR_RNDN);
}

/* one pair, every mode: also never below 0, and +0 at x = y */
#define ONE(bits, fn, a, b) do { \
    volatile EXT_T##bits p = (a), q = (b); \
    mpfr_set_d(ext_x, p, MPFR_RNDN); mpfr_set_d(ext_z, q, MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
    EXT_MODES(volatile EXT_T##bits y = fn(p, q); fesetround(FE_TONEAREST); \
              ext_one(#fn, bits, 0, ext_m, p, q, y, ext_v); \
              if ((signbit(y) || (p == q && y != 0)) && ext_nbad++ < 40) \
                printf("BAD %s %s: (%a, %a) gives %a\n", #fn, ext_mname[ext_m], (double)p, (double)q, (double)y)) \
  } while (0)

/* y = x (1 + t), t of every magnitude from the last bit of x to 1, and x = y */
#define NEAR(bits, fn, lo, hi, n) do { \
    EXT_VARS(bits); \
    for (long i = 0; i < (n); i++) { \
      EXT_T##bits x = (EXT_T##bits)ext_input(bits, 2 * (i / 2) + 4, lo, hi); \
      double t = ldexp(1 + (double)(ext_next() >> 12) * 0x1p-52, -(int)(ext_next() % ((bits) == 32 ? 25 : 54))); \
      EXT_T##bits y = (EXT_T##bits)(ext_next() & 1 ? x + x * t : x / (1 + t)); \
      if (y > 0 && isfinite(y)) ONE(bits, fn, x, y); \
      ONE(bits, fn, x, x); \
    } \
    EXT_FREE; \
  } while (0)

/* the ratios around 16/15, 16/17, 32/31, 32/33 and 2^+-60, where the programs change method */
#define EDGE(bits, fn, lo, hi, n) do { \
    static const double r[] = {16.0 / 15, 16.0 / 17, 32.0 / 31, 32.0 / 33, 0x1p60, 0x1p-60, 0x1p-24, 0x1p-53}; \
    EXT_VARS(bits); \
    for (long i = 0; i < (n); i++) \
      for (size_t j = 0; j < sizeof r / sizeof *r; j++) { \
        EXT_T##bits x = (EXT_T##bits)ext_input(bits, 2 * i + 4, lo, hi); \
        EXT_T##bits y = (EXT_T##bits)(x / (r[j] * (1 + (double)((int)(ext_next() % 9) - 4) * ((bits) == 32 ? 0x1p-23 : 0x1p-52)))); \
        if (y > 0 && isfinite(y)) ONE(bits, fn, x, y); \
      } \
    EXT_FREE; \
  } while (0)

/* The SPMD versions, on L pairs at a time: random, and near x = y in every other lane. */
#define LANES(bits, L, fn, lo, hi, n) do { \
    EXT_VARS(bits); \
    for (long i = 4; i < (n); i += L) { \
      mathri_f##bits##x##L a, b, y; \
      for (int k = 0; k < L; k++) { \
        a[k] = (EXT_T##bits)ext_input(bits, i + k, lo, hi); \
        b[k] = k & 1 ? (EXT_T##bits)(a[k] * (1 + ldexp(1, -(int)(ext_next() % 20)))) \
                     : (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, lo, hi); \
        if (isinf(b[k])) b[k] = a[k]; /* y = +inf is no matter of the formula: ENDS */ \
      } \
      EXT_MODES(y = fn##_x##L(a, b); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, a[k], MPFR_RNDN); mpfr_set_d(ext_z, b[k], MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
          ext_one(#fn "_x" #L, bits, 0, ext_m, a[k], b[k], y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)

/* the inputs with no finite x, y > 0 */
#define ENDS(T, fn, tiny, big, nan_, inf_) do { \
    static const T pos[] = {tiny, 1, big}, all[] = {0, -(T)0, tiny, 1, big, inf_, -tiny, -1, -big, -inf_, nan_}; \
    for (size_t i = 0; i < sizeof all / sizeof *all; i++) { \
      EXT_BITS(fn(nan_, all[i]), NAN); EXT_BITS(fn(all[i], nan_), NAN); \
      if (isnan(all[i])) continue; \
      EXT_BITS(fn(-1, all[i]), INFINITY); EXT_BITS(fn(-inf_, all[i]), INFINITY); EXT_BITS(fn(-tiny, all[i]), INFINITY); \
      EXT_BITS(fn(all[i], -1), INFINITY); EXT_BITS(fn(all[i], -inf_), INFINITY); EXT_BITS(fn(all[i], -tiny), INFINITY); \
      if (all[i] >= 0) { EXT_BITS(fn(0, all[i]), fabs(all[i])); EXT_BITS(fn(-(T)0, all[i]), fabs(all[i])); } \
    } \
    for (size_t i = 0; i < 3; i++) { \
      EXT_BITS(fn(pos[i], 0), INFINITY); EXT_BITS(fn(pos[i], -(T)0), INFINITY); \
      EXT_BITS(fn(inf_, pos[i]), INFINITY); EXT_BITS(fn(pos[i], inf_), INFINITY); \
      EXT_BITS(fn(pos[i], pos[i]), 0.0); \
    } \
    EXT_BITS(fn(inf_, 0), INFINITY); EXT_BITS(fn(inf_, inf_), NAN); \
  } while (0)

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  EXT2(32, mathri_kl_divf_p0, ref, 0, 0x1p-149, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 200000);
  EXT2(32, mathri_kl_divf_p0, ref, 0, 0x1p-20, 1, 0x1p-20, 1, 200000);
  EXT2(32, mathri_kl_divf_p0, ref, 0, 0x1p-149, 0x1p-126, 0x1p-149, 0x1p-126, 50000);
  EXT2(32, mathri_kl_divf_p0, ref, 0, 0x1p120, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 50000); /* overflow */
  NEAR(32, mathri_kl_divf_p0, 0x1p-20, 1, 200000);
  NEAR(32, mathri_kl_divf_p0, 0x1p-149, 0x1.fffffep127, 200000);
  EDGE(32, mathri_kl_divf_p0, 0x1p-120, 0x1p120, 20000);
  LANES(32, 4, mathri_kl_divf_p0, 0x1p-149, 0x1.fffffep127, 40000);
  LANES(32, 8, mathri_kl_divf_p0, 0x1p-149, 0x1.fffffep127, 40000);
  LANES(32, 16, mathri_kl_divf_p0, 0x1p-20, 1, 40000);
  EXT2(64, mathri_kl_div_p0, ref, 0, 0x1p-1074, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000);
  EXT2(64, mathri_kl_div_p0, ref, 0, 0x1p-30, 1, 0x1p-30, 1, 200000);
  EXT2(64, mathri_kl_div_p0, ref, 0, 0x1p-1074, 0x1p-1000, 0x1p-1074, 0x1p-1000, 50000); /* subnormal results */
  EXT2(64, mathri_kl_div_p0, ref, 0, 0x1p1010, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 50000); /* overflow */
  EXT2(64, mathri_kl_div_p0, ref, 0, 0x1p-245, 0x1p-235, 0x1p235, 0x1p245, 50000); /* the ends of the hot range */
  EXT2(64, mathri_kl_div_p0, ref, 0, 0x1p235, 0x1p245, 0x1p-245, 0x1p-235, 50000);
  NEAR(64, mathri_kl_div_p0, 0x1p-30, 1, 200000);
  NEAR(64, mathri_kl_div_p0, 0x1p-1074, 0x1.fffffffffffffp1023, 200000);
  NEAR(64, mathri_kl_div_p0, 0x1p-1074, 0x1p-960, 50000);
  NEAR(64, mathri_kl_div_p0, 0x1p1000, 0x1.fffffffffffffp1023, 50000);
  EDGE(64, mathri_kl_div_p0, 0x1p-900, 0x1p900, 20000);
  LANES(64, 2, mathri_kl_div_p0, 0x1p-1074, 0x1.fffffffffffffp1023, 20000);
  LANES(64, 4, mathri_kl_div_p0, 0x1p-1074, 0x1.fffffffffffffp1023, 20000);
  LANES(64, 8, mathri_kl_div_p0, 0x1p-30, 1, 20000);
  ENDS(float, mathri_kl_divf_p0, 0x1p-149f, 0x1.fffffep127f, NAN, INFINITY);
  ENDS(double, mathri_kl_div_p0, 0x1p-1074, 0x1.fffffffffffffp1023, (double)NAN, (double)INFINITY);
  return ext_done();
}
