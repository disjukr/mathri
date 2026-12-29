/* The harness of tests/ext_<func>.c: public functions of any family against a reference written with
 * MPFR. A test defines references
 *
 *     static void ref_f(mpfr_t y, const mpfr_t x);                  (one argument)
 *     static void ref_g(mpfr_t y, const mpfr_t a, const mpfr_t b);  (two)
 *
 * whose result is right to well beyond EXT_ERR (2^-100, relative; a reference that cancels sets its
 * own temporaries' precision). y has 400 bits for binary32 and 2400 for binary64, so that a directed
 * mode sees on which side of 1 the value e^(x^2) of a subnormal x lies: temporaries that such a
 * difference goes through take mpfr_get_prec(y). It calls, for every public name,
 *
 *     EXT1(32, mathri_gdf_cr, ref_gd, EXT_CR, lo, hi, n);   the scalar name
 *     EXT1V(32, mathri_gdf_cr, ref_gd, EXT_CR, lo, hi, n);  the same and its SPMD versions
 *     EXT1IN(32, mathri_gdf_in, ref_gd, lo, hi, n);         an interval version
 *     EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, lo, hi, n);   a sine and a cosine, SPMD too
 *     EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, lo, hi, lo2, hi2, n);
 *     EXT3V(64, mathri_hypot3_p0, ref_hypot3, 0, lo, hi, lo2, hi2, lo3, hi3, n);   three arguments, SPMD too
 *     EXTNV(64, mathri_jn_p1, ref_jn, 1, nlo, nhi, lo, hi, n);   ref_jn(y, n, x) of a long n first, SPMD too
 *
 * with the accuracy EXT_CR or the N of _pN: n random inputs of [lo, hi], half uniform and half
 * uniform in the word (every exponent alike), with the ends, in RN, RD, RU and RZ. Correct rounding
 * is compared bit for bit, an error in ulps of the exact result, an interval's ends with the
 * directed roundings. Special inputs (NaN, infinities, zeros, poles) are the test's own: EXT_BITS.
 * main ends with `return ext_done();`. tools/check_ext.py builds and runs. */
#ifndef MATHRI_TESTS_EXT_H
#define MATHRI_TESTS_EXT_H
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri_special.h"

#define EXT_CR (-1)
#define EXT_ERR 100

static long ext_nbad, ext_n;
static uint64_t ext_s = 20261225;
static const int ext_modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t ext_rnd[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *const ext_mname[4] = {"RN", "RD", "RU", "RZ"};

static inline uint64_t ext_next(void) { /* splitmix64 */
  uint64_t z = (ext_s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static inline uint32_t ext_b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline uint64_t ext_b64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline float ext_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static inline double ext_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

/* The words in the order of the numbers, for inputs uniform in the word. */
static inline int64_t ext_ord(int bits, double x) {
  if (bits == 32) { uint32_t u = ext_b32((float)x); return u >> 31 ? -(int64_t)(u & 0x7fffffffu) : (int64_t)u; }
  uint64_t u = ext_b64(x);
  return u >> 63 ? -(int64_t)(u & INT64_MAX) : (int64_t)u;
}
static inline double ext_unord(int bits, int64_t k) {
  double a = bits == 32 ? (double)ext_f32((uint32_t)(k < 0 ? -k : k)) : ext_f64((uint64_t)(k < 0 ? -k : k));
  return k < 0 ? -a : a;
}
static inline double ext_input(int bits, long i, double lo, double hi) {
  if (i == 0) return lo;
  if (i == 1) return hi;
  double x;
  if (i & 1) {
    x = lo + (double)(ext_next() >> 11) * 0x1p-53 * (hi - lo);
    if (bits == 32) x = (double)(float)x;
  } else {
    int64_t a = ext_ord(bits, lo), b = ext_ord(bits, hi);
    x = ext_unord(bits, a + (int64_t)(ext_next() % ((uint64_t)b - (uint64_t)a + 1)));
  }
  return x < lo ? lo : x > hi ? hi : x;
}

/* v rounded to the format in the mode, subnormals and overflow included. */
static inline double ext_round(int bits, const mpfr_t v, mpfr_rnd_t r) {
  return bits == 32 ? (double)mpfr_get_flt(v, r) : mpfr_get_d(v, r);
}

/* A result y of the mode m against the exact value v. */
static inline void ext_one(const char *name, int bits, int acc, int m, double a, double b, double y,
                           const mpfr_t v) {
  ext_n++;
  double want = ext_round(bits, v, ext_rnd[acc == EXT_CR ? m : 0]);
  int ok;
  double err = 0;
  if (mpfr_nan_p(v)) ok = isnan(y);
  else if (acc == EXT_CR || mpfr_inf_p(v)) ok = y == want;
  else if (!isfinite(y)) ok = !isfinite(want) && y == want;
  else {
    mpfr_t d;
    mpfr_init2(d, 320);
    int emin = bits == 32 ? -149 : -1074, p = bits == 32 ? 24 : 53;
    long e = mpfr_zero_p(v) ? emin : (long)mpfr_get_exp(v) - p;
    if (e < emin) e = emin;
    mpfr_sub_d(d, v, y, MPFR_RNDN);
    mpfr_div_2si(d, d, e, MPFR_RNDN);
    err = fabs(mpfr_get_d(d, MPFR_RNDA));
    ok = err <= ldexp(1, acc);
    mpfr_clear(d);
  }
  if (!ok && ext_nbad++ < 40)
    printf("BAD %s %s: (%a, %a) gives %a, want %a (error %.4g ulp)\n", name, ext_mname[m], a, b, y, want, err);
}
static inline void ext_in(const char *name, int bits, int m, double a, double b, double lo, double hi,
                          const mpfr_t v) {
  ext_n++;
  double l = ext_round(bits, v, MPFR_RNDD), h = ext_round(bits, v, MPFR_RNDU);
  if (!(mpfr_nan_p(v) ? isnan(lo) && isnan(hi) : lo == l && hi == h) && ext_nbad++ < 40)
    printf("BAD %s %s: (%a, %a) gives [%a, %a], want [%a, %a]\n", name, ext_mname[m], a, b, lo, hi, l, h);
}

#define EXT_T32 float
#define EXT_T64 double
#define EXT_VARS(bits) mpfr_t ext_x, ext_z, ext_v; mpfr_inits2(64, ext_x, ext_z, (mpfr_ptr)0); mpfr_init2(ext_v, (bits) == 32 ? 400 : 2400)
#define EXT_FREE mpfr_clears(ext_x, ext_z, ext_v, (mpfr_ptr)0)
#define EXT_MODES(call) for (int ext_m = 0; ext_m < 4; ext_m++) { fesetround(ext_modes[ext_m]); call; }

#define EXT1(bits, fn, ref, acc, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); ref(ext_v, ext_x); \
      EXT_MODES(volatile EXT_T##bits ext_y = fn(ext_a); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, ext_a, 0, ext_y, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT1IN(bits, fn, ref, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); ref(ext_v, ext_x); \
      EXT_MODES(mathri_f##bits##_in ext_y = fn(ext_a); fesetround(FE_TONEAREST); \
                ext_in(#fn, bits, ext_m, ext_a, 0, ext_y.lo, ext_y.hi, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT1L(bits, L, fn, ref, acc, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a, ext_y; \
      for (int k = 0; k < L; k++) ext_a[k] = (EXT_T##bits)ext_input(bits, ext_i + k, ext_lo, ext_hi); \
      EXT_MODES(ext_y = fn##_x##L(ext_a); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, ext_a[k], MPFR_RNDN); ref(ext_v, ext_x); \
          ext_one(#fn "_x" #L, bits, acc, ext_m, ext_a[k], 0, ext_y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT1SCL(bits, L, fn, refs, refc, acc, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a; \
      mathri_f##bits##x##L##_sincos ext_y; \
      mpfr_set_prec(ext_z, 400); \
      for (int k = 0; k < L; k++) ext_a[k] = (EXT_T##bits)ext_input(bits, ext_i + k, ext_lo, ext_hi); \
      EXT_MODES(ext_y = fn##_x##L(ext_a); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, ext_a[k], MPFR_RNDN); refs(ext_v, ext_x); refc(ext_z, ext_x); \
          ext_one(#fn "_x" #L " sin", bits, acc, ext_m, ext_a[k], 0, ext_y.sin[k], ext_v); \
          ext_one(#fn "_x" #L " cos", bits, acc, ext_m, ext_a[k], 0, ext_y.cos[k], ext_z); }) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT1SCL32(fn, refs, refc, acc, ext_lo, ext_hi, n) \
  EXT1SCL(32, 4, fn, refs, refc, acc, ext_lo, ext_hi, n); EXT1SCL(32, 8, fn, refs, refc, acc, ext_lo, ext_hi, n); EXT1SCL(32, 16, fn, refs, refc, acc, ext_lo, ext_hi, n)
#define EXT1SCL64(fn, refs, refc, acc, ext_lo, ext_hi, n) \
  EXT1SCL(64, 2, fn, refs, refc, acc, ext_lo, ext_hi, n); EXT1SCL(64, 4, fn, refs, refc, acc, ext_lo, ext_hi, n); EXT1SCL(64, 8, fn, refs, refc, acc, ext_lo, ext_hi, n)
#define EXT1SC(bits, fn, refs, refc, acc, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    mpfr_set_prec(ext_z, 400); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); refs(ext_v, ext_x); refc(ext_z, ext_x); \
      EXT_MODES(mathri_f##bits##_sincos ext_y = fn(ext_a); fesetround(FE_TONEAREST); \
                ext_one(#fn " sin", bits, acc, ext_m, ext_a, 0, ext_y.sin, ext_v); \
                ext_one(#fn " cos", bits, acc, ext_m, ext_a, 0, ext_y.cos, ext_z)) \
    } \
    EXT_FREE; \
    EXT1SCL##bits(fn, refs, refc, acc, ext_lo, ext_hi, (n) / 8); \
  } while (0)
#define EXT_LANES32(fn, ref, acc, ext_lo, ext_hi, n) \
  EXT1L(32, 4, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(32, 8, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(32, 16, fn, ref, acc, ext_lo, ext_hi, n)
#define EXT_LANES64(fn, ref, acc, ext_lo, ext_hi, n) \
  EXT1L(64, 2, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(64, 4, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(64, 8, fn, ref, acc, ext_lo, ext_hi, n)
#define EXT1V(bits, fn, ref, acc, ext_lo, ext_hi, n) do { \
    EXT1(bits, fn, ref, acc, ext_lo, ext_hi, n); EXT_LANES##bits(fn, ref, acc, ext_lo, ext_hi, (n) / 8); \
  } while (0)
#define EXT2(bits, fn, ref, acc, ext_lo, ext_hi, ext_lo2, ext_hi2, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      volatile EXT_T##bits ext_b = (EXT_T##bits)ext_input(bits, ext_i < 4 ? ext_i >> 1 : (long)(ext_next() >> 2) | 2, ext_lo2, ext_hi2); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); mpfr_set_d(ext_z, ext_b, MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
      EXT_MODES(volatile EXT_T##bits ext_y = fn(ext_a, ext_b); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, ext_a, ext_b, ext_y, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT2IN(bits, fn, ref, ext_lo, ext_hi, ext_lo2, ext_hi2, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      volatile EXT_T##bits ext_b = (EXT_T##bits)ext_input(bits, ext_i < 4 ? ext_i >> 1 : (long)(ext_next() >> 2) | 2, ext_lo2, ext_hi2); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); mpfr_set_d(ext_z, ext_b, MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
      EXT_MODES(mathri_f##bits##_in ext_y = fn(ext_a, ext_b); fesetround(FE_TONEAREST); \
                ext_in(#fn, bits, ext_m, ext_a, ext_b, ext_y.lo, ext_y.hi, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)

/* Three arguments; ref(v, x, z, u). A report names the first two. */
#define EXT3L(bits, L, fn, ref, acc, ext_lo, ext_hi, ext_lo2, ext_hi2, ext_lo3, ext_hi3, n) do { \
    EXT_VARS(bits); mpfr_t ext_u; mpfr_init2(ext_u, 64); \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a, ext_b, ext_c, ext_y; \
      for (int k = 0; k < L; k++) { \
        ext_a[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2), ext_lo, ext_hi); \
        ext_b[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2), ext_lo2, ext_hi2); \
        ext_c[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2), ext_lo3, ext_hi3); } \
      EXT_MODES(ext_y = fn##_x##L(ext_a, ext_b, ext_c); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, ext_a[k], MPFR_RNDN); mpfr_set_d(ext_z, ext_b[k], MPFR_RNDN); \
          mpfr_set_d(ext_u, ext_c[k], MPFR_RNDN); ref(ext_v, ext_x, ext_z, ext_u); \
          ext_one(#fn "_x" #L, bits, acc, ext_m, ext_a[k], ext_b[k], ext_y[k], ext_v); }) \
    } \
    mpfr_clear(ext_u); EXT_FREE; \
  } while (0)
#define EXT3(bits, fn, ref, acc, ext_lo, ext_hi, ext_lo2, ext_hi2, ext_lo3, ext_hi3, n) do { \
    EXT_VARS(bits); mpfr_t ext_u; mpfr_init2(ext_u, 64); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      long ext_j = ext_i < 8 ? ext_i >> 1 & 1 : (long)(ext_next() >> 2) | 2, ext_k = ext_i < 8 ? ext_i >> 2 : (long)(ext_next() >> 2) | 2; \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i < 8 ? ext_i & 1 : ext_i, ext_lo, ext_hi); \
      volatile EXT_T##bits ext_b = (EXT_T##bits)ext_input(bits, ext_j, ext_lo2, ext_hi2); \
      volatile EXT_T##bits ext_c = (EXT_T##bits)ext_input(bits, ext_k, ext_lo3, ext_hi3); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); mpfr_set_d(ext_z, ext_b, MPFR_RNDN); \
      mpfr_set_d(ext_u, ext_c, MPFR_RNDN); ref(ext_v, ext_x, ext_z, ext_u); \
      EXT_MODES(volatile EXT_T##bits ext_y = fn(ext_a, ext_b, ext_c); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, ext_a, ext_b, ext_y, ext_v)) \
    } \
    mpfr_clear(ext_u); EXT_FREE; \
  } while (0)
#define EXT3L32(fn, ref, acc, l1, h1, l2, h2, l3, h3, n) \
  EXT3L(32, 4, fn, ref, acc, l1, h1, l2, h2, l3, h3, n); EXT3L(32, 8, fn, ref, acc, l1, h1, l2, h2, l3, h3, n); EXT3L(32, 16, fn, ref, acc, l1, h1, l2, h2, l3, h3, n)
#define EXT3L64(fn, ref, acc, l1, h1, l2, h2, l3, h3, n) \
  EXT3L(64, 2, fn, ref, acc, l1, h1, l2, h2, l3, h3, n); EXT3L(64, 4, fn, ref, acc, l1, h1, l2, h2, l3, h3, n); EXT3L(64, 8, fn, ref, acc, l1, h1, l2, h2, l3, h3, n)
#define EXT3V(bits, fn, ref, acc, l1, h1, l2, h2, l3, h3, n) do { \
    EXT3(bits, fn, ref, acc, l1, h1, l2, h2, l3, h3, n); EXT3L##bits(fn, ref, acc, l1, h1, l2, h2, l3, h3, (n) / 8); \
  } while (0)

/* An interval version of three arguments. */
#define EXT3IN(bits, fn, ref, ext_lo, ext_hi, ext_lo2, ext_hi2, ext_lo3, ext_hi3, n) do { \
    EXT_VARS(bits); mpfr_t ext_u; mpfr_init2(ext_u, 64); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      volatile EXT_T##bits ext_b = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, ext_lo2, ext_hi2); \
      volatile EXT_T##bits ext_c = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, ext_lo3, ext_hi3); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); mpfr_set_d(ext_z, ext_b, MPFR_RNDN); mpfr_set_d(ext_u, ext_c, MPFR_RNDN); \
      ref(ext_v, ext_x, ext_z, ext_u); \
      EXT_MODES(mathri_f##bits##_in ext_y = fn(ext_a, ext_b, ext_c); fesetround(FE_TONEAREST); \
                ext_in(#fn, bits, ext_m, ext_a, ext_b, ext_y.lo, ext_y.hi, ext_v)) \
    } \
    mpfr_clear(ext_u); EXT_FREE; \
  } while (0)

/* An integer of [nlo, nhi], uniform, an int32_t (C's int) that the public name takes first; ref(v, n, x). */
#define EXTNL(bits, L, fn, ref, acc, nlo, nhi, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a, ext_y; mathri_i32x##L ext_k; \
      for (int k = 0; k < L; k++) { \
        ext_k[k] = (int32_t)((nlo) + (int64_t)(ext_next() % ((uint64_t)(nhi) - (uint64_t)(nlo) + 1))); \
        ext_a[k] = (EXT_T##bits)ext_input(bits, ext_i + k, ext_lo, ext_hi); } \
      EXT_MODES(ext_y = fn##_x##L(ext_k, ext_a); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, ext_a[k], MPFR_RNDN); ref(ext_v, (long)ext_k[k], ext_x); \
          ext_one(#fn "_x" #L, bits, acc, ext_m, (double)ext_k[k], ext_a[k], ext_y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)
#define EXTN(bits, fn, ref, acc, nlo, nhi, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      int32_t ext_k = (int32_t)((nlo) + (int64_t)(ext_next() % ((uint64_t)(nhi) - (uint64_t)(nlo) + 1))); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); ref(ext_v, (long)ext_k, ext_x); \
      EXT_MODES(volatile EXT_T##bits ext_y = fn(ext_k, ext_a); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, (double)ext_k, ext_a, ext_y, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXTNL32(fn, ref, acc, nlo, nhi, l1, h1, n) \
  EXTNL(32, 4, fn, ref, acc, nlo, nhi, l1, h1, n); EXTNL(32, 8, fn, ref, acc, nlo, nhi, l1, h1, n); EXTNL(32, 16, fn, ref, acc, nlo, nhi, l1, h1, n)
#define EXTNL64(fn, ref, acc, nlo, nhi, l1, h1, n) \
  EXTNL(64, 2, fn, ref, acc, nlo, nhi, l1, h1, n); EXTNL(64, 4, fn, ref, acc, nlo, nhi, l1, h1, n); EXTNL(64, 8, fn, ref, acc, nlo, nhi, l1, h1, n)
#define EXTNV(bits, fn, ref, acc, nlo, nhi, l1, h1, n) do { \
    EXTN(bits, fn, ref, acc, nlo, nhi, l1, h1, n); EXTNL##bits(fn, ref, acc, nlo, nhi, l1, h1, (n) / 8); \
  } while (0)

/* The vector forms against the scalar one, in every mode: the same bits in each lane (any NaN for a NaN). For functions
   whose reference is slow or whose promise is not in ulps: the scalar form is what the reference checks. */
static inline void ext_same(const char *fn, int L, int m, double a, double b, double y, double w) {
  ext_n++;
  if (!(isnan(w) ? isnan(y) : ext_b64(y) == ext_b64(w)) && ext_nbad++ < 40)
    printf("BAD %s_x%d %s (%a, %a): gives %a, the scalar form %a\n", fn, L, ext_mname[m], a, b, y, w);
}
#define EXTSAME1L(bits, L, fn, lo, hi, n) do { \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a, ext_y; volatile EXT_T##bits ext_s[L], ext_w[L]; \
      for (int k = 0; k < L; k++) ext_a[k] = ext_s[k] = (EXT_T##bits)ext_input(bits, ext_i + k, lo, hi); \
      EXT_MODES(ext_y = fn##_x##L(ext_a); for (int k = 0; k < L; k++) ext_w[k] = fn(ext_s[k]); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) ext_same(#fn, L, ext_m, ext_a[k], 0, ext_y[k], ext_w[k]);) \
    } \
  } while (0)
#define EXTSAME2L(bits, L, fn, lo, hi, lo2, hi2, n) do { \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a, ext_c, ext_y; volatile EXT_T##bits ext_s[L], ext_t[L], ext_w[L]; \
      for (int k = 0; k < L; k++) { \
        ext_a[k] = ext_s[k] = (EXT_T##bits)ext_input(bits, ext_i + k, lo, hi); \
        ext_c[k] = ext_t[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 4, lo2, hi2); } \
      EXT_MODES(ext_y = fn##_x##L(ext_a, ext_c); for (int k = 0; k < L; k++) ext_w[k] = fn(ext_s[k], ext_t[k]); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) ext_same(#fn, L, ext_m, ext_a[k], ext_c[k], ext_y[k], ext_w[k]);) \
    } \
  } while (0)
#define EXTSAME1_32(fn, lo, hi, n) EXTSAME1L(32, 4, fn, lo, hi, n); EXTSAME1L(32, 8, fn, lo, hi, n); EXTSAME1L(32, 16, fn, lo, hi, n)
#define EXTSAME1_64(fn, lo, hi, n) EXTSAME1L(64, 2, fn, lo, hi, n); EXTSAME1L(64, 4, fn, lo, hi, n); EXTSAME1L(64, 8, fn, lo, hi, n)
#define EXTSAME2_32(fn, l1, h1, l2, h2, n) EXTSAME2L(32, 4, fn, l1, h1, l2, h2, n); EXTSAME2L(32, 8, fn, l1, h1, l2, h2, n); EXTSAME2L(32, 16, fn, l1, h1, l2, h2, n)
#define EXTSAME2_64(fn, l1, h1, l2, h2, n) EXTSAME2L(64, 2, fn, l1, h1, l2, h2, n); EXTSAME2L(64, 4, fn, l1, h1, l2, h2, n); EXTSAME2L(64, 8, fn, l1, h1, l2, h2, n)

/* A special result: the same bits (any NaN for a NaN), in every mode. */
#define EXT_BITS(call, want) do { \
    EXT_MODES(volatile double ext_y = (double)(call); fesetround(FE_TONEAREST); double ext_w = (double)(want); ext_n++; \
      if (!(isnan(ext_w) ? isnan(ext_y) : ext_b64(ext_y) == ext_b64(ext_w)) && ext_nbad++ < 40) \
        printf("BAD %s %s: gives %a, want %a\n", #call, ext_mname[ext_m], ext_y, ext_w)) \
  } while (0)

static inline int ext_done(void) {
  printf("%ld results, %ld bad\n", ext_n, ext_nbad);
  return ext_nbad != 0;
}
#endif
