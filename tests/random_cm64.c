/* The inputs of a binary64 function of one argument whose reference is CORE-MATH's correctly rounded
 * function (CM_F, e.g. cr_exp10, from CORE-MATH's src/binary64/<f>/<f>.c, correctly rounded in every rounding
 * mode; built with -frounding-math), MPFR deciding every input where a result differs from it (tests/onepass_run.h). A
 * result equal to CORE-MATH's is within half an ulp, so the error is measured only where they differ.
 *
 * The function is chosen by -DMATHRI_TEST_<F>, F one of EXP10, EXPM1, EXP2M1, EXP10M1, LOG10,
 * LOG1P, LOG2P1, LOG10P1, ATANPI, ASINPI, ACOSPI, RSQRT, CBRT, ERF, ERFC, TGAMMA, LGAMMA, which also
 * sets the input classes (the range of the function, around the thresholds of its programs and their
 * ends; for LGAMMA, half of them within 50 ulp of its zeros).
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_cm64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

#ifndef CM_F
#error "build with -DCM_F=<CORE-MATH's function, e.g. cr_exp10>"
#endif
/* Per function: MPFR's function, the interval of the class "main range", and the points of the
   class "around": the thresholds of the programs and the ends of the range. LOGP: an input below -1
   gives NaN, so the classes of signed inputs take the negative ones above -1 (and their own class
   near -1). */
#if defined MATHRI_TEST_EXP10
#define MPFR_F mpfr_exp10
#define MAIN_LO -330.0
#define MAIN_HI 310.0
#define AROUND 0x40734413509f79ffu, 0xc0733a7146f72a42u, 0xc07439b746e36b53u, 0x3c70000000000000u, \
               0x4037000000000000u, 0x4036000000000000u, 0x3ff0000000000000u
#elif defined MATHRI_TEST_EXPM1
#define MPFR_F mpfr_expm1
#define MAIN_LO -40.0
#define MAIN_HI 710.0
#define AROUND 0x40862e42fefa39efu, 0xc042b708872320e1u, 0x3c90000000000000u, 0x3fd0000000000000u, \
               0xbfd0000000000000u, 0x3ff0000000000000u, 0xc0874910d52d3051u
#elif defined MATHRI_TEST_EXP2M1
#define MPFR_F mpfr_exp2m1
#define MAIN_LO -60.0
#define MAIN_HI 1025.0
#define AROUND 0x4090000000000000u, 0xc04b000000000000u, 0x3ca0000000000000u, 0x3fe0000000000000u, \
               0xbfe0000000000000u, 0x3ff0000000000000u, 0xc090c80000000000u
#elif defined MATHRI_TEST_EXP10M1
#define MPFR_F mpfr_exp10m1
#define MAIN_LO -20.0
#define MAIN_HI 310.0
#define AROUND 0x40734413509f79ffu, 0xc03041704c068eefu, 0x3c70000000000000u, 0x3fc0000000000000u, \
               0xbfc0000000000000u, 0x3ff0000000000000u, 0x4037000000000000u
#elif defined MATHRI_TEST_ATANPI
#define MPFR_F mpfr_atanpi
#define MAIN_LO -4.0
#define MAIN_HI 4.0
#define AROUND 0x3e30000000000000u, 0x3fb0200000000000u, 0x3ff0000000000000u, 0x3ff0000000000001u, \
               0xbff0000000000000u, 0x4350000000000000u, 0x434fffffffffffffu
#elif defined MATHRI_TEST_ASINPI
#define MPFR_F mpfr_asinpi
#define MAIN_LO -1.0
#define MAIN_HI 1.0
#define AROUND 0x3e50000000000000u, 0x3fe0000000000000u, 0x3ff0000000000000u, 0x3c90000000000000u
#elif defined MATHRI_TEST_ACOSPI
#define MPFR_F mpfr_acospi
#define MAIN_LO -1.0
#define MAIN_HI 1.0
#define AROUND 0x3c80000000000000u, 0x3e50000000000000u, 0x3fe0000000000000u, 0x3ff0000000000000u
#elif defined MATHRI_TEST_ERF
#define MPFR_F mpfr_erf
#define MAIN_LO -6.0
#define MAIN_HI 6.0
#define AROUND 0x3e10000000000000u, 0x3e0fffffffffffffu, 0x3fb0000000000000u, 0x3fafffffffffffffu, \
               0x4017c00000000000u, 0x4017bfffffffffffu, 0x0000000000000001u, 0x7fefffffffffffffu
#elif defined MATHRI_TEST_ERFC
#define MPFR_F mpfr_erfc
#define MAIN_LO -6.0
#define MAIN_HI 28.0
#define AROUND 0x3e10000000000000u, 0x3fdc000000000000u, 0x3fdbffffffffffffu, 0x403a000000000000u, \
               0x4039ffffffffffffu, 0x403b400000000000u, 0x403b3fffffffffffu, 0xc017c00000000000u, \
               0xc017bfffffffffffu, 0x403a8c0000000000u, 0x0000000000000001u
#elif defined MATHRI_TEST_TGAMMA
#define MPFR_F mpfr_gamma
#define MAIN_LO -30.0
#define MAIN_HI 30.0
#define AROUND 0x3c70000000000000u, 0x0004000000000000u, 0x4021000000000000u, 0x4065800000000000u, \
               0x4067000000000000u, 0x406573fae561f647u, 0x3fe0000000000000u, 0x4330000000000000u
#elif defined MATHRI_TEST_LGAMMA
/* log|Gamma(x)|: mpfr_lgamma also gives the sign of Gamma(x), dropped */
static int lgamma_mpfr(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  int s;
  return mpfr_lgamma(y, &s, x, r);
}
#define MPFR_F lgamma_mpfr
#define MAIN_LO -30.0
#define MAIN_HI 30.0
/* 2^-56, 17.5, 8.5, 184, 2^1015 (the paths), 2.5, 2^51, 2^500 */
#define AROUND 0x3c70000000000000u, 0xc031800000000000u, 0x4021000000000000u, 0x4067000000000000u, \
               0xc067000000000000u, 0x7f60000000000000u, 0x4004000000000000u, 0x4320000000000000u, \
               0x5f30000000000000u
/* the zeros: 1, 2 and those of the zero cells (Mathri.Lgamma.F64.ZTab), -2.457 to -15.99999 */
#define ZEROS 0x3ff0000000000000u, 0x4000000000000000u, 0xc003a7fc9600f86cu, 0xc005fb410a1bd901u, \
              0xc009260dbc9e59afu, 0xc00fa471547c2fe5u, 0xc010284e78599581u, 0xc013f7577a6eeafdu, \
              0xc014086a57f0b6d9u, 0xc017fe92f591f40du, 0xc018016b25897c8du, 0xc01bffcbf76b86f0u, \
              0xc01c0033fdedfe1fu, 0xc01ffff97f8159cfu, 0xc02000034028b3f9u, 0xc021ffffa3884bd0u, \
              0xc02200005c7768fbu, 0xc023fffff6c0d7c0u, 0xc0240000093f2777u, 0xc025ffffff28cdd4u, \
              0xc026000000d7322au, 0xc027ffffffee1127u, 0xc02800000011eed9u, 0xc029fffffffe9edcu, \
              0xc02a000000016124u, 0xc02bffffffffe6c7u, 0xc02c000000001939u, 0xc02dfffffffffe52u, \
              0xc02e0000000001aeu, 0xc02fffffffffffe5u
#elif defined MATHRI_TEST_LOG10
#define MPFR_F mpfr_log10
#define LOG 1
#define AROUND 0x3ff0000000000000u, 0x4024000000000000u, 0x3fb999999999999au, 0x0010000000000000u, \
               0x7fefffffffffffffu, 0x3fe6a09e667f3bcdu, 0x3ff6a09e667f3bcdu
#elif defined MATHRI_TEST_RSQRT
/* mpfr_rec_sqrt gives +Inf at -0; C23 (F.10.4.9) gives -Inf */
static int rsqrt_mpfr(mpfr_ptr y, mpfr_srcptr x, mpfr_rnd_t r) {
  if (mpfr_zero_p(x) && mpfr_signbit(x)) {
    mpfr_set_inf(y, -1);
    return 0;
  }
  return mpfr_rec_sqrt(y, x, r);
}
#define MPFR_F rsqrt_mpfr
#define LOG 1
#define AROUND 0x3ff0000000000000u, 0x4000000000000000u, 0x0010000000000000u, 0x000fffffffffffffu, \
               0x7fefffffffffffffu, 0x3fefffffffffffffu, 0x0000000000000001u
#elif defined MATHRI_TEST_CBRT
#define MPFR_F mpfr_cbrt
#define MAIN_LO -8.0
#define MAIN_HI 8.0
#define AROUND 0x3ff0000000000000u, 0x4020000000000000u, 0x0010000000000000u, 0x000fffffffffffffu, \
               0x7fefffffffffffffu, 0x3fefffffffffffffu, 0x0000000000000001u, 0x4000000000000000u
#elif defined MATHRI_TEST_LOG1P
#define MPFR_F mpfr_log1p
#define LOGP 1
#elif defined MATHRI_TEST_LOG2P1
#define MPFR_F mpfr_log2p1
#define LOGP 1
#elif defined MATHRI_TEST_LOG10P1
#define MPFR_F mpfr_log10p1
#define LOGP 1
#else
#error "build with -DMATHRI_TEST_<F>"
#endif
#ifdef LOGP
#define MAIN_LO -1.0
#define MAIN_HI 4.0
#define AROUND 0xbfefffffffffffffu, 0x3c90000000000000u, 0x3f90000000000000u, 0xbfd0000000000000u, \
               0x3fd0000000000000u, 0x3ff0000000000000u, 0x7fefffffffffffffu, 0x3fe6a09e667f3bcdu
#endif

#ifdef LOG
#define HARD_POSITIVE
#endif
#define SEED 0x636d3634u

enum { C_BITS, C_WIDE, C_MAIN, C_NEAR, C_TINY, C_SUB, C_AROUND, C_FIXED, NCLASS };
static const char *names[NCLASS] = {
#ifdef LOG
    "any word", "log-uniform 2^[-1074, 1024]", "[2^-4, 2^4]", "1 + [-2^-10, 2^-10]",
#elif defined LOGP
    "any word", "log-uniform 2^[-60, 1024]", "[-1, 4]", "-1 + [0, 2^-10]",
#else
    "any word", "log-uniform 2^[-60, 10]", "the range", "[-2^-10, 2^-10]",
#endif
    "|x| < 2^-20", "subnormal", "around the thresholds", "fixed cases"};

static const uint64_t around[] = {AROUND};
#define NAROUND (sizeof around / sizeof around[0])
#ifdef ZEROS
static const uint64_t zeros[] = {ZEROS};
#define NZEROS (sizeof zeros / sizeof zeros[0])
#endif

static const uint64_t fixed[] = {
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff, 0x0010000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0x7fffffffffffffff,
    0x3ff0000000000000, 0x3fefffffffffffff, 0x3ff0000000000001, 0x3fe0000000000000, 0x4000000000000000,
    0x4024000000000000, 0x4059000000000000, 0x4037000000000000, 0x4036000000000000, 0x3c90000000000000,
};
#define NFIXED (sizeof fixed / sizeof fixed[0])

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { return c == C_FIXED ? 2 * NFIXED : 0; }

/* A random sign, but for the logarithms, whose negative inputs are NaN (log10) or NaN below -1. */
static double sign(uint64_t *st, double x) {
#ifdef LOG
  (void)st;
  return x;
#elif defined LOGP
  return (next(st) & 1) && x < 1 ? -x : x;
#else
  return (next(st) & 1) ? -x : x;
#endif
}

static double input(int cls, uint64_t *st, uint64_t it) {
  switch (cls) {
  case C_BITS: return of_bits(next(st));
#ifdef LOG
  case C_WIDE: return ldexp(1 + unif_in(st, 0, 1), (int)(next(st) % 2098) - 1074);
  case C_MAIN: return ldexp(1 + unif_in(st, 0, 1), (int)(next(st) % 8) - 4);
  case C_NEAR: return 1 + unif_in(st, -0x1p-10, 0x1p-10);
#else
#ifdef LOGP
  case C_WIDE: return sign(st, ldexp(1 + unif_in(st, 0, 1), (int)(next(st) % 1084) - 60));
  case C_NEAR: return -1 + unif_in(st, 0, 0x1p-10);
#else
  case C_WIDE: return sign(st, ldexp(1 + unif_in(st, 0, 1), (int)(next(st) % 70) - 60));
  case C_NEAR: return unif_in(st, -0x1p-10, 0x1p-10);
#endif
  case C_MAIN: return unif_in(st, MAIN_LO, MAIN_HI);
#endif
  case C_TINY: return sign(st, ldexp(unif_in(st, 1, 2), -20 - (int)(next(st) % 1055)));
  case C_SUB: return sign(st, of_bits(next(st) & 0x000fffffffffffffu));
  case C_AROUND: {
#ifdef ZEROS
    if (next(st) & 1) {
      int64_t z = (int64_t)(next(st) % 101) - 50;
      return of_bits(zeros[next(st) % NZEROS] + (uint64_t)z);
    }
#endif
    int64_t d = (int64_t)(next(st) % 2001) - 1000;
    return sign(st, of_bits(around[next(st) % NAROUND] + (uint64_t)d));
  }
  default: { double x = of_bits(fixed[it >> 1]); return (it & 1) ? -x : x; }
  }
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

/* None: the special results are CORE-MATH's and MPFR's. */
static int special(const arg_t *a, U *w) { (void)a; (void)w; return S_NONE; }

#include "onepass_run.h"
