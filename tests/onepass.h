/* What the random tests against MPFR share (tests/random_*.c): the format, the arguments and the random
 * numbers. A test defines, before including this file:
 *   F32      binary32, else binary64
 *   ARGS2    two arguments of the format; INTARG: the second one an int64_t
 * then its inputs and its function, and includes tests/onepass_run.h, which runs all the programs of
 * the function on them in one pass. */
#ifndef MATHRI_TEST_ONEPASS_H
#define MATHRI_TEST_ONEPASS_H
#include <fenv.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h> /* before mpfr.h: mpfr_get_uj */
#include <mpfr.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"
#include "pool.h"

#ifdef F32
typedef float T;
typedef uint32_t U;
typedef mathri_f32_in IN_T;
#define PREC 24
#define EMIN (-148)
#define EMAX 128
#define SUBS 149
#define MAXF FLT_MAX
#define mpfr_set_T mpfr_set_flt
#define mpfr_get_T mpfr_get_flt
#define INFW 0x7f800000u
#define SIGNW 0x80000000u
#else
typedef double T;
typedef uint64_t U;
typedef mathri_f64_in IN_T;
#define PREC 53
#define EMIN (-1073)
#define EMAX 1024
#define SUBS 1074
#define MAXF DBL_MAX
#define mpfr_set_T mpfr_set_d
#define mpfr_get_T mpfr_get_d
#define INFW 0x7ff0000000000000u
#define SIGNW 0x8000000000000000u
#endif

/* The arguments of a call. */
typedef struct {
  T x;
#ifdef INTARG
  int64_t y;
#elif defined ARGS2
  T y;
#endif
} arg_t;

static inline U bits(T f) { U u; memcpy(&u, &f, sizeof u); return u; }
static inline T of_bits(U u) { T f; memcpy(&f, &u, sizeof f); return f; }

static inline uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

/* Uniform in [lo, hi). */
static inline double unif_in(uint64_t *s, double lo, double hi) {
  return lo + (double)(next(s) >> 11) * 0x1p-53 * (hi - lo);
}

/* What the function's promise says of an input apart from the value (special() of a test, with the
 * word in *w; any NaN for a NaN):
 *   S_NONE   nothing;
 *   S_WORD   the result in round-to-nearest, and in every mode that of a program within 2^p ulp, is *w;
 *   S_ALWAYS the result of every program in every mode is *w (an interval version: both ends);
 *   S_RN     as S_WORD, the word being f(x) rounded to nearest. */
enum { S_NONE, S_WORD, S_ALWAYS, S_RN };
#endif
