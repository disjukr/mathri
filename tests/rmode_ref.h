/* A function in one rounding mode, as a function of its own that the tests call in round-to-nearest: with
 * -include tests/rmode_ref.h -DFN=mathri_rmode_ref -DRMODE_OF=NAME -DRMODE=FE_DOWNWARD (FE_UPWARD,
 * FE_TOWARDZERO; build with -frounding-math), a test of the promise of NAME in round-to-nearest (its harness
 * against MPFR) tests it in that mode. -DRMODE_F64: binary64, else binary32; -DRMODE_ARGS2: two arguments;
 * -DRMODE_INT: the second one a long long.
 */
#ifndef MATHRI_TEST_RMODE_REF_H
#define MATHRI_TEST_RMODE_REF_H
#include <fenv.h>
#include "mathri.h"

#ifdef RMODE_F64
#define RMODE_T double
#else
#define RMODE_T float
#endif
#ifdef RMODE_INT
#define RMODE_T2 long long
#else
#define RMODE_T2 RMODE_T
#endif

#if defined RMODE_ARGS2 || defined RMODE_INT
static __attribute__((noinline)) RMODE_T mathri_rmode_ref(RMODE_T x, RMODE_T2 y) {
  fesetround(RMODE);
  volatile RMODE_T r = RMODE_OF(x, y);
#else
static __attribute__((noinline)) RMODE_T mathri_rmode_ref(RMODE_T x) {
  fesetround(RMODE);
  volatile RMODE_T r = RMODE_OF(x);
#endif
  fesetround(FE_TONEAREST);
  return r;
}
#endif
