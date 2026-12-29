/* invgd in binary64, asinh(tan x) on |x| < pi/2, against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* RN only, and nothing near a tie of 1 to see: 300 bits, much faster than y's 2400. */
static void ref_invgd(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 300);
  mpfr_tan(t, x, MPFR_RNDN);
  mpfr_asinh(t, t, MPFR_RNDN);
  mpfr_set(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

#define N 100000
#define H 0x1.921fb54442d18p0 /* the largest double below pi/2 */
#define U 0x1.921fb54442d19p0 /* the smallest one above */
#define MAXD 0x1.fffffffffffffp1023

int main(void) {
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, -H, H, 3 * N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, -0.79, 0.79, 3 * N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, 0.45, 0.55, N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, 0.74, 0.84, 3 * N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, 0.84, 0.9, 2 * N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, 1.5625, H, N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, H - 0x1p-42, H, N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, -H, -H + 0x1p-42, N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, -0x1p-24, 0x1p-24, N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, 0x1p-31, 0x1p-29, N);
  EXT1V(64, mathri_invgd_p0, ref_invgd, 0, -0x1p-1022, 0x1p-1022, N);
  for (int i = 0; i < 64; i++) { /* the doubles on both sides of +-pi/2 */
    const double in = ext_f64(ext_b64(H) - i), out = ext_f64(ext_b64(U) + i);
    EXT1V(64, mathri_invgd_p0, ref_invgd, 0, in, in, 2);
    EXT1V(64, mathri_invgd_p0, ref_invgd, 0, -in, -in, 2);
    EXT_BITS(mathri_invgd_p0(out), NAN);
    EXT_BITS(mathri_invgd_p0(-out), NAN);
  }
  EXT_BITS(mathri_invgd_p0(0.0), 0.0);
  EXT_BITS(mathri_invgd_p0(-0.0), -0.0);
  EXT_BITS(mathri_invgd_p0(2.0), NAN);
  EXT_BITS(mathri_invgd_p0(-2.0), NAN);
  EXT_BITS(mathri_invgd_p0(4.0), NAN);
  EXT_BITS(mathri_invgd_p0(0x1p1000), NAN);
  EXT_BITS(mathri_invgd_p0(MAXD), NAN);
  EXT_BITS(mathri_invgd_p0(-MAXD), NAN);
  EXT_BITS(mathri_invgd_p0(INFINITY), NAN);
  EXT_BITS(mathri_invgd_p0(-INFINITY), NAN);
  EXT_BITS(mathri_invgd_p0(NAN), NAN);
  return ext_done();
}
