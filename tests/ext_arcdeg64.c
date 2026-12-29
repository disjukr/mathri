/* asind, acosd and atand in binary64 (docs/asind.md) against MPFR's asin, acos and atan times 180/pi, tests/ext.h. */
#include "ext.h"

/* f(x)*180/pi to about 316 bits. (mpfr_asinu and its like need MPFR 4.2.) */
static void deg(mpfr_t y, const mpfr_t x, int (*f)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t)) {
  mpfr_t t, p;
  mpfr_inits2(320, t, p, (mpfr_ptr)0);
  f(t, x, MPFR_RNDN);
  mpfr_const_pi(p, MPFR_RNDN);
  mpfr_mul_ui(t, t, 180, MPFR_RNDN);
  mpfr_div(y, t, p, MPFR_RNDN);
  mpfr_clears(t, p, (mpfr_ptr)0);
}
static void ref_asind(mpfr_t y, const mpfr_t x) { deg(y, x, mpfr_asin); }
static void ref_acosd(mpfr_t y, const mpfr_t x) { deg(y, x, mpfr_acos); }
static void ref_atand(mpfr_t y, const mpfr_t x) { deg(y, x, mpfr_atan); }

#define N 300000
#define MAXD 0x1.fffffffffffffp1023
#define MIND 0x1p-1074

int main(void) {
  EXT1V(64, mathri_asind_p0, ref_asind, 0, -1, 1, N);
  /* where the budget is the tightest: results in [30, 32) */
  EXT1V(64, mathri_asind_p0, ref_asind, 0, 0.5, 0.53, N);
  EXT1V(64, mathri_asind_p0, ref_asind, 0, 0.999, 1, N / 4);
  EXT1V(64, mathri_asind_p0, ref_asind, 0, 0x1p-28, 0x1p-24, N / 4);
  EXT1V(64, mathri_acosd_p0, ref_acosd, 0, -1, 1, N);
  EXT1V(64, mathri_acosd_p0, ref_acosd, 0, 0.4, 0.6, N);
  EXT1V(64, mathri_acosd_p0, ref_acosd, 0, 0.999, 1, N / 4);
  EXT1V(64, mathri_acosd_p0, ref_acosd, 0, -0x1p-50, 0x1p-50, N / 4);
  EXT1V(64, mathri_atand_p0, ref_atand, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_atand_p0, ref_atand, 0, -4, 4, N);
  EXT1V(64, mathri_atand_p0, ref_atand, 0, 0.002, 0.01, N);
  EXT1V(64, mathri_atand_p0, ref_atand, 0, 200, 300, N / 4);
  EXT1V(64, mathri_atand_p0, ref_atand, 0, 0x1p-62, 0x1p-58, N / 4);
  EXT1V(64, mathri_atand_p0, ref_atand, 0, 0x1p52, 0x1p56, N / 4);
  EXT1(64, mathri_asind_p0, ref_asind, 0, MIND, 200 * MIND, 400);
  EXT1(64, mathri_atand_p0, ref_atand, 0, MIND, 200 * MIND, 400);
  /* zeros, infinities, NaN and the inputs off the domain; the rational values */
  EXT_BITS(mathri_asind_p0(0.0), 0.0); EXT_BITS(mathri_asind_p0(-0.0), -0.0);
  EXT_BITS(mathri_atand_p0(0.0), 0.0); EXT_BITS(mathri_atand_p0(-0.0), -0.0);
  EXT_BITS(mathri_atand_p0(INFINITY), 90.0); EXT_BITS(mathri_atand_p0(-INFINITY), -90.0);
  static const double off[] = {NAN, INFINITY, -INFINITY, 0x1.0000000000001p0, -0x1.0000000000001p0, 2, -MAXD};
  for (int i = 0; i < 7; i++) {
    volatile double x = off[i];
    EXT_BITS(mathri_asind_p0(x), NAN);
    EXT_BITS(mathri_acosd_p0(x), NAN);
  }
  EXT_BITS(mathri_atand_p0(NAN), NAN);
  EXT_BITS(mathri_asind_p0(1.0), 90.0); EXT_BITS(mathri_asind_p0(-1.0), -90.0);
  EXT_BITS(mathri_acosd_p0(1.0), 0.0); EXT_BITS(mathri_acosd_p0(-1.0), 180.0);
  EXT_BITS(mathri_acosd_p0(0.0), 90.0); EXT_BITS(mathri_acosd_p0(-0.0), 90.0);
  EXT1(64, mathri_asind_p0, ref_asind, 0, 0.5, 0.5, 1); EXT1(64, mathri_acosd_p0, ref_acosd, 0, 0.5, 0.5, 1);
  EXT1(64, mathri_acosd_p0, ref_acosd, 0, -0.5, -0.5, 1); EXT1(64, mathri_atand_p0, ref_atand, 0, 1, 1, 1);
  return ext_done();
}
