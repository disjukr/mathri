/* dilog in binary64 (docs/dilog.md) against MPFR's mpfr_li2 (the real part of Li2), tests/ext.h. */
#include "ext.h"

/* The reference: mpfr_li2 at 500 bits, enough next to the zero 12.595...; above 2^10 through the inversion
 * Li2(x) = pi^2/3 - log(x)^2/2 - Li2(1/x), and below -2^10 through its twin. */
static void ref_dilog(mpfr_t y, const mpfr_t x) {
  mpfr_t a, b, c;
  mpfr_inits2(500, a, b, c, (mpfr_ptr)0);
  if (mpfr_zero_p(x) || !mpfr_number_p(x) || mpfr_get_exp(x) <= 10) {
    mpfr_li2(a, x, MPFR_RNDN);
  } else {
    mpfr_ui_div(a, 1, x, MPFR_RNDN); mpfr_li2(b, a, MPFR_RNDN);
    mpfr_abs(a, x, MPFR_RNDN); mpfr_log(a, a, MPFR_RNDN); mpfr_sqr(a, a, MPFR_RNDN);
    mpfr_div_2ui(a, a, 1, MPFR_RNDN); mpfr_add(b, b, a, MPFR_RNDN);
    mpfr_const_pi(c, MPFR_RNDN); mpfr_sqr(c, c, MPFR_RNDN);
    if (mpfr_sgn(x) > 0) mpfr_div_ui(c, c, 3, MPFR_RNDN); else mpfr_div_si(c, c, -6, MPFR_RNDN);
    mpfr_sub(a, c, b, MPFR_RNDN);
  }
  mpfr_set(y, a, MPFR_RNDN);
  mpfr_clears(a, b, c, (mpfr_ptr)0);
}

#define N 40000
#define MAXD 0x1.fffffffffffffp1023

int main(void) {
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, -4, 4, N);
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, 0.5, 2, N);
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, 2, 20, N);
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, -20, -2, N);
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, 0.875, 1.125, N);
  EXT1V(64, mathri_dilog_p0, ref_dilog, 0, 17, 80, N);
  /* around the zero 12.59517..., 1 and the ends of the ranges */
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 0x1.930ba2bb41000p3, 0x1.930ba2bb41200p3, 512);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 12.5951, 12.5952, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 0x1.ffffffffffc00p-1, 0x1.0000000000200p0, 2000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 0.99999, 1.00001, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 0.87499999, 0.87500001, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 1.12499999, 1.12500001, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 0.0624999, 0.0625001, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, -0.0625001, -0.0624999, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 16.999999, 17.000001, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, -15.000001, -14.999999, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, 0x1p-61, 0x1p-59, 4000);
  EXT1(64, mathri_dilog_p0, ref_dilog, 0, -0x1p-1021, 0x1p-1021, 4000);
  EXT_BITS(mathri_dilog_p0(0.0), 0.0); EXT_BITS(mathri_dilog_p0(-0.0), -0.0);
  EXT_BITS(mathri_dilog_p0(INFINITY), -INFINITY); EXT_BITS(mathri_dilog_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_dilog_p0(NAN), NAN);
  EXT_BITS(mathri_dilog_p0(1.0), 0x1.a51a6625307d3p+0);
  return ext_done();
}
