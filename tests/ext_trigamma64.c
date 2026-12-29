/* The binary64 trigamma against sum_{n < 40} 1/(x + n)^2 plus the asymptotic series at x + 40, with the Bernoulli
 * numbers to B_40, in MPFR (tests/ext.h): 1/z + 1/(2 z^2) + sum B_2k / z^(2k+1); for z >= 40 the first
 * term left out is below 2^-130 of the sum. */
#include "ext.h"

static const char *const bern[20] = {"1/6", "-1/30", "1/42", "-1/30", "5/66", "-691/2730", "7/6",
  "-3617/510", "43867/798", "-174611/330", "854513/138", "-236364091/2730", "8553103/6",
  "-23749461029/870", "8615841276005/14322", "-7709321041217/510", "2577687858367/6",
  "-26315271553053477373/1919190", "2929993913841559/6", "-261082718496449122051/13530"};

static void ref_trigamma(mpfr_t y, const mpfr_t x) {
  mpfr_t z, t, p, s;
  mpq_t q;
  mpfr_inits2(mpfr_get_prec(y) + 400, z, t, p, s, (mpfr_ptr)0);
  mpq_init(q);
  mpfr_set_ui(s, 0, MPFR_RNDN);
  for (int n = 0; n < 40; n++) {
    mpfr_add_ui(z, x, n, MPFR_RNDN); mpfr_sqr(t, z, MPFR_RNDN); mpfr_ui_div(t, 1, t, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_add_ui(z, x, 40, MPFR_RNDN);
  mpfr_ui_div(p, 1, z, MPFR_RNDN); mpfr_add(s, s, p, MPFR_RNDN);
  mpfr_sqr(z, p, MPFR_RNDN); /* 1/z^2 */
  mpfr_div_2ui(t, z, 1, MPFR_RNDN); mpfr_add(s, s, t, MPFR_RNDN);
  for (int k = 0; k < 20; k++) {
    mpfr_mul(p, p, z, MPFR_RNDN);
    mpq_set_str(q, bern[k], 10); mpfr_mul_q(t, p, q, MPFR_RNDN); mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_set(y, s, MPFR_RNDN);
  mpfr_clears(z, t, p, s, (mpfr_ptr)0); mpq_clear(q);
}

#define P0(lo, hi, n) EXT1(64, mathri_trigamma_p0, ref_trigamma, 0, lo, hi, n)

int main(void) {
  P0(0x1p-1074, 0x1.fffffffffffffp1023, 100000);
  P0(0x1p-512, 0x1p-30, 60000); P0(0x1p-31, 1, 100000); P0(0.25, 1, 60000);
  P0(1, 16, 200000); P0(15, 32, 60000); P0(16, 0x1p60, 60000); P0(0x1p59, 0x1p62, 20000);
  /* around the powers of two and the bounds of the cells */
  for (int e = -520; e < 80; e++)
    for (int k = -2; k <= 2; k++) {
      double x = ext_f64(ext_b64(ldexp(1, e)) + (uint64_t)k);
      EXT1(64, mathri_trigamma_p0, ref_trigamma, 0, x, x, 1);
    }
  for (uint64_t c = 0; c < 64; c++)
    for (int k = -2; k <= 2; k++) {
      double x = ext_f64(0x3ff0000000000000 + (c << 48) + (uint64_t)k);
      EXT1(64, mathri_trigamma_p0, ref_trigamma, 0, x, x, 1);
    }
  EXT_BITS(mathri_trigamma_p0(0x1p-512), INFINITY); EXT_BITS(mathri_trigamma_p0(0x1p-1074), INFINITY);
  EXT_BITS(mathri_trigamma_p0(0.0), INFINITY); EXT_BITS(mathri_trigamma_p0(-0.0), INFINITY);
  EXT_BITS(mathri_trigamma_p0(INFINITY), 0.0); EXT_BITS(mathri_trigamma_p0(-INFINITY), NAN);
  EXT_BITS(mathri_trigamma_p0(-0x1p-1074), NAN); EXT_BITS(mathri_trigamma_p0(-1.0), NAN);
  EXT_BITS(mathri_trigamma_p0(-2.5), NAN); EXT_BITS(mathri_trigamma_p0(NAN), NAN);
  EXTSAME1_64(mathri_trigamma_p0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 100000);
  EXTSAME1_64(mathri_trigamma_p0, 0x1p-40, 40, 100000);
  return ext_done();
}
