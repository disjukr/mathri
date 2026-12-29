/* sif and si, Si(x) = ∫₀ˣ sin(t)/t dt, against tests/ref_sici.h. */
#include "ext.h"
#include "ref_sici.h"

static void ref_si(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set(y, x, MPFR_RNDN); return; }
  mpfr_t a;
  mpfr_init2(a, mpfr_get_prec(x));
  mpfr_abs(a, x, MPFR_RNDN);
  ref_sici(0, y, a);
  mpfr_setsign(y, y, mpfr_signbit(x), MPFR_RNDN);
  mpfr_clear(a);
}

#define N 12000
#define MAXD 0x1.fffffffffffffp1023

int main(void) {
  EXT1V(64, mathri_si_p0, ref_si, 0, -MAXD, MAXD, N);
  EXT1V(64, mathri_si_p0, ref_si, 0, -1, 1, N);
  EXT1V(64, mathri_si_p0, ref_si, 0, -9, 9, 2 * N);
  EXT1V(64, mathri_si_p0, ref_si, 0, 7, 60, 2 * N);
  EXT1V(64, mathri_si_p0, ref_si, 0, -1000, -7, N);
  EXT1V(64, mathri_si_p0, ref_si, 0, 8, 0x1p55, 2 * N);
  EXT1V(64, mathri_si_p1, ref_si, 1, -10, 10, 5000);
  EXT1V(32, mathri_sif_p0, ref_si, 0, -0x1.fffffep127f, 0x1.fffffep127f, N);
  EXT1V(32, mathri_sif_p0, ref_si, 0, -1, 1, N);
  EXT1V(32, mathri_sif_p0, ref_si, 0, -100, 100, N);
  EXT1(32, mathri_sif_p1, ref_si, 1, -10, 10, 5000);
  /* the ends of the intervals and of the ranges */
  for (int j = 0; j <= 80; j++) {
    double w = ldexp(16 + (j & 15), (j >> 4) - 6);
    EXT1(64, mathri_si_p0, ref_si, 0, nextafter(w, 0), nextafter(w, INFINITY), 6);
  }
  static const double w[] = {0x1p-1074, 0x1p-1022, 0x1p-538, 0x1p-27, 0x1p30, 0x1p53, 0x1p54, 0x1p59};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    EXT1(64, mathri_si_p0, ref_si, 0, nextafter(w[i], 0), nextafter(w[i], INFINITY), 6);
    EXT1(64, mathri_si_p0, ref_si, 0, -nextafter(w[i], INFINITY), -nextafter(w[i], 0), 6);
  }
  EXT_BITS(mathri_si_p0(NAN), NAN);
  EXT_BITS(mathri_si_p0(INFINITY), 0x1.921fb54442d18p0);
  EXT_BITS(mathri_si_p0(-INFINITY), -0x1.921fb54442d18p0);
  EXT_BITS(mathri_si_p0(0.0), 0.0);
  EXT_BITS(mathri_si_p0(-0.0), -0.0);
  EXT_BITS(mathri_sif_p0(NAN), NAN);
  EXT_BITS(mathri_sif_p0(INFINITY), 0x1.921fb6p0f);
  EXT_BITS(mathri_sif_p0(-INFINITY), -0x1.921fb6p0f);
  EXT_BITS(mathri_sif_p0(0.0f), 0.0f);
  EXT_BITS(mathri_sif_p0(-0.0f), -0.0f);
  return ext_done();
}
