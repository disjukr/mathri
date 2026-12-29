/* sincospif and sincospi against MPFR (tests/ext.h). */
#include "ext.h"

/* sin(pi (x + a/2)): 2x + a = k + r exactly, k the nearest integer, and a quarter turn for each unit of k.
   mpfr_sinpi and mpfr_cospi are only in MPFR 4.2. */
static void ref(mpfr_t y, const mpfr_t x, int a) {
  mpfr_t k, r, m;
  mpfr_init2(k, 64);
  mpfr_init2(m, 64);
  mpfr_init2(r, mpfr_get_prec(y) + 100);
  mpfr_mul_2ui(r, x, 1, MPFR_RNDN);
  mpfr_rint(k, r, MPFR_RNDN);
  mpfr_sub(r, r, k, MPFR_RNDN);
  mpfr_set_ui(m, 4, MPFR_RNDN);
  mpfr_fmod(k, k, m, MPFR_RNDN);
  int q = (int)((mpfr_get_si(k, MPFR_RNDN) + 4 + a) & 3);
  mpfr_const_pi(y, MPFR_RNDN);
  mpfr_mul(r, r, y, MPFR_RNDN);
  mpfr_div_2ui(r, r, 1, MPFR_RNDN);
  if (q & 1) mpfr_cos(y, r, MPFR_RNDN); else mpfr_sin(y, r, MPFR_RNDN);
  if (q & 2) mpfr_neg(y, y, MPFR_RNDN);
  mpfr_clears(k, r, m, (mpfr_ptr)0);
}
static void ref_sin(mpfr_t y, const mpfr_t x) { ref(y, x, 0); }
static void ref_cos(mpfr_t y, const mpfr_t x) { ref(y, x, 1); }

static void f32(void) {
  EXT1SC(32, mathri_sincospif_p0, ref_sin, ref_cos, 0, -10, 10, 200000);
  EXT1SC(32, mathri_sincospif_p0, ref_sin, ref_cos, 0, -0x1p21, 0x1p21, 100000);
  EXT1SC(32, mathri_sincospif_p0, ref_sin, ref_cos, 0, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT1SC(32, mathri_sincospif_p1, ref_sin, ref_cos, 1, -10, 10, 10000);
  EXT_BITS(mathri_sincospif_p0(1.0f).sin, 0.0);
  EXT_BITS(mathri_sincospif_p0(1.0f).cos, -1.0);
  EXT_BITS(mathri_sincospif_p0(-3.0f).sin, -0.0);
  EXT_BITS(mathri_sincospif_p0(-3.0f).cos, -1.0);
  EXT_BITS(mathri_sincospif_p0(0.5f).sin, 1.0);
  EXT_BITS(mathri_sincospif_p0(0.5f).cos, 0.0);
  EXT_BITS(mathri_sincospif_p0(1.5f).sin, -1.0);
  EXT_BITS(mathri_sincospif_p0(1.5f).cos, 0.0);
  EXT_BITS(mathri_sincospif_p0(-0.5f).sin, -1.0);
  EXT_BITS(mathri_sincospif_p0(-0.5f).cos, 0.0);
  EXT_BITS(mathri_sincospif_p0(-0.0f).sin, -0.0);
  EXT_BITS(mathri_sincospif_p0(0.0f).sin, 0.0);
  EXT_BITS(mathri_sincospif_p0(-0.0f).cos, 1.0);
  EXT_BITS(mathri_sincospif_p0(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincospif_p0(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincospif_p0(NAN).sin, NAN);
  EXT_BITS(mathri_sincospif_p0(NAN).cos, NAN);
}

static void f64(void) {
  EXT1SC(64, mathri_sincospi_p0, ref_sin, ref_cos, 0, -10, 10, 200000);
  EXT1SC(64, mathri_sincospi_p0, ref_sin, ref_cos, 0, -0x1p44, 0x1p44, 60000);
  EXT1SC(64, mathri_sincospi_p0, ref_sin, ref_cos, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 20000);
  EXT1SC(64, mathri_sincospi_p1, ref_sin, ref_cos, 1, -10, 10, 10000);
  EXT_BITS(mathri_sincospi_p0(1.0).sin, 0.0);
  EXT_BITS(mathri_sincospi_p0(1.0).cos, -1.0);
  EXT_BITS(mathri_sincospi_p0(-3.0).sin, -0.0);
  EXT_BITS(mathri_sincospi_p0(-3.0).cos, -1.0);
  EXT_BITS(mathri_sincospi_p0(0.5).sin, 1.0);
  EXT_BITS(mathri_sincospi_p0(0.5).cos, 0.0);
  EXT_BITS(mathri_sincospi_p0(1.5).sin, -1.0);
  EXT_BITS(mathri_sincospi_p0(1.5).cos, 0.0);
  EXT_BITS(mathri_sincospi_p0(-0.5).sin, -1.0);
  EXT_BITS(mathri_sincospi_p0(-0.5).cos, 0.0);
  EXT_BITS(mathri_sincospi_p0(-0.0).sin, -0.0);
  EXT_BITS(mathri_sincospi_p0(0.0).sin, 0.0);
  EXT_BITS(mathri_sincospi_p0(-0.0).cos, 1.0);
  EXT_BITS(mathri_sincospi_p0(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincospi_p0(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincospi_p0(NAN).sin, NAN);
  EXT_BITS(mathri_sincospi_p0(NAN).cos, NAN);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
