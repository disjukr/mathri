/* j0f, j1f, y0f, y1f against MPFR's mpfr_j0, mpfr_j1, mpfr_y0 and mpfr_y1. These are checked first: J_n against its definition,
 * J_n(x) = 1/pi int_0^pi cos(n t - x sin t) dt, and Y_n through the Wronskian J_1 Y_0 - J_0 Y_1 = 2/(pi x). */
#include "ext_bessel.h"

/* at 170 bits, never rounded to the format to be compared */
#define REF(name, f) \
  static void name(mpfr_t y, const mpfr_t x) { \
    mpfr_t t; \
    mpfr_init2(t, 170); \
    f(t, x, MPFR_RNDN); \
    mpfr_set(y, t, MPFR_RNDN); \
    mpfr_clear(t); \
  }
REF(ref_j0, mpfr_j0)
REF(ref_j1, mpfr_j1)
REF(ref_y0, mpfr_y0)
REF(ref_y1, mpfr_y1)

/* J_n(x) = 1/N Sum_(k<N) cos(n t_k - x sin t_k), t_k = 2 pi k/N: the trapezoidal rule, off by about 2 J_(N-n)(x) */
static void ref_int(mpfr_t y, const mpfr_t x, int n) {
  enum { N = 512 };
  mpfr_t pi, t, u, s;
  mpfr_inits2(220, pi, t, u, s, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_set_zero(s, 1);
  for (int k = 0; k < N; k++) {
    mpfr_mul_ui(t, pi, 2 * (unsigned long)k, MPFR_RNDN);
    mpfr_div_ui(t, t, N, MPFR_RNDN);
    mpfr_sin(u, t, MPFR_RNDN);
    mpfr_mul(u, u, x, MPFR_RNDN);
    mpfr_mul_si(t, t, n, MPFR_RNDN);
    mpfr_sub(t, t, u, MPFR_RNDN);
    mpfr_cos(t, t, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_div_ui(y, s, N, MPFR_RNDN);
  mpfr_clears(pi, t, u, s, (mpfr_ptr)0);
}
static void near_abs(const char *what, const mpfr_t a, const mpfr_t b, const mpfr_t x) {
  mpfr_t d;
  mpfr_init2(d, 170);
  mpfr_sub(d, a, b, MPFR_RNDN);
  ext_n++;
  if (!mpfr_number_p(d) || (!mpfr_zero_p(d) && mpfr_get_exp(d) > -120)) {
    if (ext_nbad++ < 40) printf("BAD reference %s, x = %a: off by %g\n", what, mpfr_get_d(x, MPFR_RNDN), mpfr_get_d(d, MPFR_RNDN));
  }
  mpfr_clear(d);
}
static void f32_ref(void) {
  mpfr_t x, a, b, c, d, e;
  mpfr_inits2(200, x, a, b, c, d, e, (mpfr_ptr)0);
  for (int i = 1; i <= 200; i++) {
    mpfr_set_d(x, i * 0.7421875, MPFR_RNDN);
    mpfr_j0(a, x, MPFR_RNDN), mpfr_j1(b, x, MPFR_RNDN);
    ref_int(e, x, 0), near_abs("J0", a, e, x);
    ref_int(e, x, 1), near_abs("J1", b, e, x);
    mpfr_y0(c, x, MPFR_RNDN), mpfr_y1(d, x, MPFR_RNDN);
    mpfr_mul(b, b, c, MPFR_RNDN), mpfr_mul(a, a, d, MPFR_RNDN), mpfr_sub(b, b, a, MPFR_RNDN);
    mpfr_const_pi(e, MPFR_RNDN), mpfr_mul(e, e, x, MPFR_RNDN), mpfr_ui_div(e, 2, e, MPFR_RNDN);
    near_abs("Y0, Y1", b, e, x);
  }
  mpfr_clears(x, a, b, c, d, e, (mpfr_ptr)0);
}

#define MAX32 0x1.fffffep127
/* the two floats about each of the first 200 zeros, where the value is smallest */
#define ZEROS(f, ref, phase) do { \
    for (int k = 1; k <= 200; k++) { \
      double z = (k + (phase)) * 3.14159265358979323846; \
      EXT1(32, mathri_##f##_p0, ref, 0, z - 0.2, z + 0.2, 60); \
    } \
  } while (0)
#define COMMON(f, ref, phase) \
  static void f##_0(void) { \
    EXT1S(32, mathri_##f##_p0, ref, 0x1p-149, MAX32, 40000); \
    EXT1S(32, mathri_##f##_p0, ref, 0.4, 0.6, 20000); \
  } \
  static void f##_1(void) { \
    EXT1S(32, mathri_##f##_p0, ref, 0.001, 40, 60000); \
    EXT1S(32, mathri_##f##_p0, ref, 23, 26, 20000); \
  } \
  static void f##_2(void) { \
    EXT1S(32, mathri_##f##_p0, ref, 24, 1000, 20000); \
    EXT1S(32, mathri_##f##_p0, ref, 0x1p-149, 0x1p-120, 10000); \
    EXT1S(32, mathri_##f##_p0, ref, 0x1p16, 0x1p18, 10000); \
    ZEROS(f, ref, phase); \
    EXT_BITS(mathri_##f##_p0(NAN), NAN); \
  }
COMMON(j0f, ref_j0, -0.25)
COMMON(j1f, ref_j1, 0.25)
COMMON(y0f, ref_y0, -0.75)
COMMON(y1f, ref_y1, -0.25)
static void j_3(void) {
  EXT1S(32, mathri_j0f_p0, ref_j0, -MAX32, -0x1p-149, 20000);
  EXT1S(32, mathri_j1f_p0, ref_j1, -MAX32, -0x1p-149, 20000);
  EXT1S(32, mathri_j0f_p0, ref_j0, -40, 40, 20000);
  EXT1S(32, mathri_j1f_p0, ref_j1, -40, 40, 20000);
  EXT_BITS(mathri_j0f_p0(0.0f), 1.0);
  EXT_BITS(mathri_j0f_p0(-0.0f), 1.0);
  EXT_BITS(mathri_j0f_p0(INFINITY), 0.0);
  EXT_BITS(mathri_j0f_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_j1f_p0(0.0f), 0.0);
  EXT_BITS(mathri_j1f_p0(-0.0f), -0.0);
  EXT_BITS(mathri_j1f_p0(INFINITY), 0.0);
  EXT_BITS(mathri_j1f_p0(-INFINITY), -0.0);
}
#define Y_ENDS(f, ref) do { \
    EXT1S(32, mathri_##f##_p0, ref, -2, 2, 10000);            /* NaN below 0 */ \
    EXT_BITS(mathri_##f##_p0(0.0f), -INFINITY); \
    EXT_BITS(mathri_##f##_p0(-0.0f), -INFINITY); \
    EXT_BITS(mathri_##f##_p0(INFINITY), 0.0); \
    EXT_BITS(mathri_##f##_p0(-INFINITY), NAN); \
    EXT_BITS(mathri_##f##_p0(-0x1p-149f), NAN); \
  } while (0)
static void y_3(void) {
  Y_ENDS(y0f, ref_y0);
  Y_ENDS(y1f, ref_y1);
  EXT1S(32, mathri_y1f_p0, ref_y1, 0x1p-130, 0x1p-126, 20000); /* the overflow */
}

#define ALL3(f) f##_0, f##_1, f##_2
int main(void) {
  EXT_PARTS(f32_ref, ALL3(j0f), ALL3(j1f), ALL3(y0f), ALL3(y1f), j_3, y_3);
  return ext_done();
}
