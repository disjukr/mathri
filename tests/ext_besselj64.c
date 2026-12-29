/* The binary64 j0, j1, y0 and y1 against MPFR's mpfr_j0, mpfr_j1, mpfr_y0 and mpfr_y1, which tests/ext_besselj.c checks against
 * the definitions. */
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

#define MAX64 0x1.fffffffffffffp1023
/* about zeros: k-th for k <= 500, then for growing k, where the phase is reduced further and further */
#define ZEROS(f, ref, phase) do { \
    for (int k = 1; k <= 500; k++) { \
      double z = (k + (phase)) * 3.14159265358979323846; \
      EXT1(64, mathri_##f##_p0, ref, 0, z - 0.02, z + 0.02, 40); \
    } \
    for (double k = 501; k < 1e13; k = floor(k * 1.17)) { \
      double z = (k + (phase)) * 3.14159265358979323846; \
      EXT1(64, mathri_##f##_p0, ref, 0, z - 0.02, z + 0.02, 40); \
    } \
  } while (0)
/* everywhere; the rows and their ends; the far path from 44 on, 2^63, the last binade, where the reduction has less room */
#define COMMON(f, ref, phase) \
  static void f##_0(void) { \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-1074, MAX64, 30000); \
    EXT1S(64, mathri_##f##_p0, ref, 0.4, 0.6, 10000); \
  } \
  static void f##_1(void) { \
    EXT1S(64, mathri_##f##_p0, ref, 0.001, 44, 30000); \
    EXT1S(64, mathri_##f##_p0, ref, 3.9, 4.1, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 43, 45, 10000); \
  } \
  static void f##_2(void) { \
    EXT1S(64, mathri_##f##_p0, ref, 44, 1000, 20000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p52, 0x1p54, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p62, 0x1p65, 20000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p1022, MAX64, 20000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-1074, 0x1p-1020, 10000); \
    EXT_BITS(mathri_##f##_p0(NAN), NAN); \
  } \
  static void f##_3(void) { ZEROS(f, ref, phase); }
COMMON(j0, ref_j0, -0.25)
COMMON(j1, ref_j1, 0.25)
COMMON(y0, ref_y0, -0.75)
COMMON(y1, ref_y1, -0.25)
static void j_4(void) {
  EXT1S(64, mathri_j0_p0, ref_j0, -MAX64, -0x1p-1074, 10000);
  EXT1S(64, mathri_j1_p0, ref_j1, -MAX64, -0x1p-1074, 10000);
  EXT1S(64, mathri_j0_p0, ref_j0, -50, 50, 10000);
  EXT1S(64, mathri_j1_p0, ref_j1, -50, 50, 10000);
  EXT1S(64, mathri_j1_p0, ref_j1, 0x1p-62, 0x1p-58, 10000); /* x/2 alone */
  EXT_BITS(mathri_j0_p0(0.0), 1.0);
  EXT_BITS(mathri_j0_p0(-0.0), 1.0);
  EXT_BITS(mathri_j0_p0(INFINITY), 0.0);
  EXT_BITS(mathri_j0_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_j1_p0(0.0), 0.0);
  EXT_BITS(mathri_j1_p0(-0.0), -0.0);
  EXT_BITS(mathri_j1_p0(INFINITY), 0.0);
  EXT_BITS(mathri_j1_p0(-INFINITY), -0.0);
}
#define Y_ENDS(f, ref) do { \
    EXT1S(64, mathri_##f##_p0, ref, -2, 2, 10000);            /* NaN below 0 */ \
    EXT_BITS(mathri_##f##_p0(0.0), -INFINITY); \
    EXT_BITS(mathri_##f##_p0(-0.0), -INFINITY); \
    EXT_BITS(mathri_##f##_p0(INFINITY), 0.0); \
    EXT_BITS(mathri_##f##_p0(-INFINITY), NAN); \
    EXT_BITS(mathri_##f##_p0(-0x1p-1074), NAN); \
    EXT_BITS(mathri_##f##_p0(-MAX64), NAN); \
  } while (0)
static void y_4(void) {
  Y_ENDS(y0, ref_y0);
  Y_ENDS(y1, ref_y1);
  EXT1S(64, mathri_y0_p0, ref_y0, 0x1p-1002, 0x1p-998, 10000); /* the scale of x */
  EXT1S(64, mathri_y1_p0, ref_y1, 0x1p-451, 0x1p-447, 10000);
  EXT1S(64, mathri_y1_p0, ref_y1, 0x1p-1026, 0x1p-1022, 10000); /* the overflow */
}

#define ALL4(f) f##_0, f##_1, f##_2, f##_3
int main(void) {
  EXT_PARTS(ALL4(j0), ALL4(j1), ALL4(y0), ALL4(y1), j_4, y_4);
  return ext_done();
}
