/* `powm1f` and `powm1`, x^y - 1, against MPFR (tests/ext.h): the domain of `pow` on random pairs, pairs whose
 * result is near 0, near overflow and huge or tiny y, negative x with integers y, and the special values. */
#include "ext.h"
#include <math.h>

/* e^t - 1 for t = y*log|x|, or -(e^t + 1) for x < 0 and an odd integer y. */
static void ref_powm1(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_t t, h;
  if (mpfr_zero_p(y)) { mpfr_set_ui(r, 0, MPFR_RNDN); return; }
  if (mpfr_sgn(x) < 0 && !mpfr_integer_p(y)) { mpfr_set_nan(r); return; }
  mpfr_init2(t, mpfr_get_prec(r) + 100);
  mpfr_init2(h, 64);
  mpfr_abs(h, x, MPFR_RNDN);
  mpfr_log(t, h, MPFR_RNDN);
  mpfr_mul(t, t, y, MPFR_RNDN);
  int odd = 0;
  if (mpfr_sgn(x) < 0) {
    mpfr_div_2ui(h, y, 1, MPFR_RNDN);
    odd = !mpfr_integer_p(h);
  }
  if (odd) {
    mpfr_exp(t, t, MPFR_RNDN);
    mpfr_add_ui(t, t, 1, MPFR_RNDN);
    mpfr_neg(r, t, MPFR_RNDN);
  } else mpfr_expm1(r, t, MPFR_RNDN);
  mpfr_clears(t, h, (mpfr_ptr)0);
}

static mpfr_t cx, cy, cv;
static void check(double x, double y) {
  if (x == 0 || !isfinite(x) || !isfinite(y)) return;
  mpfr_set_d(cx, x, MPFR_RNDN); mpfr_set_d(cy, y, MPFR_RNDN);
  ref_powm1(cv, cx, cy);
  volatile double vx = x, vy = y;
  EXT_MODES(volatile double r = mathri_powm1_p0(vx, vy); fesetround(FE_TONEAREST);
            ext_one("mathri_powm1_p0", 64, 0, ext_m, x, y, r, cv))
}
static void checkf(double x, double y) {
  volatile float vx = (float)x, vy = (float)y;
  if (vx == 0 || !isfinite(vx) || !isfinite(vy)) return;
  mpfr_set_d(cx, vx, MPFR_RNDN); mpfr_set_d(cy, vy, MPFR_RNDN);
  ref_powm1(cv, cx, cy);
  EXT_MODES(volatile float r = mathri_powm1f_p0(vx, vy); fesetround(FE_TONEAREST);
            ext_one("mathri_powm1f_p0", 32, 0, ext_m, vx, vy, r, cv))
}

/* y with y*log2(x) near T. */
static void at(void (*c)(double, double), double x, double T) {
  double l = log2(fabs(x));
  if (l != 0) c(x, T / l);
}

/* C's pow less 1; a zero of either sign for a zero. */
static void special(double x, double y) {
  volatile double vx = x, vy = y, w = pow(vx, vy) - 1;
  volatile float fx = (float)x, fy = (float)y, wf = powf(fx, fy) - 1;
  EXT_MODES(volatile double r = mathri_powm1_p0(vx, vy); volatile float s = mathri_powm1f_p0(fx, fy);
            fesetround(FE_TONEAREST); ext_n += 2;
            if (!(isnan(w) ? isnan(r) : r == w) && ext_nbad++ < 40)
              printf("BAD powm1 %s: (%a, %a) gives %a, want %a\n", ext_mname[ext_m], x, y, r, w);
            if (!(isnan(wf) ? isnan(s) : s == wf) && ext_nbad++ < 40)
              printf("BAD powm1f %s: (%a, %a) gives %a, want %a\n", ext_mname[ext_m], x, y, s, wf))
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  mpfr_inits2(64, cx, cy, (mpfr_ptr)0);
  mpfr_init2(cv, 320);
  const double M = 0x1.fffffffffffffp1023, Mf = 0x1.fffffep127;
#define IN(b, lo, hi) ext_input(b, (long)(ext_next() >> 2) | 2, lo, hi)
  for (int i = 0; i < 100000; i++) {
    check(IN(64, 0x1p-1074, M), IN(64, -M, M));
    checkf(IN(32, 0x1p-149, Mf), IN(32, -Mf, Mf));
    check(IN(64, 0x1p-1074, M), IN(64, -2, 2));
    checkf(IN(32, 0x1p-149, Mf), IN(32, -2, 2));
    check(IN(64, 0.5, 2), IN(64, -1000, 1000));
    checkf(IN(32, 0.5, 2), IN(32, -100, 100));
    /* the exponent T = y*log2(x) at will */
    double x = IN(64, 0x1p-1074, M), z = IN(64, 0.75, 1.5), T = IN(64, -1, 1);
    double f = IN(32, 0x1p-149, Mf), g = IN(32, 0.75, 1.5);
    at(check, x, T); at(check, z, T); at(checkf, f, T); at(checkf, g, T);
    T = IN(64, -1100, 1100);
    at(check, x, T); at(check, z, T); at(checkf, f, T / 7); at(checkf, g, T / 7);
    T = ldexp(IN(64, 0.96, 1.04), (int[]){-30, -3, 6, 10}[i & 3]) * (i & 4 ? 1 : -1);  /* the borders of the paths */
    at(check, x, T); at(check, z, T); at(checkf, f, T / 8); at(checkf, g, T / 8);
  }
  for (int i = 0; i < 50000; i++) {
    /* x next to 1, y up to the largest and down to the least */
    double k = (double)((int64_t)(ext_next() % 65) - 32), s = ldexp(1, (int)(ext_next() % 40));
    double x = 1 + k * s * 0x1p-53, f = 1 + k * ldexp(1, (int)(ext_next() % 12)) * 0x1p-24;
    check(x, IN(64, -M, M)); checkf(f, IN(32, -Mf, Mf));
    at(check, x, IN(64, -1030, 1030)); at(checkf, f, IN(32, -130, 130));
    check(x, IN(64, -0x1p-1000, 0x1p-1000)); checkf(f, IN(32, -0x1p-126, 0x1p-126));
    check(IN(64, 0x1p-1074, M), IN(64, -0x1p-1015, 0x1p-1015));
    checkf(IN(32, 0x1p-149, Mf), IN(32, -0x1p-120, 0x1p-120));
    check(1 + k * 0x1p-53, IN(64, 0x1p62, 0x1p66)); check(1 + k * 0x1p-53, -IN(64, 0x1p62, 0x1p66));
    /* x < 0 */
    double n = (double)((int64_t)(ext_next() % 2001) - 1000), m = trunc(IN(64, -0x1p55, 0x1p55));
    double u = IN(64, 0.4, 2.5), v = IN(32, 0.4, 2.5);
    check(-u, n); checkf(-v, n); check(-x, m); checkf(-f, trunc(m * 0x1p-30));
    check(-IN(64, 0x1p-1074, M), (double)((int)(ext_next() % 9) - 4));
    checkf(-IN(32, 0x1p-149, Mf), (double)((int)(ext_next() % 9) - 4));
    check(-u, n + 0.5); checkf(-v, n + 0.5);
    check(-x, IN(64, 0x1p60, M)); check(-1, m); checkf(-1, n);
  }
  static const double v[] = {0.0, 0x1p-1074, 0x1p-149, 0.5, 1.0, 2.0, 3.0, 3.5, 4.0, 0x1p64, 0x1p1000, INFINITY, NAN};
  enum { N = sizeof v / sizeof *v };
  for (int i = 0; i < 2 * N; i++)
    for (int j = 0; j < 2 * N; j++) {
      double x = v[i / 2], y = v[j / 2];
      x = i & 1 ? -x : x; y = j & 1 ? -y : y;
      if (x == 0 || !isfinite(x) || !isfinite(y) || y == 0 || fabs(x) == 1) special(x, y);
    }
  return ext_done();
}
