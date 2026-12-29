/* The binary64 ellint_1 and ellint_2 against MPFR (tests/ext.h). The reference: with phi = n pi + r, |r| <= pi/2,
 * F(phi) = 2n K + F(r) and E(phi) = 2n E + E(r), and Gauss's descending transformation
 *   tan(p' - p) = (b/a) tan p,  a' = (a + b)/2,  b' = sqrt(a b),  c' = (a - b)/2
 * (Abramowitz and Stegun 17.6): F(r) = p_N/(2^N a_N), K = pi/(2 a_N), E/K = 1 - sum 2^(j-1) c_j^2,
 * E(r) = (E/K) F(r) + sum c_j sin p_j. The programs take the same transformation in a form without the angles p_j. */
#include "ext.h"
#include <sys/wait.h>
#include <unistd.h>

/* phi has at most 1024 bits before the point */
#define P 1500
static void both(mpfr_t f, mpfr_t e, double kd, double xd) {
  if (!(fabs(kd) <= 1) || isnan(xd)) { mpfr_set_nan(f); mpfr_set_nan(e); return; }
  if (isinf(xd) || xd == 0) { mpfr_set_d(f, xd, MPFR_RNDN); mpfr_set_d(e, xd, MPFR_RNDN); return; }
  static mpfr_t k, x, n, r, pi, a, b, c, p, s, t, u, v;
  static int init = 0;
  if (!init) { init = 1; mpfr_inits2(P, k, x, n, r, pi, a, b, c, p, s, t, u, v, (mpfr_ptr)0); mpfr_const_pi(pi, MPFR_RNDN); }
  mpfr_set_d(k, kd, MPFR_RNDN); mpfr_set_d(x, xd, MPFR_RNDN);
  mpfr_div(n, x, pi, MPFR_RNDN); mpfr_rint(n, n, MPFR_RNDN);
  mpfr_mul(t, n, pi, MPFR_RNDN); mpfr_sub(r, x, t, MPFR_RNDN);
  if (fabs(kd) == 1) {
    /* F = asinh(tan r) for n = 0, else infinite; E = 2n + sin r */
    if (mpfr_zero_p(n)) { mpfr_tan(t, r, MPFR_RNDN); mpfr_asinh(f, t, MPFR_RNDN); } else mpfr_set_inf(f, mpfr_sgn(x));
    mpfr_sin(s, r, MPFR_RNDN); mpfr_mul_2ui(n, n, 1, MPFR_RNDN); mpfr_add(e, n, s, MPFR_RNDN);
    return;
  }
  mpfr_set_ui(a, 1, MPFR_RNDN);
  mpfr_sqr(t, k, MPFR_RNDN); mpfr_ui_sub(t, 1, t, MPFR_RNDN); mpfr_sqrt(b, t, MPFR_RNDN);
  mpfr_abs(c, k, MPFR_RNDN); mpfr_set(p, r, MPFR_RNDN); mpfr_set_ui(s, 0, MPFR_RNDN);
  mpfr_sqr(v, c, MPFR_RNDN); mpfr_div_2ui(v, v, 1, MPFR_RNDN); /* v = sum 2^(j-1) c_j^2 */
  int N = 0;
  while (!mpfr_zero_p(c) && mpfr_get_exp(c) > -200) {
    mpfr_div(t, p, pi, MPFR_RNDN); mpfr_rint(t, t, MPFR_RNDN); mpfr_mul(t, t, pi, MPFR_RNDN);
    mpfr_tan(u, p, MPFR_RNDN); mpfr_mul(u, u, b, MPFR_RNDN); mpfr_div(u, u, a, MPFR_RNDN); mpfr_atan(u, u, MPFR_RNDN);
    mpfr_add(p, p, t, MPFR_RNDN); mpfr_add(p, p, u, MPFR_RNDN);
    mpfr_sub(c, a, b, MPFR_RNDN); mpfr_div_2ui(c, c, 1, MPFR_RNDN);
    mpfr_mul(t, a, b, MPFR_RNDN); mpfr_add(a, a, b, MPFR_RNDN); mpfr_div_2ui(a, a, 1, MPFR_RNDN); mpfr_sqrt(b, t, MPFR_RNDN);
    N++;
    mpfr_sin(t, p, MPFR_RNDN); mpfr_mul(t, t, c, MPFR_RNDN); mpfr_add(s, s, t, MPFR_RNDN);
    mpfr_sqr(t, c, MPFR_RNDN); mpfr_mul_2ui(t, t, (unsigned long)(N - 1), MPFR_RNDN); mpfr_add(v, v, t, MPFR_RNDN);
  }
  mpfr_ui_sub(v, 1, v, MPFR_RNDN);
  mpfr_div(p, p, a, MPFR_RNDN); mpfr_div_2ui(p, p, (unsigned long)N, MPFR_RNDN); /* F(r) */
  mpfr_mul(u, n, pi, MPFR_RNDN); mpfr_div(u, u, a, MPFR_RNDN);                   /* 2n K */
  mpfr_add(f, u, p, MPFR_RNDN);
  mpfr_mul(t, f, v, MPFR_RNDN); mpfr_add(e, t, s, MPFR_RNDN);
}

static mpfr_t cf, ce;
static double worst[2], at[2][2];
static void see(int j, double k, double x, double y, mpfr_t v) { /* the error in RN, for the report */
  if (!isfinite(y) || !mpfr_regular_p(v) || mpfr_get_exp(v) < -1000) return;
  mpfr_t d;
  mpfr_init2(d, 64);
  mpfr_sub_d(d, v, y, MPFR_RNDA); mpfr_div_2si(d, d, (long)mpfr_get_exp(v) - 53, MPFR_RNDA);
  double r = fabs(mpfr_get_d(d, MPFR_RNDA));
  if (r > worst[j]) { worst[j] = r; at[j][0] = k; at[j][1] = x; }
  mpfr_clear(d);
}
static void check(double k, double x) {
  both(cf, ce, k, x);
  volatile double vk = k, vx = x;
  EXT_MODES(volatile double y = mathri_ellint_1_p0(vk, vx); volatile double z = mathri_ellint_2_p0(vk, vx); fesetround(FE_TONEAREST);
            ext_one("mathri_ellint_1_p0", 64, 0, ext_m, k, x, y, cf); ext_one("mathri_ellint_2_p0", 64, 0, ext_m, k, x, z, ce);
            if (ext_m == 0) { see(0, k, x, y, cf); see(1, k, x, z, ce); })
}
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double span(double lo, double hi) { return lo + unit() * (hi - lo); }
static double sg(void) { return ext_next() & 1 ? -1 : 1; }
static int upto(int n) { return (int)(ext_next() % (uint64_t)n); }

static void part(int g, long n) {
  const double hp = 1.5707963267948966;
  for (long i = 0; i < n; i++) {
    double k1 = 1 - ldexp(span(1, 2), -2 - upto(52)), kl = ldexp(span(1, 2), -1 - upto(i & 1 ? 60 : 1074));
    switch (g) {
    case 0:
      check(sg() * unit(), sg() * span(0, hp));                                              /* the first quarter */
      check(sg() * unit(), sg() * span(0, 40));                                              /* a few periods */
      check(sg() * kl, sg() * ldexp(span(1, 2), -1 - upto(26)));                             /* log-uniform */
      check(sg() * span(0.8, 0.93), sg() * ldexp(span(1, 2), 1 - upto(27)));                 /* about the choice of the path */
      break;
    case 1:
      check(sg() * k1, sg() * span(0, 12));                                                  /* k near 1 */
      check(sg() * k1, sg() * (upto(7) * hp + sg() * ldexp(span(1, 2), -upto(52))));         /* and near a multiple of pi/2 */
      check(sg() * unit(), sg() * (upto(7) * hp + sg() * ldexp(span(1, 2), -upto(52))));
      break;
    case 2:
      check(sg() * kl, sg() * ldexp(span(1, 2), upto(2098) - 1074));                         /* every magnitude */
      check(sg() * unit(), sg() * ldexp(span(1, 2), upto(1024)));
      check(sg() * k1, sg() * ldexp(span(1, 2), upto(1024)));
      check(sg() * unit(), sg() * ldexp(span(1, 2), 890 + upto(134)));
      break;
    default:
      check(sg(), sg() * span(0, i & 1 ? 40 : hp));                                          /* |k| = 1 */
      check(sg(), sg() * ldexp(span(1, 2), upto(2098) - 1074));
      check(sg(), sg() * ldexp(span(1, 2), upto(1050) - 26));
      check(sg(), sg() * (upto(7) * hp + sg() * ldexp(span(1, 2), -upto(52))));
    }
  }
}

int main(void) {
  mpfr_inits2(P, cf, ce, (mpfr_ptr)0);
  /* the four parts side by side: the reference takes most of the time */
  int bad = 0, st;
  fflush(stdout);
  for (int g = 0; g < 4; g++) if (!fork()) {
    mpfr_free_cache();
    ext_s += (uint64_t)g << 32;
    part(g, 6000);
    printf("part %d: %ld results, %ld bad; in RN ellint_1_p0 is within %.4f ulp (%a, %a), ellint_2_p0 within %.4f ulp (%a, %a)\n", g, ext_n, ext_nbad,
           worst[0], at[0][0], at[0][1], worst[1], at[1][0], at[1][1]);
    fflush(stdout);
    _exit(ext_nbad != 0);
  }
  for (int g = 0; g < 4; g++) { wait(&st); bad += st != 0; }
  ext_nbad += bad;
  /* the ends of the program's parts, |k| = 1 there too */
  static const uint64_t wx[] = {0x3e50000000000000, 0x3ff921fb54442d18, 0x400921fb54442d18, 0x4012d97c7f3321d2, 0x41d0000000000000, 0x4630000000000000,
                                0x7ffffffffffffff0 - (UINT64_C(1) << 52), 0x0000000000000010, 0x0010000000000000};
  static const uint64_t wk[] = {0x3ff0000000000000, 0x0000000000000004, 0x3fec800000000000, 0x3feb000000000000, 0x3fe0000000000000};
  for (size_t i = 0; i < sizeof wx / sizeof *wx; i++) for (int a = -4; a <= 4; a++)
    for (size_t j = 0; j < sizeof wk / sizeof *wk; j++) for (int b = -3; b <= 3; b++) {
      double x = ext_f64(wx[i] + (uint64_t)(int64_t)a), k = ext_f64(wk[j] + (uint64_t)(int64_t)b);
      if (fabs(k) <= 1 && isfinite(x)) { check(k, x); check(-k, -x); }
    }
  const double bad1[] = {0x1.0000000000001p0, -0x1.0000000000001p0, 2, -0x1.fffffffffffffp1023, INFINITY, -INFINITY, NAN}, xs[] = {0., -1., 5., INFINITY, NAN};
  for (int i = 0; i < 7; i++) for (int j = 0; j < 5; j++) {
    EXT_BITS(mathri_ellint_1_p0(bad1[i], xs[j]), NAN); EXT_BITS(mathri_ellint_2_p0(bad1[i], xs[j]), NAN); }
  const double ks[] = {0., -0., .5, .95, -1., 1., 0x1p-1074}, es[] = {0., -0., INFINITY, -INFINITY, NAN, 0x1p-1074, -0x1p-1000, 0x1p-27};
  for (int i = 0; i < 7; i++) for (int j = 0; j < 8; j++) {
    EXT_BITS(mathri_ellint_1_p0(ks[i], es[j]), es[j]); EXT_BITS(mathri_ellint_2_p0(ks[i], es[j]), es[j]); }
  EXT_BITS(mathri_ellint_1_p0(1., 2.), INFINITY); EXT_BITS(mathri_ellint_1_p0(-1., -2.), -INFINITY);
  EXT_BITS(mathri_ellint_1_p0(1., 0x1.fffffffffffffp1023), INFINITY);
#define SAME(k0, k1, x0, x1, n) \
  EXTSAME2_64(mathri_ellint_1_p0, k0, k1, x0, x1, n); EXTSAME2_64(mathri_ellint_2_p0, k0, k1, x0, x1, n)
  SAME(-1, 1, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 50000);
  SAME(-1.1, 1.1, -20, 20, 50000);
  SAME(0x1p-1074, 1, 0x1p-1074, 2, 50000);
  SAME(0.99, 1.001, -40, 40, 50000);
  SAME(0.8, 0.93, -40, 40, 50000);
  SAME(-1, 1, -0x1p-25, 0x1p-25, 20000);
  SAME(-INFINITY, INFINITY, -INFINITY, INFINITY, 50000);
  return ext_done();
}
