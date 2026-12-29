/* ellint_1f, ellint_2f against MPFR (tests/ext.h). The reference: with phi = n pi + r, |r| <= pi/2,
 * F(phi) = 2n K + F(r) and E(phi) = 2n E + E(r) (r is taken to 400 bits past the point), and Gauss's descending transformation
 *   tan(p' - p) = (b/a) tan p,  a' = (a + b)/2,  b' = sqrt(a b),  c' = (a - b)/2
 * (Abramowitz and Stegun 17.6): F(r) = p_N/(2^N a_N), K = pi/(2 a_N), E/K = 1 - sum 2^(j-1) c_j^2,
 * E(r) = (E/K) F(r) + sum c_j sin p_j. The programs halve the angle instead. */
#include "ext.h"
#include <math.h>

#define P 700
/* both: *f = F(k, x), *e = E(k, x) */
static void both(mpfr_t f, mpfr_t e, const mpfr_t k, const mpfr_t x) {
  if (mpfr_nan_p(k) || mpfr_nan_p(x) || mpfr_cmpabs_ui(k, 1) > 0) { mpfr_set_nan(f); mpfr_set_nan(e); return; }
  if (mpfr_inf_p(x) || mpfr_zero_p(x)) { mpfr_set(f, x, MPFR_RNDN); mpfr_set(e, x, MPFR_RNDN); return; }
  mpfr_t n, r, pi, a, b, c, p, s, t, u, v;
  mpfr_inits2(P, n, r, pi, a, b, c, p, s, t, u, v, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_div(n, x, pi, MPFR_RNDN); mpfr_rint(n, n, MPFR_RNDN);
  mpfr_mul(t, n, pi, MPFR_RNDN); mpfr_sub(r, x, t, MPFR_RNDN);
  if (mpfr_cmpabs_ui(k, 1) == 0) {
    /* F = asinh(tan r) for n = 0, else infinite; E = 2n + sin r */
    if (mpfr_zero_p(n)) { mpfr_tan(t, r, MPFR_RNDN); mpfr_asinh(f, t, MPFR_RNDN); } else mpfr_set_inf(f, mpfr_sgn(x));
    mpfr_sin(s, r, MPFR_RNDN); mpfr_mul_2ui(n, n, 1, MPFR_RNDN); mpfr_add(e, n, s, MPFR_RNDN);
  } else {
    mpfr_set_ui(a, 1, MPFR_RNDN);
    mpfr_sqr(t, k, MPFR_RNDN); mpfr_ui_sub(t, 1, t, MPFR_RNDN); mpfr_sqrt(b, t, MPFR_RNDN);
    mpfr_abs(c, k, MPFR_RNDN); mpfr_set(p, r, MPFR_RNDN); mpfr_set_ui(s, 0, MPFR_RNDN);
    mpfr_sqr(v, c, MPFR_RNDN); mpfr_div_2ui(v, v, 1, MPFR_RNDN); /* v = sum 2^(j-1) c_j^2 */
    int N = 0;
    while (!mpfr_zero_p(c) && mpfr_get_exp(c) > -P / 2 - 20) {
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
    mpfr_add(t, u, p, MPFR_RNDN); mpfr_mul(t, t, v, MPFR_RNDN); mpfr_add(e, t, s, MPFR_RNDN);
  }
  mpfr_clears(n, r, pi, a, b, c, p, s, t, u, v, (mpfr_ptr)0);
}

static mpfr_t ck, cx, cf, ce;
static void check(double k, double x) {
  volatile float vk = (float)k, vx = (float)x;
  mpfr_set_d(ck, vk, MPFR_RNDN); mpfr_set_d(cx, vx, MPFR_RNDN); both(cf, ce, ck, cx);
  EXT_MODES(volatile float y = mathri_ellint_1f_p0(vk, vx); volatile float z = mathri_ellint_2f_p0(vk, vx); fesetround(FE_TONEAREST);
            ext_one("mathri_ellint_1f_p0", 32, 0, ext_m, vk, vx, y, cf); ext_one("mathri_ellint_2f_p0", 32, 0, ext_m, vk, vx, z, ce))
}
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double span(double lo, double hi) { return lo + unit() * (hi - lo); }

int main(void) {
  mpfr_inits2(64, ck, cx, (mpfr_ptr)0); mpfr_inits2(P, cf, ce, (mpfr_ptr)0);
  const double hp = 1.5707963267948966;
  for (long i = 0; i < 60000; i++) {
    double sk = ext_next() & 1 ? -1 : 1, sx = ext_next() & 1 ? -1 : 1;
    double k1 = 1 - ldexp(1, -(int)(ext_next() % 24) - 1) * span(1, 2), kl = ldexp(span(1, 2), -(int)(ext_next() % 150) - 1);
    double m = (double)(ext_next() % 7);
    check(sk * unit(), sx * span(0, hp));                                                    /* the first quarter */
    check(sk * unit(), sx * span(0, 40));                                                    /* a few periods */
    check(sk * k1, sx * span(0, 12));                                                        /* k near 1 */
    check(sk * k1, sx * (m * hp + (ext_next() & 1 ? -1 : 1) * ldexp(span(1, 2), -(int)(ext_next() % 25)))); /* and near a multiple of pi/2 */
    check(sk * kl, sx * ldexp(span(1, 2), (int)(ext_next() % 277) - 149));                   /* every magnitude */
    check(sk * unit(), sx * ldexp(span(1, 2), (int)(ext_next() % 20) + 15));                 /* around 2^20 and 2^40 */
    check(sk * k1, sx * ldexp(span(1, 2), (int)(ext_next() % 108) + 20));
    if (i < 20000) check(sk, sx * span(0, i & 1 ? 40 : hp));                                 /* |k| = 1 */
    if (i < 20000) check(sk, sx * ldexp(span(1, 2), (int)(ext_next() % 277) - 149));
  }
  /* the ends of the program's parts, |k| = 1 there too */
  static const uint32_t wx[] = {0x39800000, 0x3fc90fdb, 0x40490fdb, 0x4096cbe4, 0x49800000, 0x7f7ffff0, 0x00000010, 0x00800000};
  static const uint32_t wk[] = {0x3f800000, 0x00000004, 0x3f7fffff, 0x3f79999a, 0x3f000000};
  for (size_t i = 0; i < sizeof wx / sizeof *wx; i++) for (int a = -8; a <= 8; a++)
    for (size_t j = 0; j < sizeof wk / sizeof *wk; j++) for (int b = -3; b <= 3; b++) {
      float x = ext_f32(wx[i] + (uint32_t)a), k = ext_f32(wk[j] + (uint32_t)b);
      if (fabsf(k) <= 1 && isfinite(x)) { check(k, x); check(-k, -x); }
    }
  const float bad[] = {1.0000001f, -1.0000001f, 2.f, -0x1.fffffep127f, INFINITY, -INFINITY, NAN}, xs[] = {0.f, -1.f, 5.f, INFINITY, NAN};
  for (int i = 0; i < 7; i++) for (int j = 0; j < 5; j++) {
    EXT_BITS(mathri_ellint_1f_p0(bad[i], xs[j]), NAN); EXT_BITS(mathri_ellint_2f_p0(bad[i], xs[j]), NAN); }
  const float ks[] = {0.f, -0.f, .5f, -1.f, 1.f, 0x1p-149f}, es[] = {0.f, -0.f, INFINITY, -INFINITY, NAN};
  for (int i = 0; i < 6; i++) for (int j = 0; j < 5; j++) {
    EXT_BITS(mathri_ellint_1f_p0(ks[i], es[j]), es[j]); EXT_BITS(mathri_ellint_2f_p0(ks[i], es[j]), es[j]); }
  EXT_BITS(mathri_ellint_1f_p0(1.f, 2.f), INFINITY); EXT_BITS(mathri_ellint_1f_p0(-1.f, -2.f), -INFINITY);
  EXTSAME2_32(mathri_ellint_1f_p0, -1, 1, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_ellint_1f_p0, -1.1, 1.1, -20, 20, 100000);
  EXTSAME2_32(mathri_ellint_1f_p0, 0x1p-149, 1, 0x1p-149, 2, 100000);
  EXTSAME2_32(mathri_ellint_2f_p0, -1, 1, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_ellint_2f_p0, -1.1, 1.1, -20, 20, 100000);
  EXTSAME2_32(mathri_ellint_2f_p0, 0x1p-149, 1, 0x1p-149, 2, 100000);
  /* k near 1, |phi| around 2^-12, and every word, infinities and NaN included */
  EXTSAME2_32(mathri_ellint_1f_p0, 0.99, 1.001, -40, 40, 100000); EXTSAME2_32(mathri_ellint_2f_p0, 0.99, 1.001, -40, 40, 100000);
  EXTSAME2_32(mathri_ellint_1f_p0, -1, 1, -0x1p-11, 0x1p-11, 20000); EXTSAME2_32(mathri_ellint_2f_p0, -1, 1, -0x1p-11, 0x1p-11, 20000);
  EXTSAME2_32(mathri_ellint_1f_p0, -INFINITY, INFINITY, -INFINITY, INFINITY, 100000); EXTSAME2_32(mathri_ellint_2f_p0, -INFINITY, INFINITY, -INFINITY, INFINITY, 100000);
  return ext_done();
}
