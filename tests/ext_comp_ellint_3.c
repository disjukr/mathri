/* comp_ellint_3f against MPFR (tests/ext.h). The reference: with a, b -> (a + b)/2, sqrt(a b) from 1, k' to M and
 *   p' = (p^2 + a b)/(2 p),  e = (p^2 - a b)/(p^2 + a b),  Q' = Q e/2,  Q = 1 at first,
 * (DLMF 19.8.5 to 19.8.9) Pi(n) = pi/(4 M) (2 + n/(1 - n) sum Q) from p^2 = 1 - n for n < 1, and the principal value
 * -pi/(4 M) m/(n - m) sum Q from p^2 = 1 - m/n for n > 1. `self` compares it with sums over the definition. */
#include "ext.h"
#include <float.h>
#include <math.h>

#define P 700
static void ref(mpfr_t z, const mpfr_t k, const mpfr_t n) {
  if (mpfr_nan_p(k) || mpfr_nan_p(n) || mpfr_cmpabs_ui(k, 1) > 0) { mpfr_set_nan(z); return; }
  int one = mpfr_cmpabs_ui(k, 1) == 0;
  if (mpfr_inf_p(n)) { if (one) mpfr_set_nan(z); else mpfr_set_zero(z, -mpfr_sgn(n)); return; }
  if (mpfr_cmp_ui(n, 1) == 0) { mpfr_set_inf(z, 1); return; }
  if (one) { mpfr_set_inf(z, mpfr_cmp_ui(n, 1) < 0 ? 1 : -1); return; }
  mpfr_t m, a, b, p, q, s, t, u, v;
  mpfr_inits2(P, m, a, b, p, q, s, t, u, v, (mpfr_ptr)0);
  int big = mpfr_cmp_ui(n, 1) > 0;
  mpfr_sqr(m, k, MPFR_RNDN);
  mpfr_set_ui(a, 1, MPFR_RNDN); mpfr_ui_sub(b, 1, m, MPFR_RNDN); mpfr_sqrt(b, b, MPFR_RNDN);
  if (big) { mpfr_sub(p, n, m, MPFR_RNDN); mpfr_div(p, p, n, MPFR_RNDN); } else mpfr_ui_sub(p, 1, n, MPFR_RNDN);
  mpfr_sqrt(p, p, MPFR_RNDN);
  mpfr_set_ui(q, 1, MPFR_RNDN); mpfr_set_ui(s, 1, MPFR_RNDN);
  for (int i = 0; i < 200; i++) {
    mpfr_mul(t, a, b, MPFR_RNDN); mpfr_sqr(u, p, MPFR_RNDN);
    mpfr_sub(v, u, t, MPFR_RNDN); mpfr_add(u, u, t, MPFR_RNDN);
    mpfr_div(v, v, u, MPFR_RNDN); mpfr_mul(q, q, v, MPFR_RNDN); mpfr_div_2ui(q, q, 1, MPFR_RNDN); mpfr_add(s, s, q, MPFR_RNDN);
    mpfr_div(p, u, p, MPFR_RNDN); mpfr_div_2ui(p, p, 1, MPFR_RNDN);
    mpfr_sub(v, a, b, MPFR_RNDN);
    mpfr_add(a, a, b, MPFR_RNDN); mpfr_div_2ui(a, a, 1, MPFR_RNDN); mpfr_sqrt(b, t, MPFR_RNDN);
    if (mpfr_zero_p(q) || (mpfr_get_exp(q) < -P && (mpfr_zero_p(v) || mpfr_get_exp(v) < -P / 2))) break;
  }
  mpfr_const_pi(t, MPFR_RNDN); mpfr_div(t, t, a, MPFR_RNDN); mpfr_div_2ui(t, t, 2, MPFR_RNDN);
  if (big) { mpfr_sub(u, n, m, MPFR_RNDN); mpfr_div(u, m, u, MPFR_RNDN); mpfr_mul(s, s, u, MPFR_RNDN); mpfr_neg(s, s, MPFR_RNDN); }
  else { mpfr_ui_sub(u, 1, n, MPFR_RNDN); mpfr_div(u, n, u, MPFR_RNDN); mpfr_mul(s, s, u, MPFR_RNDN); mpfr_add_ui(s, s, 2, MPFR_RNDN); }
  mpfr_mul(z, s, t, MPFR_RNDN);
  mpfr_clears(m, a, b, p, q, s, t, u, v, (mpfr_ptr)0);
}

static mpfr_t ck, cn, cz;
/* The definition: midpoint sums over the period of 1/((1 - n s^2) sqrt(1 - m s^2)). For n > 1 the sum of the even points and the
   one shifted so that a pole t0 lies halfway between two points tends to the principal value: the points come in pairs about t0. */
static int self(void) {
  static const double K[] = {0, 0.3, 0.5, 0.8}, N[] = {-7, -0.5, 0.25, 0.75, 1.5, 2.5, 30};
  int bad = 0;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 7; j++) {
    long double k = (long double)K[i], n = (long double)N[j], pi = acosl(-1.0L), s = 0, h = pi / 512, o = h / 2;
    /* poles at +-t0 (mod pi): about each, the lattice t0 + (l + 1/2) h; half the sum over each */
    for (int side = 0; side < (n > 1 ? 2 : 1); side++) {
      if (n > 1) o = (side ? -1 : 1) * asinl(1 / sqrtl(n)) + h / 2;
      for (int l = 0; l < 512; l++) { long double c = sinl(o + l * h), q = c * c; s += 1 / ((1 - n * q) * sqrtl(1 - k * k * q)) / (n > 1 ? 2 : 1); }
    }
    if (n > 1) { /* the lattice about t0 meets the pole -t0 off its middle: its share is h cot(pi x)-like; take it away exactly */
      long double t0 = asinl(1 / sqrtl(n)), r = -1 / (2 * n * sinl(t0) * cosl(t0) * sqrtl(1 - k * k / n)); /* residue at t0, minus it at -t0 */
      s -= (-r) * pi / h * (1 / tanl(pi * (2 * t0 + h / 2) / h));
    }
    mpfr_set_ld(ck, k, MPFR_RNDN); mpfr_set_ld(cn, n, MPFR_RNDN); ref(cz, ck, cn);
    long double w = s * h / 2, z = mpfr_get_ld(cz, MPFR_RNDN);
    if (!(fabsl(w - z) <= 0x1p20L * LDBL_EPSILON * (1 + fabsl(z)))) /* long double may be double */ { printf("self: k = %g, n = %g: %.18Lg, the sum %.18Lg\n", K[i], N[j], z, w); bad++; }
  }
  return bad;
}
static void check(double k, double n) {
  volatile float vk = (float)k, vn = (float)n;
  mpfr_set_d(ck, vk, MPFR_RNDN); mpfr_set_d(cn, vn, MPFR_RNDN); ref(cz, ck, cn);
  EXT_MODES(volatile float y = mathri_comp_ellint_3f_p0(vk, vn); fesetround(FE_TONEAREST);
            ext_one("mathri_comp_ellint_3f_p0", 32, 0, ext_m, vk, vn, y, cz))
}
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double span(double lo, double hi) { return lo + unit() * (hi - lo); }

int main(void) {
  mpfr_inits2(64, ck, cn, (mpfr_ptr)0); mpfr_init2(cz, P);
  if (self()) return 1;
  for (long i = 0; i < 60000; i++) {
    double sk = ext_next() & 1 ? -1 : 1, sn = ext_next() & 1 ? -1 : 1;
    double k1 = 1 - ldexp(1, -(int)(ext_next() % 24) - 1) * span(1, 2), kl = ldexp(span(1, 2), -(int)(ext_next() % 150) - 1);
    double n1 = 1 + sn * ldexp(span(1, 2), -(int)(ext_next() % 24) - 1), nl = sn * ldexp(span(1, 2), (int)(ext_next() % 277) - 149);
    check(sk * unit(), span(-4, 4)); check(sk * k1, span(-4, 4));
    check(sk * unit(), n1); check(sk * k1, n1); check(sk * kl, n1);
    check(sk * unit(), nl); check(sk * k1, nl); check(sk * kl, nl);
  }
  static const uint32_t wn[] = {0x3f800000, 0x00000008, 0x80000008, 0x7f7ffff0, 0xff7ffff0, 0x00800000, 0x40000000, 0xbf800000};
  static const uint32_t wk[] = {0x3f800000, 0x00000004, 0x3f7ffff0, 0x3f000000};
  for (size_t i = 0; i < sizeof wn / sizeof *wn; i++) for (int a = -8; a <= 8; a++)
    for (size_t j = 0; j < sizeof wk / sizeof *wk; j++) for (int b = -4; b <= 4; b++) {
      float n = ext_f32(wn[i] + (uint32_t)a), k = ext_f32(wk[j] + (uint32_t)b);
      check(k, n); check(-k, n);
    }
  const float ks[] = {0.f, -0.f, .5f, -.999f, 0x1p-149f}, nf[] = {-3.f, 0.f, .5f, 0x1.fffffep-1f}, ng[] = {0x1.000002p0f, 2.f, 0x1.fffffep127f};
  for (int s = -1; s <= 1; s += 2) {
    for (int i = 0; i < 4; i++) EXT_BITS(mathri_comp_ellint_3f_p0((float)s, nf[i]), INFINITY);
    for (int i = 0; i < 3; i++) EXT_BITS(mathri_comp_ellint_3f_p0((float)s, ng[i]), -INFINITY);
    EXT_BITS(mathri_comp_ellint_3f_p0((float)s, 1.f), INFINITY);
    EXT_BITS(mathri_comp_ellint_3f_p0((float)s, INFINITY), NAN); EXT_BITS(mathri_comp_ellint_3f_p0((float)s, -INFINITY), NAN);
  }
  for (int i = 0; i < 5; i++) {
    EXT_BITS(mathri_comp_ellint_3f_p0(ks[i], 1.f), INFINITY); EXT_BITS(mathri_comp_ellint_3f_p0(ks[i], INFINITY), -0.f);
    EXT_BITS(mathri_comp_ellint_3f_p0(ks[i], -INFINITY), 0.f); EXT_BITS(mathri_comp_ellint_3f_p0(ks[i], NAN), NAN);
  }
  const float bad[] = {0x1.000002p0f, -2.f, INFINITY, -INFINITY, NAN}, xs[] = {0.f, 1.f, -5.f, INFINITY, -INFINITY, NAN};
  for (int i = 0; i < 5; i++) for (int j = 0; j < 6; j++) EXT_BITS(mathri_comp_ellint_3f_p0(bad[i], xs[j]), NAN);
  EXTSAME2_32(mathri_comp_ellint_3f_p0, -INFINITY, INFINITY, -INFINITY, INFINITY, 100000);
  EXTSAME2_32(mathri_comp_ellint_3f_p0, -1, 1, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_comp_ellint_3f_p0, -1.1, 1.1, -4, 4, 100000);
  EXTSAME2_32(mathri_comp_ellint_3f_p0, 0.99, 1.001, 0.99, 1.01, 100000);
  EXTSAME2_32(mathri_comp_ellint_3f_p0, 0, 1, 0, 1, 100000);
  return ext_done();
}
