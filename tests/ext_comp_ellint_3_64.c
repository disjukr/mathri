/* The binary64 comp_ellint_3 against MPFR (tests/ext.h). The reference is that of comp_ellint_3f with more bits: with
 * a, b -> (a + b)/2, sqrt(a b) from 1, k' to M and
 *   p' = (p^2 + a b)/(2 p),  e = (p^2 - a b)/(p^2 + a b),  Q' = Q e/2,  Q = 1 at first,
 * (DLMF 19.8.5 to 19.8.9) Pi(n) = pi/(4 M) (2 + n/(1 - n) sum Q) from p^2 = 1 - n for n < 1, and the principal value
 * -pi/(4 M) m/(n - m) sum Q from p^2 = 1 - m/n for n > 1. The program takes neither these sums nor, for large |n|, this p.
 * `self` compares the reference with sums over the definition. */
#include "ext.h"
#include <float.h>
#include <math.h>
#include <sys/wait.h>
#include <unistd.h>

/* n = -2^1023 loses 512 bits against 2 and takes as many steps. */
#define P 1700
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
  for (int i = 0; i < 4000; i++) {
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
static double worst[2], at[2][2];
static void see(double k, double n, double y, mpfr_t v) { /* the error in RN, for the report: normal and subnormal results */
  if (!isfinite(y) || !mpfr_regular_p(v)) return;
  static mpfr_t d; static int init = 0;
  if (!init) { init = 1; mpfr_init2(d, 64); }
  long e = (long)mpfr_get_exp(v), s = e < -1021;
  mpfr_sub_d(d, v, y, MPFR_RNDA); mpfr_div_2si(d, d, s ? -1074 : e - 53, MPFR_RNDA);
  double r = fabs(mpfr_get_d(d, MPFR_RNDA));
  if (r > worst[s]) { worst[s] = r; at[s][0] = k; at[s][1] = n; }
}
static void check(double k, double n) {
  volatile double vk = k, vn = n;
  mpfr_set_d(ck, k, MPFR_RNDN); mpfr_set_d(cn, n, MPFR_RNDN); ref(cz, ck, cn);
  EXT_MODES(volatile double y = mathri_comp_ellint_3_p0(vk, vn); fesetround(FE_TONEAREST);
            ext_one("mathri_comp_ellint_3_p0", 64, 0, ext_m, k, n, y, cz); if (ext_m == 0) see(k, n, y, cz);)
}
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double span(double lo, double hi) { return lo + unit() * (hi - lo); }
static double sg(void) { return ext_next() & 1 ? -1 : 1; }
static int upto(int n) { return (int)(ext_next() % (uint64_t)n); }

static void part(int g, long N) {
  for (long i = 0; i < N; i++) {
    double k1 = 1 - ldexp(span(1, 2), -2 - upto(52)), kl = ldexp(span(1, 2), -1 - upto(i & 1 ? 60 : 1074)), u = unit();
    double n1 = 1 + sg() * ldexp(span(1, 2), -1 - upto(52)), e = 1 + sg() * ldexp(unit(), -upto(53)), nl = sg() * ldexp(span(1, 2), upto(i & 1 ? 120 : 1200) - (i & 1 ? 60 : 1100));
    switch (g) {
    case 0:
      check(sg() * u, span(-4, 4)); check(sg() * span(0.8, 0.88), span(-4, 4));  /* the sizes in use, and about the choice of the path */
      check(sg() * k1, span(-4, 4)); check(sg() * kl, span(-4, 4));
      check(sg() * u, n1); check(sg() * k1, n1); check(sg() * kl, n1);           /* about the pole */
      break;
    case 1:
      check(sg() * u, nl); check(sg() * k1, nl); check(sg() * kl, nl);           /* every magnitude */
      check(sg() * kl, ldexp(span(1, 2), upto(40)));                             /* subnormal and vanishing results */
      check(sg() * ldexp(span(1, 2), -470 - upto(80)), ldexp(span(1, 2), upto(150)));
      break;
    case 2:                                                                      /* n near k, -k and k^2 */
      check(sg() * u, u * e); check(sg() * u, -u * e); check(sg() * u, u * u * e); check(sg() * k1, k1 * e); check(sg() * k1, -k1 * e);
      check(sg() * kl, kl * e); check(sg() * kl, -kl * e); check(sg() * k1, k1 * k1 * e);
      break;
    default:                                                                     /* huge n: the reference takes long */
      if (i % 8) break;
      check(sg() * u, sg() * ldexp(span(1, 2), upto(1024))); check(sg() * k1, sg() * ldexp(span(1, 2), upto(1024)));
      check(sg() * kl, sg() * ldexp(span(1, 2), upto(1024))); check(sg() * u, sg() * ldexp(span(1, 2), 1000 + upto(24)));
    }
  }
}

int main(void) {
  mpfr_inits2(64, ck, cn, (mpfr_ptr)0); mpfr_init2(cz, P);
  if (self()) return 1;
  /* the four parts side by side: the reference takes most of the time */
  int bad = 0, st;
  fflush(stdout);
  for (int g = 0; g < 4; g++) if (!fork()) {
    mpfr_free_cache();
    ext_s += (uint64_t)g << 32;
    part(g, 8000);
    printf("part %d: %ld results, %ld bad; in RN within %.4f ulp (%a, %a), subnormal within %.4f (%a, %a)\n", g, ext_n, ext_nbad,
           worst[0], at[0][0], at[0][1], worst[1], at[1][0], at[1][1]);
    fflush(stdout);
    _exit(ext_nbad != 0);
  }
  for (int g = 0; g < 4; g++) { wait(&st); bad += st != 0; }
  ext_nbad += bad;
  /* the ends of the program's parts */
  static const uint64_t wn[] = {0x3ff0000000000000, 0x0000000000000004, 0x3a50000000000000, 0x3feb000000000000, 0x3fe0000000000000, 0x4000000000000000,
                                0x4010000000000000, 0x4020000000000000, 0x7feffffffffffffc};
  static const uint64_t wk[] = {0x3ff0000000000000, 0x0000000000000004, 0x3a50000000000000, 0x3feb000000000000, 0x1e60000000000000, 0x3fe0000000000000};
  for (size_t i = 0; i < sizeof wn / sizeof *wn; i++) for (int a = -3; a <= 3; a++)
    for (size_t j = 0; j < sizeof wk / sizeof *wk; j++) for (int b = -3; b <= 3; b++) {
      double n = ext_f64(wn[i] + (uint64_t)(int64_t)a), k = ext_f64(wk[j] + (uint64_t)(int64_t)b);
      if (isfinite(n)) { check(k, n); check(-k, -n); }
    }
  const double ks[] = {0., -0., .5, -.999, 0x1p-1074, 0x1p-537}, nf[] = {-3., 0., .5, 0x1.fffffffffffffp-1, -0x1.fffffffffffffp1023},
               ng[] = {0x1.0000000000001p0, 2., 0x1.fffffffffffffp1023};
  for (int s = -1; s <= 1; s += 2) {
    for (int i = 0; i < 5; i++) EXT_BITS(mathri_comp_ellint_3_p0(s, nf[i]), INFINITY);
    for (int i = 0; i < 3; i++) EXT_BITS(mathri_comp_ellint_3_p0(s, ng[i]), -INFINITY);
    EXT_BITS(mathri_comp_ellint_3_p0(s, 1.), INFINITY);
    EXT_BITS(mathri_comp_ellint_3_p0(s, INFINITY), NAN); EXT_BITS(mathri_comp_ellint_3_p0(s, -INFINITY), NAN);
  }
  for (int i = 0; i < 6; i++) {
    EXT_BITS(mathri_comp_ellint_3_p0(ks[i], 1.), INFINITY); EXT_BITS(mathri_comp_ellint_3_p0(ks[i], INFINITY), -0.);
    EXT_BITS(mathri_comp_ellint_3_p0(ks[i], -INFINITY), 0.); EXT_BITS(mathri_comp_ellint_3_p0(ks[i], NAN), NAN);
  }
  const double wrong[] = {0x1.0000000000001p0, -2., INFINITY, -INFINITY, NAN}, xs[] = {0., 1., -5., INFINITY, -INFINITY, NAN};
  for (int i = 0; i < 5; i++) for (int j = 0; j < 6; j++) EXT_BITS(mathri_comp_ellint_3_p0(wrong[i], xs[j]), NAN);
#define SAME(k0, k1, x0, x1, n) EXTSAME2_64(mathri_comp_ellint_3_p0, k0, k1, x0, x1, n)
  SAME(-INFINITY, INFINITY, -INFINITY, INFINITY, 50000);
  SAME(-1, 1, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 50000);
  SAME(-1.1, 1.1, -4, 4, 50000);
  SAME(0.99, 1.001, 0.99, 1.01, 50000);
  SAME(0x1p-1074, 1, 0x1p-1074, 1, 50000);
  SAME(0.8, 0.88, -4, 4, 50000);
  return ext_done();
}
