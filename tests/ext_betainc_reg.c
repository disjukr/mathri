/* betainc_regf(a, b, x) = I_x(a, b) = (integral of t^(a-1) (1-t)^(b-1) from 0 to x)/B(a, b), against MPFR (tests/ext.h). */
#include "ext.h"

#define PREC 640

/* x^a (1-x)^b/B(a, b); log(Gamma) of up to 2^128 loses 135 bits. */
static void density(mpfr_t d, const mpfr_t a, const mpfr_t b, const mpfr_t x, const mpfr_t y) {
  mpfr_t s, t;
  mpfr_inits2(PREC + 160, s, t, (mpfr_ptr)0);
  mpfr_set_prec(d, PREC + 160);
  mpfr_log(d, x, MPFR_RNDN); mpfr_mul(d, d, a, MPFR_RNDN);
  mpfr_log(t, y, MPFR_RNDN); mpfr_mul(t, t, b, MPFR_RNDN); mpfr_add(d, d, t, MPFR_RNDN);
  mpfr_add(s, a, b, MPFR_RNDN); mpfr_lngamma(t, s, MPFR_RNDN); mpfr_add(d, d, t, MPFR_RNDN);
  /* Gamma(z) = Gamma(1+z)/z: exact near 0 */
  mpfr_add_ui(s, a, 1, MPFR_RNDN); mpfr_lngamma(t, s, MPFR_RNDN); mpfr_sub(d, d, t, MPFR_RNDN);
  mpfr_add_ui(s, b, 1, MPFR_RNDN); mpfr_lngamma(t, s, MPFR_RNDN); mpfr_sub(d, d, t, MPFR_RNDN);
  mpfr_exp(d, d, MPFR_RNDN);
  mpfr_mul(d, d, a, MPFR_RNDN); mpfr_mul(d, d, b, MPFR_RNDN);
  mpfr_clears(s, t, (mpfr_ptr)0);
}

/* I by its series x^a y^b/(a B) (1 + x (a+b)/(a+1) + x^2 (a+b)(a+b+1)/((a+1)(a+2)) + ...), whose terms are positive. */
static void series(mpfr_t p, const mpfr_t a, const mpfr_t b, const mpfr_t x, const mpfr_t y) {
  mpfr_t d, s, t, k, r;
  mpfr_init2(d, PREC);
  mpfr_inits2(PREC, s, t, k, r, (mpfr_ptr)0);
  density(d, a, b, x, y);
  mpfr_div(d, d, a, MPFR_RNDN);
  mpfr_add(r, a, b, MPFR_RNDN); mpfr_add_ui(k, a, 1, MPFR_RNDN);
  mpfr_set_ui(s, 1, MPFR_RNDN); mpfr_set_ui(t, 1, MPFR_RNDN);
  for (;;) {
    double q = mpfr_get_d(x, MPFR_RNDN) * mpfr_get_d(r, MPFR_RNDN) / mpfr_get_d(k, MPFR_RNDN);
    if (q < 0.9 && mpfr_get_exp(t) < mpfr_get_exp(s) - 600) break;
    mpfr_mul(t, t, x, MPFR_RNDN); mpfr_mul(t, t, r, MPFR_RNDN); mpfr_div(t, t, k, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
    mpfr_add_ui(r, r, 1, MPFR_RNDN); mpfr_add_ui(k, k, 1, MPFR_RNDN);
  }
  mpfr_mul(p, d, s, MPFR_RNDN);
  mpfr_clears(d, s, t, k, r, (mpfr_ptr)0);
}

/* The integral from x away from the mode, for a large a + b: I (returns 1) or 1 - I (returns 0), by the tanh-sinh rule over 90 of
   the lengths in which the integrand falls, or up to 0 or 1; what lies beyond is below 2^-120 of it. */
static int integral(mpfr_t p, const mpfr_t a, const mpfr_t b, const mpfr_t x, const mpfr_t y) {
  enum { P = 440 };
  mpfr_t d, a1, b1, g, h, l, u, v, w, s, t, sum;
  mpfr_init2(d, PREC);
  mpfr_inits2(P + 160, a1, b1, g, h, l, s, t, (mpfr_ptr)0);
  mpfr_inits2(P, u, v, w, sum, (mpfr_ptr)0);
  density(d, a, b, x, y);
  mpfr_sub_ui(a1, a, 1, MPFR_RNDN); mpfr_sub_ui(b1, b, 1, MPFR_RNDN);
  /* the slope and the curvature of -log of the integrand */
  mpfr_div(g, a1, x, MPFR_RNDN); mpfr_div(t, b1, y, MPFR_RNDN); mpfr_sub(g, g, t, MPFR_RNDN);
  mpfr_div(t, t, y, MPFR_RNDN); mpfr_div(h, a1, x, MPFR_RNDN); mpfr_div(h, h, x, MPFR_RNDN); mpfr_add(h, h, t, MPFR_RNDN);
  int low = mpfr_sgn(g) > 0;
  mpfr_abs(g, g, MPFR_RNDN);
  mpfr_set(l, low ? x : y, MPFR_RNDN); mpfr_div_ui(l, l, 90, MPFR_RNDN);
  if (mpfr_sgn(g) > 0) { mpfr_ui_div(t, 1, g, MPFR_RNDN); if (mpfr_cmp(t, l) < 0) mpfr_set(l, t, MPFR_RNDN); }
  if (mpfr_sgn(h) > 0) { mpfr_rec_sqrt(t, h, MPFR_RNDN); if (mpfr_cmp(t, l) < 0) mpfr_set(l, t, MPFR_RNDN); }
  mpfr_mul_ui(l, l, 90, MPFR_RNDN);
  mpfr_set_ui(sum, 0, MPFR_RNDN);
  for (int i = -4 * 64; i <= 4 * 64; i++) {
    mpfr_set_d(u, i / 64.0, MPFR_RNDN);
    mpfr_sinh_cosh(v, w, u, MPFR_RNDN); /* node 1/(1 + exp(-pi sinh h)), weight pi/2 cosh h/(1 + cosh(pi sinh h)) h */
    mpfr_const_pi(u, MPFR_RNDN); mpfr_mul(v, v, u, MPFR_RNDN); mpfr_mul(w, w, u, MPFR_RNDN);
    mpfr_neg(s, v, MPFR_RNDN); mpfr_exp(s, s, MPFR_RNDN); mpfr_add_ui(s, s, 1, MPFR_RNDN); mpfr_ui_div(s, 1, s, MPFR_RNDN);
    mpfr_cosh(v, v, MPFR_RNDN); mpfr_add_ui(v, v, 1, MPFR_RNDN); mpfr_div(w, w, v, MPFR_RNDN); mpfr_div_2ui(w, w, 1, MPFR_RNDN);
    mpfr_mul(s, s, l, MPFR_RNDN);
    if (low) mpfr_neg(s, s, MPFR_RNDN);
    /* (1 + s/x)^(a-1) (1 - s/y)^(b-1) */
    mpfr_div(t, s, x, MPFR_RNDN); if (mpfr_cmp_si(t, -1) <= 0) continue;
    mpfr_log1p(t, t, MPFR_RNDN); mpfr_mul(g, t, a1, MPFR_RNDN);
    mpfr_div(t, s, y, MPFR_RNDN); mpfr_neg(t, t, MPFR_RNDN); if (mpfr_cmp_si(t, -1) <= 0) continue;
    mpfr_log1p(t, t, MPFR_RNDN); mpfr_mul(t, t, b1, MPFR_RNDN); mpfr_add(g, g, t, MPFR_RNDN);
    mpfr_exp(v, g, MPFR_RNDN); mpfr_mul(v, v, w, MPFR_RNDN); mpfr_add(sum, sum, v, MPFR_RNDN);
  }
  mpfr_div_2ui(sum, sum, 6, MPFR_RNDN);
  mpfr_mul(sum, sum, l, MPFR_RNDN); mpfr_div(sum, sum, x, MPFR_RNDN); mpfr_div(sum, sum, y, MPFR_RNDN);
  mpfr_mul(p, sum, d, MPFR_RNDN);
  mpfr_clears(d, a1, b1, g, h, l, u, v, w, s, t, sum, (mpfr_ptr)0);
  return low;
}

static double big = 20000; /* the integral from this x (a+b) on */

static void ref(mpfr_t v, const mpfr_t a, const mpfr_t b, const mpfr_t x) {
  mpfr_t p, y, r;
  mpfr_inits2(PREC, p, y, r, (mpfr_ptr)0);
  mpfr_ui_sub(y, 1, x, MPFR_RNDN);
  /* with the smaller of x and 1 - x: I_x(a, b) = 1 - I_y(b, a) */
  int sw = mpfr_cmp(x, y) > 0;
  mpfr_srcptr A = sw ? b : a, B = sw ? a : b, X = sw ? y : x, Y = sw ? x : y;
  mpfr_add(r, a, b, MPFR_RNDN); mpfr_mul(r, r, X, MPFR_RNDN);
  int is = mpfr_cmp_d(r, big) < 0 ? (series(p, A, B, X, Y), 1) : integral(p, A, B, X, Y);
  if (is == sw) mpfr_ui_sub(p, 1, p, MPFR_RNDN);
  mpfr_set(v, p, MPFR_RNDN);
  mpfr_clears(p, y, r, (mpfr_ptr)0);
}

static double unif(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
/* From lo to hi, every exponent alike. */
static float lu(double lo, double hi) { return (float)exp(log(lo) + unif() * (log(hi) - log(lo))); }

/* The two references against each other. */
static void self(void) {
  mpfr_t a, b, x, y, z;
  mpfr_inits2(400, a, b, x, y, z, (mpfr_ptr)0);
  for (int i = 0; i < 60; i++) {
    double A = lu(3000, 30000), B = lu(i & 1 ? 1.5 : 3000, 30000), m = A / (A + B), X = m + (unif() - 0.5) * 20 * sqrt(m * (1 - m) / (A + B));
    if (!(X > 0 && X < 1)) continue;
    mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(b, B, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
    big = 1e9; ref(y, a, b, x); big = 1; ref(z, a, b, x); big = 20000;
    mpfr_sub(z, z, y, MPFR_RNDN); mpfr_div(z, z, y, MPFR_RNDN);
    ext_n++;
    if (!(fabs(mpfr_get_d(z, MPFR_RNDN)) < 0x1p-90) && ext_nbad++ < 40) printf("BAD reference (%a, %a, %a): %g\n", A, B, X, mpfr_get_d(z, MPFR_RNDN));
  }
  mpfr_clears(a, b, x, y, z, (mpfr_ptr)0);
}

static double worst;
static void one(float A, float B, float X) {
  mpfr_t a, b, x, v, d;
  if (!(A > 0 && B > 0 && X > 0 && X < 1) || !isfinite(A) || !isfinite(B)) return;
  mpfr_inits2(64, a, b, x, (mpfr_ptr)0); mpfr_inits2(400, v, d, (mpfr_ptr)0);
  mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(b, B, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
  ref(v, a, b, x);
  volatile float p = A, q = B, r = X;
  EXT_MODES(volatile float y = mathri_betainc_regf_p0(p, q, r); fesetround(FE_TONEAREST);
    long bad = ext_nbad; ext_one("mathri_betainc_regf_p0", 32, 0, ext_m, A, B, y, v); if (ext_nbad > bad && ext_nbad < 40) printf("  at x = %a\n", X);
    if (ext_m == 0) { long e = mpfr_get_exp(v) - 24; if (e < -149) e = -149; mpfr_sub_d(d, v, y, MPFR_RNDN); mpfr_div_2si(d, d, e, MPFR_RNDN);
      double w = fabs(mpfr_get_d(d, MPFR_RNDA)); if (w > worst) worst = w; })
  mpfr_clears(a, b, x, v, d, (mpfr_ptr)0);
}

/* a and b log-uniform; x uniform, log-uniform towards 0 or 1, around the mean, at the steps between the regions, and up to
   the end of the series for a parameter below 1. */
static void box(double la, double ha, double lb, double hb, long n) {
  for (long i = 0; i < n; i++) {
    float a = lu(la, ha), b = lu(lb, hb), x;
    double r = (double)a + b, m = a / r, s = sqrt(m * (b / r) / (r + 1));
    switch (i % 7) {
      case 0: x = (float)unif(); break;
      case 1: x = lu(0x1p-149, 1); break;
      case 2: x = (float)(1 - (double)lu(0x1p-24, 1)); break;
      case 3: x = (float)(m + (unif() - 0.5) * 8 * s); break;
      case 4: x = (float)(m + (unif() - 0.5) * 28 * s); break;
      case 5: { /* z (a + b + 2) = 3, z = x or 1 - x by the smaller of a and b */
        double e = 3 / (r + 2 < 6 ? 6 : r + 2), z = e * (i & 1 ? 1 - 0x1p-20 * (double)(ext_next() % 4096) / 64 : 2 * unif());
        x = (float)(a < b ? z : 1 - z); break; }
      default: { /* 3 |d| = b x + a (1 - x): x = 2a/(2a + b) or a/(a + 2b), and x = (m+1)/(a+b+2) */
        double c = i % 3 == 0 ? 2.0 * a / (2.0 * a + b) : i % 3 == 1 ? a / (a + 2.0 * b) : a < b ? (a + 1.0) / (r + 2) : 1 - (b + 1.0) / (r + 2);
        x = (float)(c * (1 + (double)((long)(ext_next() % 9) - 4) * 0x1p-24)); }
    }
    one(a, b, x);
  }
}

#define SAME3L(L, l1, h1, l2, h2, l3, h3, n) do { \
    for (long i = 0; i < (n); i += L) { \
      mathri_f32x##L a, b, x, y; volatile float w[L], p[L], q[L], r[L]; \
      for (int k = 0; k < L; k++) { \
        a[k] = p[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), l1, h1); \
        b[k] = q[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), l2, h2); \
        x[k] = r[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), l3, h3); } \
      EXT_MODES(y = mathri_betainc_regf_p0_x##L(a, b, x); for (int k = 0; k < L; k++) w[k] = mathri_betainc_regf_p0(p[k], q[k], r[k]); \
        fesetround(FE_TONEAREST); for (int k = 0; k < L; k++) ext_same("mathri_betainc_regf_p0", L, ext_m, p[k], r[k], y[k], w[k])) \
    } \
  } while (0)
#define SAME3(l1, h1, l2, h2, l3, h3, n) SAME3L(4, l1, h1, l2, h2, l3, h3, n); SAME3L(8, l1, h1, l2, h2, l3, h3, n); SAME3L(16, l1, h1, l2, h2, l3, h3, n)

static void ends(void) {
  const float inf = INFINITY, top = 0x1.fffffep127f, sub = 0x1p-149f, xs[] = {0.0f, -0.0f, sub, 0.25f, 0x1.fffffep-1f, 1.0f};
#define E(a, b, x, w) EXT_BITS(mathri_betainc_regf_p0(a, b, x), w)
  for (int i = 0; i < 6; i++) {
    float x = xs[i], in = x == 0 ? 0.0f : 1.0f, hi = x == 1 ? 1.0f : 0.0f;
    E(0.0f, 1.0f, x, in); E(-0.0f, sub, x, in); E(0.0f, inf, x, in); E(2.0f, inf, x, in); E(top, inf, x, in);
    E(1.0f, 0.0f, x, hi); E(sub, -0.0f, x, hi); E(inf, 0.0f, x, hi); E(inf, 2.0f, x, hi); E(inf, top, x, hi);
    E(0.0f, 0.0f, x, NAN); E(-0.0f, 0.0f, x, NAN); E(inf, inf, x, NAN);
    E(-sub, 1.0f, x, NAN); E(1.0f, -sub, x, NAN); E(-inf, 1.0f, x, NAN); E(1.0f, -inf, x, NAN); E(NAN, 1.0f, x, NAN); E(1.0f, NAN, x, NAN);
    E(0.0f, NAN, x, NAN); E(NAN, inf, x, NAN);
    if (x == 0 || x == 1) { E(2.0f, 3.0f, x, x == 1 ? 1.0f : 0.0f); E(sub, top, x, x == 1 ? 1.0f : 0.0f); E(top, sub, x, x == 1 ? 1.0f : 0.0f); }
  }
  E(1.0f, 1.0f, -sub, NAN); E(1.0f, 1.0f, 0x1.000002p0f, NAN); E(1.0f, 1.0f, inf, NAN); E(1.0f, 1.0f, -inf, NAN); E(1.0f, 1.0f, NAN, NAN);
  E(0.0f, 1.0f, -1.0f, NAN); E(0.0f, 1.0f, 2.0f, NAN); E(inf, 1.0f, NAN, NAN);
}

int main(void) {
  const double top = 0x1.fffffep127, sub = 0x1p-149;
  self();
  ends();
  box(0.01, 10, 0.01, 10, 12000);
  box(0.5, 100, 0.5, 100, 12000);
  box(6, 1000, 6, 1000, 12000);
  box(6, 10, 6, 10, 4000);
  box(1e-6, 1, 1e-6, 1, 6000);
  box(1e-6, 1, 1, 1000, 6000);
  box(1, 1000, 1e-6, 1, 6000);
  box(0.5, 9, 8, 1e6, 6000);
  box(8, 1e6, 0.5, 9, 6000);
  box(100, 1e8, 100, 1e8, 4000);
  box(1e6, top, 1e6, top, 1500);
  box(sub, 8, 8, top, 3000);
  box(8, top, sub, 8, 3000);
  box(sub, top, sub, top, 6000);
  box(1e-12, 1, 10, 1e8, 14000);
  box(10, 1e8, 1e-12, 1, 14000);
  box(1e-3, 1, 1, 100, 14000);
  box(1, 100, 1e-3, 1, 14000);
  printf("worst error to nearest: %.4f ulp\n", worst);
  EXT3(32, mathri_betainc_regf_p1, ref, 1, 0.01, 90, 0.01, 90, 0x1p-20, 0.999, 1000);
  SAME3(-top, top, -top, top, -2, 2, 60000);
  SAME3(sub, top, sub, top, sub, 0x1.fffffep-1, 60000);
  SAME3(0.01, 100, 0.01, 100, 0.001, 0.999, 60000);
  SAME3(6, 1000, 6, 1000, 0.001, 0.999, 60000);
  return ext_done();
}
