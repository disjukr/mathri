/* betainc_regf(a, b, x) = I_x(a, b) = (integral of t^(a-1) (1-t)^(b-1) from 0 to x)/B(a, b), against MPFR (tests/ext_betainc_reg_ref.h). */
#include "ext_betainc_reg_ref.h"

/* From lo to hi, every exponent alike. */
static float lu(double lo, double hi) { return (float)exp(log(lo) + unif() * (log(hi) - log(lo))); }

static double worst;
static void one(float A, float B, float X) {
  mpfr_t a, b, x, v, d;
  if (!(A > 0 && B > 0 && X > 0 && X < 1) || !isfinite(A) || !isfinite(B)) return;
  mpfr_inits2(64, a, b, x, (mpfr_ptr)0); mpfr_inits2(400, v, d, (mpfr_ptr)0);
  mpfr_set_d(a, A, MPFR_RNDN); mpfr_set_d(b, B, MPFR_RNDN); mpfr_set_d(x, X, MPFR_RNDN);
  bi_ref(v, a, b, x);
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
  bi_self(60);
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
  EXT3(32, mathri_betainc_regf_p1, bi_ref, 1, 0.01, 90, 0.01, 90, 0x1p-20, 0.999, 1000);
  SAME3(-top, top, -top, top, -2, 2, 60000);
  SAME3(sub, top, sub, top, sub, 0x1.fffffep-1, 60000);
  SAME3(0.01, 100, 0.01, 100, 0.001, 0.999, 60000);
  SAME3(6, 1000, 6, 1000, 0.001, 0.999, 60000);
  return ext_done();
}
