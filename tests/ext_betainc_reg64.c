/* betainc_reg(a, b, x) = I_x(a, b) = (integral of t^(a-1) (1-t)^(b-1) from 0 to x)/B(a, b), against MPFR
 * (tests/ext_betainc_reg_ref.h). The points aim at every path of the program (docs/betainc_reg.md) and at both sides of every
 * step between two paths. */
#include "ext_betainc_reg_ref.h"

#define TOP 0x1.fffffffffffffp1023
#define SUB 0x1p-1074

static double worst;
static mpfr_t ca, cb, cx, cv, cd;
static void one(double A, double B, double X) {
  if (!(A > 0 && B > 0 && X > 0 && X < 1) || !isfinite(A) || !isfinite(B)) return;
  mpfr_set_d(ca, A, MPFR_RNDN); mpfr_set_d(cb, B, MPFR_RNDN); mpfr_set_d(cx, X, MPFR_RNDN);
  bi_ref(cv, ca, cb, cx);
  volatile double p = A, q = B, r = X;
  EXT_MODES(volatile double y = mathri_betainc_reg_p3(p, q, r); fesetround(FE_TONEAREST);
    long bad = ext_nbad; ext_one("mathri_betainc_reg_p3", 64, 3, ext_m, A, B, y, cv);
    if (!(y >= 0 && y <= 1) && ext_nbad++ < 40) printf("BAD mathri_betainc_reg_p3 %s: (%a, %a) gives %a\n", ext_mname[ext_m], A, B, y);
    if (ext_nbad > bad && ext_nbad < 40) printf("  at x = %a\n", X);
    if (ext_m == 0) { long e = mpfr_get_exp(cv) - 53; if (mpfr_zero_p(cv) || e < -1074) e = -1074;
      mpfr_sub_d(cd, cv, y, MPFR_RNDN); mpfr_div_2si(cd, cd, e, MPFR_RNDN);
      double w = fabs(mpfr_get_d(cd, MPFR_RNDA)); if (w > worst) worst = w; })
}
static void both(double a, double b, double x) { one(a, b, x); one(b, a, 1 - x); }
/* t and some of its neighbours, now and then farther ones. */
static double near(double t) {
  long k = (long)(ext_next() % 9) - 4;
  return t * (1 + (double)k * (ext_next() % 4 ? 0x1p-52 : 0x1p-20));
}
static double pick(const double *t, int n) { return t[ext_next() % (unsigned)n]; }
#define PICK(t) pick(t, sizeof(t) / sizeof *(t))

/* a and b log-uniform; x uniform, log-uniform towards 0 or 1, and around the mean. */
static void box(double la, double ha, double lb, double hb, long n) {
  for (long i = 0; i < n; i++) {
    double a = lud(la, ha), b = lud(lb, hb), m = 1 / (1 + b / a), s = sqrt(m * (1 - m)) / sqrt(a + b + 1), x;
    if (!(a + b < INFINITY)) s = 0x1p-512 * sqrt(m * (1 - m));
    switch (i % 6) {
      case 0: x = unif(); break;
      case 1: x = lud(SUB, 1); break;
      case 2: x = 1 - lud(0x1p-53, 1); break;
      case 3: x = m * lud(0x1p-6, 8); break;
      case 4: x = m + (unif() - 0.5) * 8 * s; break;
      default: x = m + (unif() - 0.5) * 60 * s;
    }
    one(a, b, x);
  }
}

/* One parameter B below 8, and A the other one, 8 more if that is below 8 too: the paths go by R = 2 l y/(1+x), l = A + (B-1)/2, and,
 * with B - m in (0, 1] in place of B, by R_b. */
static void low(double A, double B, long n) {
  static const double steps[] = {0.5, 0.5, 6.95, 6.95, 1500};
  for (long i = 0; i < n; i++) {
    double a = A < 8 ? A + 8 : A, R, b = B;
    switch (i % 4) {
      case 0: R = near(PICK(steps)); break;
      case 1: R = near(B > 0.5 ? B : 0.5); break;
      case 2: R = lud(0.4, 1600); break;
      default: R = 7 * unif();
    }
    if (R > 2 && R < 7.5) b = B - (ceil(B) - 1);
    double y = 2 * R / (2 * a + b - 1 + R);
    if (y < 1) both(A, B, 1 - y);
    if (y < 1) one(B, A, y);
  }
}

/* Both at least 8: the mean, w = d/(b x + a y) at the step to the fraction, 2 w^2 = 13.9 (1/a + 1/b), and the tails. */
static void high(double a, double b, long n) {
  double c = 1 / a + 1 / b;
  for (long i = 0; i < n; i++) {
    double w;
    switch (i % 5) {
      case 0: w = (double)((long)(ext_next() % 65) - 32) * 0x1p-53; break;
      case 1: w = near(-0.149); break;
      case 2: w = near(-sqrt(13.9 * c / 2)); break;
      case 3: w = -unif() * sqrt(c) * 8; break;
      default: w = -unif() * sqrt(c) * 60;
    }
    if (!(w > -1)) continue;
    double x = 1 / (1 + b / a * ((1 - w) / (1 + w)));
    both(a, b, x);
    both(b, a, 1 / (1 + a / b * ((1 - w) / (1 + w))));
  }
}

#define SAME3L(L, l1, h1, l2, h2, l3, h3, n) do { \
    for (long i = 0; i < (n); i += L) { \
      mathri_f64x##L a, b, x, y; volatile double w[L], p[L], q[L], r[L]; \
      for (int k = 0; k < L; k++) { \
        a[k] = p[k] = ext_input(64, 2 + (long)(ext_next() >> 2), l1, h1); \
        b[k] = q[k] = ext_input(64, 2 + (long)(ext_next() >> 2), l2, h2); \
        x[k] = r[k] = ext_input(64, 2 + (long)(ext_next() >> 2), l3, h3); } \
      EXT_MODES(y = mathri_betainc_reg_p3_x##L(a, b, x); for (int k = 0; k < L; k++) w[k] = mathri_betainc_reg_p3(p[k], q[k], r[k]); \
        fesetround(FE_TONEAREST); for (int k = 0; k < L; k++) ext_same("mathri_betainc_reg_p3", L, ext_m, p[k], r[k], y[k], w[k])) \
    } \
  } while (0)
#define SAME3(l1, h1, l2, h2, l3, h3, n) SAME3L(2, l1, h1, l2, h2, l3, h3, n); SAME3L(4, l1, h1, l2, h2, l3, h3, n); SAME3L(8, l1, h1, l2, h2, l3, h3, n)

static void ends(void) {
  const double inf = INFINITY, xs[] = {0.0, -0.0, SUB, 0.25, 0x1.fffffffffffffp-1, 1.0};
#define E(a, b, x, w) EXT_BITS(mathri_betainc_reg_p3(a, b, x), w)
  for (int i = 0; i < 6; i++) {
    double x = xs[i], in = x == 0 ? 0.0 : 1.0, hi = x == 1 ? 1.0 : 0.0;
    E(0.0, 1.0, x, in); E(-0.0, SUB, x, in); E(0.0, inf, x, in); E(2.0, inf, x, in); E(TOP, inf, x, in); E(SUB, inf, x, in);
    E(1.0, 0.0, x, hi); E(SUB, -0.0, x, hi); E(inf, 0.0, x, hi); E(inf, 2.0, x, hi); E(inf, TOP, x, hi); E(inf, SUB, x, hi);
    E(0.0, 0.0, x, NAN); E(-0.0, 0.0, x, NAN); E(inf, inf, x, NAN);
    E(-SUB, 1.0, x, NAN); E(1.0, -SUB, x, NAN); E(-inf, 1.0, x, NAN); E(1.0, -inf, x, NAN); E(NAN, 1.0, x, NAN); E(1.0, NAN, x, NAN);
    E(0.0, NAN, x, NAN); E(NAN, inf, x, NAN);
    if (x == 0 || x == 1) { E(2.0, 3.0, x, hi); E(SUB, TOP, x, hi); E(TOP, SUB, x, hi); E(SUB, SUB, x, hi); E(TOP, TOP, x, hi); }
  }
  E(1.0, 1.0, -SUB, NAN); E(1.0, 1.0, 0x1.0000000000001p0, NAN); E(1.0, 1.0, inf, NAN); E(1.0, 1.0, -inf, NAN); E(1.0, 1.0, NAN, NAN);
  E(0.0, 1.0, -1.0, NAN); E(0.0, 1.0, 2.0, NAN); E(inf, 1.0, NAN, NAN);
}

int main(void) {
  mpfr_inits2(64, ca, cb, cx, (mpfr_ptr)0); mpfr_inits2(400, cv, cd, (mpfr_ptr)0);
  bi_self(90);
  ends();
  /* next to and on both sides of the parameters where the program changes its way */
  static const double sm[] = {SUB, 0x1p-1022, 0x1p-900, 0x1p-740, 0x1p-370, 1e-30, 1e-5, 0.25, 0.5, 1, 1.5, 2, 3, 4, 5, 6, 7, 7.5, 8};
  static const double lg[] = {8, 9, 15.9, 31, 32, 33, 100, 1e3, 1e6, 0x1p40, 0x1p280, 0x1p400, 0x1p600, 0x1p900, 0x1p1023, TOP};
  for (int i = 0; i < 1200; i++) {
    double B = i % 3 ? PICK(sm) : lud(1e-3, 8), A = i % 4 == 0 ? PICK(sm) : i % 4 == 1 ? lud(1e-3, 8) : i % 4 == 2 ? PICK(lg) : lud(8, 1e6);
    if (ext_next() % 3 == 0) B = near(B);
    if (ext_next() % 3 == 0) A = near(A);
    low(A, fmin(B, 0x1.fffffffffffffp2), 8);
    A = i % 3 ? near(PICK(lg)) : lud(8, 1e5); B = i % 5 ? near(PICK(lg)) : A * lud(1, 100);
    if (A >= 8 && B >= 8) high(A, B, 10);
  }
  /* tiny parameters at every x, tiny x */
  for (int i = 0; i < 3000; i++) {
    double a = i % 2 ? near(PICK(sm)) : lud(SUB, 1), b = i % 3 ? near(PICK(sm)) : lud(SUB, 1);
    both(a, b, i % 5 ? unif() : lud(SUB, 1));
  }
  box(SUB, 8, 8, TOP, 2000);
  box(8, TOP, SUB, 8, 2000);
  box(SUB, TOP, SUB, TOP, 2000);
  box(1e-3, 1e3, 1e-3, 1e3, 12000);
  box(1e-3, 1e6, 1e-3, 1e6, 6000);
  box(6, 50, 6, 50, 6000);
  /* subnormal results */
  for (int i = 0; i < 4000; i++) {
    double b = lud(1e-3, 1e3), a = lud(0.5, 1e4), x = exp2((-1070 + 60 * unif()) / a);
    both(a, b, i % 2 ? x : x * a / (a + b));
  }
  printf("worst error to nearest: %.4f ulp\n", worst);
  SAME3(-TOP, TOP, -TOP, TOP, -2, 2, 20000);
  SAME3(SUB, TOP, SUB, TOP, SUB, 0x1.fffffffffffffp-1, 20000);
  SAME3(0.01, 100, 0.01, 100, 0.001, 0.999, 40000);
  SAME3(6, 1000, 6, 1000, 0.001, 0.999, 40000);
  mpfr_clears(ca, cb, cx, cv, cd, (mpfr_ptr)0);
  return ext_done();
}
