/* betainc_reg_invf and betaincc_reg_invf, the x with I_x(a, b) = p or 1 - I_x(a, b) = p, against MPFR (tests/ext_betainc_reg_ref.h): I at the
   two ends of the interval that a result within an ulp leaves for the root must have p between them. */
#include "ext_betainc_reg_ref.h"

/* From lo to hi, every exponent alike. */
static float lu(double lo, double hi) { return (float)exp(log(lo) + unif() * (log(hi) - log(lo))); }

static mpfr_t A_, B_, X_, V_, P_;
/* The sign of I_x(a, b) - p, or with c of p - (1 - I_x(a, b)). */
static int side(int c, float a, float b, double x, float p) {
  if (x <= 0) return -1;
  if (x >= 1) return 1;
  mpfr_set_d(A_, a, MPFR_RNDN); mpfr_set_d(B_, b, MPFR_RNDN); mpfr_set_d(X_, x, MPFR_RNDN);
  bi_ref(V_, A_, B_, X_);
  if (c) mpfr_ui_sub(V_, 1, V_, MPFR_RNDN);
  int s = mpfr_cmp_d(V_, p);
  return c ? -s : s;
}
/* Whether the root is within e ulp of y; the ulp is that of the root, half as large below a power of two. */
static int within(int c, float a, float b, float p, float y, double e) {
  if (!(y >= 0 && y <= 1)) return 0;
  int k; float m = frexpf(y, &k);
  double u = y < 0x1p-126f ? 0x1p-149 : ldexp(1, k - 24), l = m == 0.5f && y > 0x1p-126f ? u / 2 : u;
  return side(c, a, b, y - e * l, p) <= 0 && side(c, a, b, y + e * u, p) >= 0;
}

static long n505;
static void one(float a, float b, float p) {
  if (!(a > 0 && b > 0 && p > 0 && p < 1) || !isfinite(a) || !isfinite(b)) return;
  volatile float A = a, B = b, P = p;
  for (int c = 0; c < 2; c++) {
    float last = -1;
    EXT_MODES(volatile float y = c ? mathri_betaincc_reg_invf_p0(A, B, P) : mathri_betainc_reg_invf_p0(A, B, P); fesetround(FE_TONEAREST);
      ext_n++;
      if (y != last) {
        if (!within(c, a, b, p, y, 1) && ext_nbad++ < 40) printf("BAD betainc%s_reg_invf_p0 %s: (%a, %a, %a) gives %a\n", c ? "c" : "", ext_mname[ext_m], a, b, p, y);
        if (ext_m == 0 && !within(c, a, b, p, y, 0.505)) n505++;
        last = y; })
  }
}

/* a and b log-uniform; p uniform, log-uniform towards 0 or 1, near the mean's, and moderate. */
static void box(double la, double ha, double lb, double hb, long n) {
  for (long i = 0; i < n; i++) {
    float a = lu(la, ha), b = lu(lb, hb), p;
    if (i % 6 == 1) { double t = a * exp2(unif() * 4 - 2); if (t >= lb && t <= hb) b = (float)t; }
    switch (ext_next() % 5) {
      case 0: p = lu(0x1p-149, 1); break;
      case 1: p = (float)unif(); break;
      case 2: p = (float)(1 - (double)lu(0x1p-24, 1)); break;
      case 3: p = (float)((double)b / ((double)a + b) * (1 + (unif() - 0.5) * exp2(-unif() * 20))); break;
      default: p = lu(0x1p-10, 1);
    }
    one(a, b, p);
  }
}

/* I_x(a, b) of a binary32 x, rounded: a root near the start's grid; and x near 1/2. */
static void back(double lo, double hi, long n) {
  for (long i = 0; i < n; i++) {
    float a = lu(lo, hi), b = lu(lo, hi), x = i & 1 ? (float)unif() : ext_f32(0x3f000000u + (uint32_t)(ext_next() % 9) - 4);
    if (!(x > 0)) continue;
    mpfr_set_d(A_, a, MPFR_RNDN); mpfr_set_d(B_, b, MPFR_RNDN); mpfr_set_d(X_, x, MPFR_RNDN);
    bi_ref(V_, A_, B_, X_);
    one(a, b, mpfr_get_flt(V_, MPFR_RNDN));
  }
}

#define SAME3L(L, fn, l1, h1, l2, h2, l3, h3, n) do { \
    for (long i = 0; i < (n); i += L) { \
      mathri_f32x##L a, b, x, y; volatile float w[L], p[L], q[L], r[L]; \
      for (int k = 0; k < L; k++) { \
        a[k] = p[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), l1, h1); \
        b[k] = q[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), l2, h2); \
        x[k] = r[k] = (float)ext_input(32, 2 + (long)(ext_next() >> 2), l3, h3); } \
      EXT_MODES(y = fn##_x##L(a, b, x); for (int k = 0; k < L; k++) w[k] = fn(p[k], q[k], r[k]); \
        fesetround(FE_TONEAREST); for (int k = 0; k < L; k++) ext_same(#fn, L, ext_m, p[k], r[k], y[k], w[k])) \
    } \
  } while (0)
#define SAME3F(fn, l1, h1, l2, h2, l3, h3, n) SAME3L(4, fn, l1, h1, l2, h2, l3, h3, n); SAME3L(8, fn, l1, h1, l2, h2, l3, h3, n); SAME3L(16, fn, l1, h1, l2, h2, l3, h3, n)
#define SAME3(l1, h1, l2, h2, l3, h3, n) \
  SAME3F(mathri_betainc_reg_invf_p0, l1, h1, l2, h2, l3, h3, n); SAME3F(mathri_betaincc_reg_invf_p0, l1, h1, l2, h2, l3, h3, n)

static void ends(void) {
  const float inf = INFINITY, top = 0x1.fffffep127f, sub = 0x1p-149f, ok[] = {sub, 0.75f, 20.0f, top}, no[] = {0.0f, -0.0f, -sub, -2.0f, inf, -inf, NAN};
#define E(a, b, p, x, y) do { EXT_BITS(mathri_betainc_reg_invf_p0(a, b, p), x); EXT_BITS(mathri_betaincc_reg_invf_p0(a, b, p), y); } while (0)
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    E(ok[i], ok[j], 0.0f, 0.0f, 1.0f); E(ok[i], ok[j], -0.0f, 0.0f, 1.0f); E(ok[i], ok[j], 1.0f, 1.0f, 0.0f);
    E(ok[i], ok[j], 0x1.000002p0f, NAN, NAN); E(ok[i], ok[j], -sub, NAN, NAN); E(ok[i], ok[j], inf, NAN, NAN); E(ok[i], ok[j], -inf, NAN, NAN);
    E(ok[i], ok[j], NAN, NAN, NAN);
  }
  for (int i = 0; i < 7; i++) for (int j = 0; j < 4; j++) for (int k = 0; k < 3; k++) {
    E(no[i], ok[j], k * 0.5f, NAN, NAN); E(ok[j], no[i], k * 0.5f, NAN, NAN); E(no[i], no[j], k * 0.5f, NAN, NAN);
  }
}

#ifndef SCALE
#define SCALE 1
#endif
int main(void) {
  const double top = 0x1.fffffep127, sub = 0x1p-149;
  mpfr_inits2(64, A_, B_, X_, (mpfr_ptr)0); mpfr_inits2(400, V_, P_, (mpfr_ptr)0);
  bi_self(10);
  ends();
  box(0.01, 10, 0.01, 10, 4000 * SCALE);
  box(0.5, 100, 0.5, 100, 4000 * SCALE);
  box(6, 10, 6, 10, 2000 * SCALE);
  box(6, 1000, 6, 1000, 3000 * SCALE);
  box(1.5, 2.5, 0.1, 100, 2000 * SCALE);
  box(1e-6, 1, 1e-6, 1, 2000 * SCALE);
  box(1e-6, 2, 1, 1000, 3000 * SCALE);
  box(1, 1000, 1e-6, 2, 3000 * SCALE);
  box(0.5, 9, 8, 1e6, 3000 * SCALE);
  box(8, 1e6, 0.5, 9, 3000 * SCALE);
  box(100, 1e8, 100, 1e8, 1000 * SCALE);
  box(1e6, top, 1e6, top, 500 * SCALE);
  box(sub, 8, 8, top, 1500 * SCALE);
  box(8, top, sub, 8, 1500 * SCALE);
  box(sub, top, sub, top, 3000 * SCALE);
  back(0.1, 1000, 2000 * SCALE);
  back(1e-3, 1e5, 2000 * SCALE);
  printf("to nearest: %ld roots farther than .505 ulp\n", n505);
  SAME3(-top, top, -top, top, -2, 2, 20000);
  SAME3(sub, top, sub, top, sub, 0x1.fffffep-1, 20000);
  SAME3(0.01, 100, 0.01, 100, 0.001, 0.999, 20000);
  SAME3(6, 1000, 6, 1000, 0.001, 0.999, 20000);
  return ext_done();
}
