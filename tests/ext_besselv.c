/* ivf_p0k(v, x) and kvf_p0k(v, x), the order a float, against MPFR (tests/ext.h). The references are integrals along paths through the
 * saddle point s = asinh(a/x) (DLMF 10.32.9 and 10.32.12), a = |v|, r = sqrt(x^2 + a^2),
 *   K_a(x) = e^(a s - r)/2 (integral over the reals of exp(-r (cosh u - 1) - a (sinh u - u)) du),
 *   I_a(x) = e^(r - a s)/(2 pi i) (integral of exp(r (cosh w - 1) + a (sinh w - w)) dw), w = sqrt(1 + p^2) - 1 + i pi tanh p,
 * by the trapezoidal rule, which takes about as many points for every order; for v < 0, I_v = I_a + 2/pi sin(pi a) K_a. `self`
 * compares them through the Wronskian and with the power series.
 *
 * The promise proved is an error of at most ulp(f) + 2^-24 |x df/dx|, less than the 2^N (1 + K) ulp of the header, whose K has the
 * order's term too. */
#include "ext.h"
#include <math.h>

enum { FAR, SMALL, NEG, ZERO, NW };
static double worst[2][NW]; /* of I and K, by the part of the program: the errors over their bound */
static int wk;
static mpfr_t D;            /* |x f'(x)| of the reference */
static void one(const char *name, int m, double n, double x, double y, const mpfr_t v) {
  ext_n++;
  double want = mpfr_get_flt(v, MPFR_RNDN), err = 0;
  int ok;
  if (isnan(y)) ok = 0;
  else {
    mpfr_t d, u;
    mpfr_inits2(320, d, u, (mpfr_ptr)0);
    long e = mpfr_zero_p(v) ? -149 : (long)mpfr_get_exp(v) - 24;
    mpfr_set_ui_2exp(u, 1, e < -149 ? -149 : e, MPFR_RNDN);
    mpfr_mul_2si(d, D, -24, MPFR_RNDN); mpfr_add(u, u, d, MPFR_RNDN);
    if (isinf(y)) { (y < 0 ? mpfr_neg : mpfr_set)(d, v, MPFR_RNDN); mpfr_add(d, d, u, MPFR_RNDN); ok = mpfr_cmp_d(d, 0x1.fffffep127) > 0; }
    else {
      mpfr_sub_d(d, v, y, MPFR_RNDN); mpfr_div(d, d, u, MPFR_RNDN);
      err = fabs(mpfr_get_d(d, MPFR_RNDA)); ok = err <= 1;
      double *w = &worst[name[7] == 'k'][wk];
      if (err > *w) *w = err;
    }
    mpfr_clears(d, u, (mpfr_ptr)0);
  }
  if (!ok && ext_nbad++ < 40) printf("BAD %s %s: (%.9g, %a) gives %a, want %a (%.4g of the bound)\n", name, ext_mname[m], n, x, y, want, err);
}

/* f and x f' of I_a or K_a, a >= 0, x > 0 */
static void bessel(mpfr_t f, mpfr_t d, int K, const mpfr_t a, const mpfr_t x) {
  mpfr_t r, s, E, h, p, u, y, du, dy, sh, ch, sn, cs, er, ei, t, S, T, pi;
  mpfr_init2(r, 64); mpfr_hypot(r, a, x, MPFR_RNDU);
  /* r cosh u + a sinh u cancels down to x cosh(s + u): twice the bits of r/x more */
  long P = 200 + (mpfr_get_exp(r) > 0 ? mpfr_get_exp(r) : 0) + 2 * (mpfr_get_exp(r) - mpfr_get_exp(x));
  double R = mpfr_get_d(r, MPFR_RNDU), H = fmin(1 / 24., 1 / (8 * sqrt(R)));
  mpfr_set_prec(r, P);
  mpfr_inits2(P, s, E, h, p, u, y, du, dy, sh, ch, sn, cs, er, ei, t, S, T, pi, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN); mpfr_set_ui(S, 0, MPFR_RNDN); mpfr_set_ui(T, 0, MPFR_RNDN);
  mpfr_hypot(r, a, x, MPFR_RNDN);
  mpfr_div(s, a, x, MPFR_RNDN); mpfr_asinh(s, s, MPFR_RNDN); mpfr_mul(s, s, a, MPFR_RNDN); mpfr_sub(E, r, s, MPFR_RNDN);
  if (K) mpfr_neg(E, E, MPFR_RNDN);
  /* far beyond the range of binary32 any exponent will do */
  if (mpfr_cmp_si(E, 1000000) > 0) mpfr_set_si(E, 1000000, MPFR_RNDN);
  if (mpfr_cmp_si(E, -1000000) < 0) mpfr_set_si(E, -1000000, MPFR_RNDN);
  for (int side = K ? -1 : 1; side <= 1; side += 2) for (long i = side > 0 ? 0 : 1; i < 200000; i++) {
    mpfr_set_d(p, H, MPFR_RNDN); mpfr_mul_si(p, p, side * i, MPFR_RNDN);
    if (K) {
      mpfr_sinh_cosh(sh, ch, p, MPFR_RNDN);
      mpfr_sub_ui(er, ch, 1, MPFR_RNDN); mpfr_mul(er, er, r, MPFR_RNDN);
      mpfr_sub(t, sh, p, MPFR_RNDN); mpfr_mul(t, t, a, MPFR_RNDN); mpfr_add(er, er, t, MPFR_RNDN); mpfr_neg(er, er, MPFR_RNDN);
      if (mpfr_cmp_si(er, -130) < 0) break;
      mpfr_exp(er, er, MPFR_RNDN); mpfr_add(S, S, er, MPFR_RNDN);
      mpfr_mul(ch, ch, r, MPFR_RNDN); mpfr_mul(sh, sh, a, MPFR_RNDN); mpfr_add(ch, ch, sh, MPFR_RNDN);
      mpfr_mul(er, er, ch, MPFR_RNDN); mpfr_sub(T, T, er, MPFR_RNDN);
    } else {
      mpfr_sqr(u, p, MPFR_RNDN); mpfr_add_ui(u, u, 1, MPFR_RNDN); mpfr_sqrt(u, u, MPFR_RNDN); mpfr_div(du, p, u, MPFR_RNDN); mpfr_sub_ui(u, u, 1, MPFR_RNDN);
      mpfr_tanh(y, p, MPFR_RNDN); mpfr_sqr(dy, y, MPFR_RNDN); mpfr_ui_sub(dy, 1, dy, MPFR_RNDN); mpfr_mul(y, y, pi, MPFR_RNDN); mpfr_mul(dy, dy, pi, MPFR_RNDN);
      mpfr_sinh_cosh(sh, ch, u, MPFR_RNDN); mpfr_sin_cos(sn, cs, y, MPFR_RNDN);
      /* cosh w = ch cs + i sh sn, sinh w = sh cs + i ch sn; t = x cosh(s + w) = r cosh w + a sinh w */
      mpfr_t tr, ti; mpfr_inits2(P, tr, ti, (mpfr_ptr)0);
      mpfr_mul(tr, r, ch, MPFR_RNDN); mpfr_mul(t, a, sh, MPFR_RNDN); mpfr_add(tr, tr, t, MPFR_RNDN); mpfr_mul(tr, tr, cs, MPFR_RNDN);
      mpfr_mul(ti, r, sh, MPFR_RNDN); mpfr_mul(t, a, ch, MPFR_RNDN); mpfr_add(ti, ti, t, MPFR_RNDN); mpfr_mul(ti, ti, sn, MPFR_RNDN);
      mpfr_sub(er, tr, r, MPFR_RNDN); mpfr_mul(t, a, u, MPFR_RNDN); mpfr_sub(er, er, t, MPFR_RNDN);
      mpfr_mul(t, a, y, MPFR_RNDN); mpfr_sub(ei, ti, t, MPFR_RNDN);
      if (mpfr_cmp_si(er, -130) < 0) { mpfr_clears(tr, ti, (mpfr_ptr)0); break; }
      /* the imaginary part of e^(er + i ei) (du + i dy), by symmetry twice that of p > 0 */
      mpfr_exp(er, er, MPFR_RNDN); mpfr_sin_cos(sn, cs, ei, MPFR_RNDN); mpfr_mul(sn, sn, er, MPFR_RNDN); mpfr_mul(cs, cs, er, MPFR_RNDN);
      mpfr_mul(ch, cs, du, MPFR_RNDN); mpfr_mul(t, sn, dy, MPFR_RNDN); mpfr_sub(ch, ch, t, MPFR_RNDN);
      mpfr_mul(sh, cs, dy, MPFR_RNDN); mpfr_mul(t, sn, du, MPFR_RNDN); mpfr_add(sh, sh, t, MPFR_RNDN);
      mpfr_mul(tr, tr, sh, MPFR_RNDN); mpfr_mul(ti, ti, ch, MPFR_RNDN); mpfr_add(tr, tr, ti, MPFR_RNDN);
      if (i == 0) { mpfr_div_2ui(sh, sh, 1, MPFR_RNDN); mpfr_div_2ui(tr, tr, 1, MPFR_RNDN); }
      mpfr_add(S, S, sh, MPFR_RNDN); mpfr_add(T, T, tr, MPFR_RNDN);
      mpfr_clears(tr, ti, (mpfr_ptr)0);
    }
  }
  mpfr_exp(E, E, MPFR_RNDN); mpfr_mul_d(E, E, K ? H / 2 : H, MPFR_RNDN); if (!K) mpfr_div(E, E, pi, MPFR_RNDN);
  mpfr_mul(f, S, E, MPFR_RNDN); mpfr_mul(d, T, E, MPFR_RNDN);
  mpfr_clears(r, s, E, h, p, u, y, du, dy, sh, ch, sn, cs, er, ei, t, S, T, pi, (mpfr_ptr)0);
}

static mpfr_t ca, cx, cz, cw, cd, ce;
/* f(v, x) in cz, |x f'| in D, x > 0 */
static void value(int K, double v, double x) {
  mpfr_set_d(ca, fabs(v), MPFR_RNDN); mpfr_set_d(cx, x, MPFR_RNDN); bessel(cz, D, K, ca, cx);
  if (!K && v < 0 && v != floor(v)) {
    mpfr_t s, p; mpfr_inits2(400, s, p, (mpfr_ptr)0);
    bessel(cw, cd, 1, ca, cx);
    mpfr_const_pi(p, MPFR_RNDN); mpfr_mul(s, p, ca, MPFR_RNDN); mpfr_sin(s, s, MPFR_RNDN); mpfr_mul_2ui(s, s, 1, MPFR_RNDN); mpfr_div(s, s, p, MPFR_RNDN);
    mpfr_mul(cw, cw, s, MPFR_RNDN); mpfr_add(cz, cz, cw, MPFR_RNDN); mpfr_mul(cd, cd, s, MPFR_RNDN); mpfr_add(D, D, cd, MPFR_RNDN);
    mpfr_clears(s, p, (mpfr_ptr)0);
  }
  mpfr_abs(D, D, MPFR_RNDN);
}

static int self(void) {
  static const double V[] = {0, 0x1p-149, 1e-9, .25, .5, 1, 2.75, 3.999, 10.5, 33.3, 150, 3000.7, 8388607.5, 1e20, 3e38};
  static const double X[] = {0x1p-149, 1e-30, 1e-3, .7, 2, 2.5, 9, 40, 100, 5000, 1.26e7, 6.6e19, 3e38};
  int bad = 0;
  mpfr_t s, t, a; mpfr_inits2(400, s, t, a, (mpfr_ptr)0);
  for (size_t i = 0; i < sizeof V / sizeof *V; i++) for (size_t j = 0; j < sizeof X / sizeof *X; j++) {
    mpfr_set_d(ca, V[i], MPFR_RNDN); mpfr_set_d(cx, X[j], MPFR_RNDN);
    /* x I' K - I x K' = 1 */
    bessel(cz, D, 0, ca, cx); bessel(cw, cd, 1, ca, cx);
    mpfr_mul(s, D, cw, MPFR_RNDN); mpfr_mul(t, cz, cd, MPFR_RNDN); mpfr_sub(s, s, t, MPFR_RNDN); mpfr_sub_ui(s, s, 1, MPFR_RNDN);
    double e = fabs(mpfr_get_d(s, MPFR_RNDN));
    if (!(e < 0x1p-60)) { printf("self: the Wronskian of (%g, %g) is off by %.3g\n", V[i], X[j], e); bad++; }
    if (X[j] > 40 || V[i] > 1e4) continue;
    /* (x/2)^a sum (x^2/4)^k/(k! Gamma(a + k + 1)) */
    mpfr_set_d(s, X[j] / 2, MPFR_RNDN); mpfr_set_d(ce, V[i], MPFR_RNDN); mpfr_pow(t, s, ce, MPFR_RNDN);
    mpfr_add_ui(ce, ce, 1, MPFR_RNDN); mpfr_gamma(ce, ce, MPFR_RNDN); mpfr_div(t, t, ce, MPFR_RNDN); mpfr_sqr(s, s, MPFR_RNDN); mpfr_set(ce, t, MPFR_RNDN);
    for (int k = 1; k < 200; k++) { mpfr_mul(t, t, s, MPFR_RNDN); mpfr_div_ui(t, t, k, MPFR_RNDN); mpfr_add_ui(a, ca, k, MPFR_RNDN); mpfr_div(t, t, a, MPFR_RNDN); mpfr_add(ce, ce, t, MPFR_RNDN); }
    mpfr_sub(ce, ce, cz, MPFR_RNDN); mpfr_div(ce, ce, cz, MPFR_RNDN); e = fabs(mpfr_get_d(ce, MPFR_RNDN));
    if (!(e < 0x1p-60)) { printf("self: I_%g(%g) is off by %.3g\n", V[i], X[j], e); bad++; }
  }
  mpfr_clears(s, t, a, (mpfr_ptr)0);
  return bad;
}

static int near0; /* whether the points are aimed at zeros */
static void check(int K, double v_, double x_) {
  volatile float v = (float)v_, x = (float)x_;
  if (!(x != 0 && isfinite(x) && isfinite(v)) || (x < 0 && (K || v != floorf(v)))) return;
  value(K, v, fabsf(x));
  if (x < 0 && fmodf(v, 2) != 0) mpfr_neg(cz, cz, MPFR_RNDN);
  wk = K ? (x <= 2 && fabsf(v) < 4 ? SMALL : FAR) : near0 ? ZERO : v < 0 && v != floorf(v) ? NEG : FAR;
  if (K) EXT_MODES(volatile float y = mathri_kvf_p0k(v, x); fesetround(FE_TONEAREST); one("mathri_kvf_p0k", ext_m, v, x, y, cz))
  else EXT_MODES(volatile float y = mathri_ivf_p0k(v, x); fesetround(FE_TONEAREST); one("mathri_ivf_p0k", ext_m, v, x, y, cz))
}
static void all(double v, double x) { check(0, v, x); check(1, v, x); check(0, -v, x); if (v == floor(v)) { check(0, v, -x); check(0, -v, -x); } }
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double lg(double lo, double hi) { return exp2(lo + (hi - lo) * unit()); }

/* the zero of I_v, v = -a, a between an odd and the next even number, by the sign of the function itself; 0 if none is a float */
static double zero(double a) {
  volatile float v = -(float)a;
  float lo = 0x1p-149f, hi = 0x1p127f;
  if (!(mathri_ivf_p0k(v, lo) < 0 && mathri_ivf_p0k(v, hi) > 0)) return 0;
  uint32_t l = ext_b32(lo), h = ext_b32(hi);
  while (h - l > 1) { uint32_t m = l + (h - l) / 2; if (mathri_ivf_p0k(v, ext_f32(m)) < 0) l = m; else h = m; }
  return ext_f32(h);
}

/* an order and an x of one sort, for the vector forms */
static void any(float *v, float *x) {
  static const float V[] = {0.f, -0.f, INFINITY, -INFINITY, NAN, 0x1p-149f, 0x1.fffffep127f, 1.f, -1.f, 2.f, -2.f, .5f, -.5f, -1.5f, -0x1.fffffep22f, 0x1p24f};
  switch (ext_next() % 6) {
  case 0: *v = (float)(8 * unit() - 4); *x = (float)(2.5 * unit()); break;
  case 1: *v = (float)(200 * unit() - 100); *x = (float)(100 * unit()); break;
  case 2: { double a = 2 * (1 + (int)(ext_next() % 60)) - unit(); *v = (float)-a; *x = (float)zero(a); break; }
  case 3: *x = (float)lg(0, 127); *v = (float)(*x * 1.5088795615383199 * (ext_next() & 1 ? 1 : -1)); break;
  case 4: *v = ext_f32((uint32_t)ext_next()); *x = ext_f32((uint32_t)ext_next()); break;
  default: *v = V[ext_next() & 15]; *x = V[ext_next() & 15];
  }
  if (ext_next() % 8 == 0) *v = rintf(*v);
  if (ext_next() % 8 == 0) *x = -*x;
}
#define SAME(fn, L, n) do { \
    for (long i = 0; i < (n); i++) { \
      mathri_f32x##L a, k, y; volatile float s[L], o[L], w[L]; \
      for (int j = 0; j < L; j++) { float p, q; any(&p, &q); k[j] = o[j] = p; a[j] = s[j] = q; } \
      EXT_MODES(y = fn##_x##L(k, a); for (int j = 0; j < L; j++) w[j] = fn(o[j], s[j]); fesetround(FE_TONEAREST); \
                for (int j = 0; j < L; j++) ext_same(#fn, L, ext_m, o[j], s[j], y[j], w[j]);) \
    } \
  } while (0)

/* I_v at 0, -0 and the infinities */
static void ends(float v, float p, float n, float i, float m) {
  EXT_BITS(mathri_ivf_p0k(v, 0.f), p); EXT_BITS(mathri_ivf_p0k(v, -0.f), n); EXT_BITS(mathri_ivf_p0k(v, INFINITY), i); EXT_BITS(mathri_ivf_p0k(v, -INFINITY), m);
  EXT_BITS(mathri_ivf_p0k(v, NAN), NAN);
}

int main(int argc, char **argv) {
  long scale = argc > 1 ? atol(argv[1]) : 1;
  mpfr_set_emin(mpfr_get_emin_min()); mpfr_set_emax(mpfr_get_emax_max());
  mpfr_inits2(64, ca, cx, (mpfr_ptr)0); mpfr_inits2(400, cz, cw, cd, ce, D, (mpfr_ptr)0);
  if (self()) return 1;
  for (long i = 0; i < 60 * scale; i++) {
    /* the zeros for v < 0, and next to them */
    near0 = 1;
    double a = 2 * (1 + (int)(ext_next() % (i & 1 ? 4 : 1 << (3 + ext_next() % 18)))) - (i & 2 ? unit() : i & 4 ? lg(-20, -1) : 1 - lg(-20, -1)), z = zero(a);
    if (z > 0) for (int k = -1; k <= 1; k++) check(0, -a, z * (1 + k * 0x1p-23));
    if (z > 0) { check(0, -a, z * (1 + 0x1p-12 * unit())); check(0, -a * (1 + 0x1p-22), z); }
    near0 = 0;
    /* the rows of small x with their ends: integers and half integers, next to them, x up to 2, v up to 4 */
    int k = (int)(ext_next() % 9);
    all(k / 2., 2 * unit()); all(k / 2. * (1 + (unit() - .5) * 0x1p-20), lg(-149, 1)); all(4 * unit(), 2 * unit()); all(4 * unit(), lg(-30, 1));
    all(4 * unit(), 2 + (unit() - .5) * 0x1p-20); all(4 + (unit() - .5) * 0x1p-19, 2 * unit()); all(lg(-149, 0), lg(-149, 1));
    /* where the exponent of e is about 0 and R grows, v/x near t0 */
    double x = lg(3, 127); all(x * 1.5088795615383199 * (1 + (unit() - .5) * 0x1p-22), x); all(x * 1.5088795615383199, x); all(x * (1.50887 + 2e-5 * unit()), x);
    x = lg(20, 23); all(x * 1.5088795615383199 * (1 + (unit() - .5) * 0x1p-19), x);
    /* moderate, and to where the results overflow and underflow */
    all(30 * unit(), 30 * unit()); all(200 * unit(), 100 * unit()); all(rint(100 * unit()), lg(-10, 7)); all(rint(200 * unit()) / 2, 100 * unit());
    all(unit(), 87 + 20 * unit()); all(lg(3, 24), lg(3, 24)); all(floor(lg(3, 23)) + .5, lg(3, 24));
    /* every float */
    all(fabsf(ext_f32((uint32_t)ext_next())), fabsf(ext_f32((uint32_t)ext_next())));
  }
  /* both ends of v and x */
  static const float V[] = {0.f, 0x1p-149f, 0x1p-126f, 0x1p-21f, 0x1.fffffep-1f, 1.f, 1.5f, 0x1.000002p0f, 2.f, 3.f, 0x1.fffffep1f, 4.f, 0x1.fffffep22f, 0x1p23f, 0x1.000002p23f, 0x1p24f, 0x1.fffffep127f};
  static const float X[] = {0x1p-149f, 0x1p-126f, 0x1p-64f, .5f, 1.f, 0x1.fffffep0f, 2.f, 0x1.000002p1f, 88.5f, 89.f, 105.f, 0x1p23f, 0x1p24f, 0x1p64f, 0x1.fffffep127f};
  for (size_t i = 0; i < sizeof V / sizeof *V; i++) for (size_t j = 0; j < sizeof X / sizeof *X; j++) all(V[i], X[j]);
  /* the special values: 0 and infinities */
  static const float O[] = {1, 3, 8388607, 16777215}, W[] = {2, 4, 100, 16777216, 33554434, 0x1.fffffep127f}, F[] = {0x1p-149f, .5f, 1.5f, 2.25f, 3.75f, 1000.5f, 1001.5f, 8388606.5f, 8388607.5f};
  ends(0.f, 1.f, 1.f, INFINITY, INFINITY); ends(-0.f, 1.f, 1.f, INFINITY, INFINITY); ends(INFINITY, 0.f, 0.f, NAN, NAN); ends(-INFINITY, 0.f, 0.f, NAN, NAN); ends(NAN, NAN, NAN, NAN, NAN);
  for (size_t i = 0; i < sizeof O / sizeof *O; i++) for (int t = -1; t <= 1; t += 2) ends(t * O[i], 0.f, -0.f, INFINITY, -INFINITY);
  for (size_t i = 0; i < sizeof W / sizeof *W; i++) for (int t = -1; t <= 1; t += 2) ends(t * W[i], 0.f, 0.f, INFINITY, INFINITY);
  for (size_t i = 0; i < sizeof F / sizeof *F; i++) {
    float g = fmodf(floorf(F[i]), 2) == 0 ? INFINITY : -INFINITY; /* the sign of Gamma(1 - a) */
    ends(F[i], 0.f, 0.f, INFINITY, NAN); ends(-F[i], g, g, INFINITY, NAN);
    EXT_BITS(mathri_ivf_p0k(F[i], -1.f), NAN); EXT_BITS(mathri_ivf_p0k(-F[i], -0x1p-149f), NAN); EXT_BITS(mathri_ivf_p0k(F[i], -0x1.fffffep127f), NAN);
  }
  static const float Z[] = {0.f, -0.f, 1.f, -1.f, 2.5f, -2.5f, 0x1p-149f, 0x1.fffffep127f, -0x1.fffffep127f};
  for (size_t i = 0; i < sizeof Z / sizeof *Z; i++) {
    float v = Z[i];
    EXT_BITS(mathri_kvf_p0k(v, 0.f), INFINITY); EXT_BITS(mathri_kvf_p0k(v, -0.f), INFINITY); EXT_BITS(mathri_kvf_p0k(v, INFINITY), 0.f); EXT_BITS(mathri_kvf_p0k(v, -INFINITY), NAN);
    EXT_BITS(mathri_kvf_p0k(v, NAN), NAN); EXT_BITS(mathri_kvf_p0k(v, -1.f), NAN); EXT_BITS(mathri_kvf_p0k(v, -0x1p-149f), NAN);
  }
  for (int t = -1; t <= 1; t += 2) {
    float v = t * INFINITY;
    EXT_BITS(mathri_ivf_p0k(v, 1.f), 0.f); EXT_BITS(mathri_ivf_p0k(v, -1.f), 0.f); EXT_BITS(mathri_kvf_p0k(v, 0.f), INFINITY); EXT_BITS(mathri_kvf_p0k(v, 1.f), INFINITY);
    EXT_BITS(mathri_kvf_p0k(v, INFINITY), NAN); EXT_BITS(mathri_kvf_p0k(v, -1.f), NAN); EXT_BITS(mathri_kvf_p0k(v, NAN), NAN);
  }
  EXT_BITS(mathri_ivf_p0k(NAN, 1.f), NAN); EXT_BITS(mathri_kvf_p0k(NAN, 1.f), NAN); EXT_BITS(mathri_kvf_p0k(NAN, 0.f), NAN); EXT_BITS(mathri_kvf_p0k(NAN, INFINITY), NAN);
  SAME(mathri_ivf_p0k, 4, 4000 * scale); SAME(mathri_ivf_p0k, 8, 2000 * scale); SAME(mathri_ivf_p0k, 16, 1000 * scale);
  SAME(mathri_kvf_p0k, 4, 4000 * scale); SAME(mathri_kvf_p0k, 8, 2000 * scale); SAME(mathri_kvf_p0k, 16, 1000 * scale);
  static const char *const R[] = {"far", "rows", "v < 0", "zeros"};
  for (int K = 0; K < 2; K++) for (int i = 0; i < NW; i++) if (worst[K][i] > 0) printf("%s, %s: at most %.3f of the bound\n", K ? "kvf" : "ivf", R[i], worst[K][i]);
  return ext_done();
}
