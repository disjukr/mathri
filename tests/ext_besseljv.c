/* jvf_p0k(v, x) and yvf_p0k(v, x), the order a float with |v| <= 2^24, against MPFR (tests/ext.h). For a = |v| the reference is Sommerfeld's
 * integral (DLMF 10.9.18), which holds for every real order,
 *   J_a(x) + i Y_a(x) = 1/(pi i) (integral from -inf to inf + pi i of exp(x sinh w - a w) dw),
 * by double exponential sums on two paths from the saddle point, w = i acos(a/x) or w = acosh(a/x), on which the exponential only
 * decreases. Where a < 16 and x <= 8 it is the power series of J_a and J_-a. For v < 0, J_v = cos(pi a) J_a - sin(pi a) Y_a and
 * Y_v = sin(pi a) J_a + cos(pi a) Y_a. `self` compares both with each other, with the Wronskian and with MPFR's own of integer orders.
 *
 * The promise proved is an error of at most ulp(f) + 2^-24 |x df/dx|, less than the 2^N (1 + K) ulp of the header, whose K has the
 * order's term too. */
#include "ext.h"
#include <math.h>

enum { OSC, SMALL, EXPO, TURN, NEG, ZERO, NW };
static double worst[2][NW]; /* of J and Y, by the part of the program: the errors over their bound */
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
    if (isinf(y)) { mpfr_abs(d, v, MPFR_RNDN); mpfr_add(d, d, u, MPFR_RNDN); ok = (y < 0) == (mpfr_sgn(v) < 0) && mpfr_cmp_d(d, 0x1.fffffep127) > 0; }
    else {
      mpfr_sub_d(d, v, y, MPFR_RNDN); mpfr_div(d, d, u, MPFR_RNDN);
      err = fabs(mpfr_get_d(d, MPFR_RNDA)); ok = err <= 1;
      double *w = &worst[name[7] == 'y'][wk];
      if (err > *w) *w = err;
    }
    mpfr_clears(d, u, (mpfr_ptr)0);
  }
  if (!ok && ext_nbad++ < 40) printf("BAD %s %s: (%.9g, %a) gives %a, want %a (%.4g of the bound)\n", name, ext_mname[m], n, x, y, want, err);
}

enum { STEP = 32 }; /* points to a unit of the double exponential sums */
/* sums of f dw and of x sinh(w) f dw, f = exp(x sinh w - a w) */
static mpfr_t Sr, Si, Tr, Ti;
/* the part of the path at w = u + i v, dw = (du + i dv) ds, of the weight q = ds; 0 if f is far below exp(top) */
static int add(const mpfr_t x, const mpfr_t n, const mpfr_t u, const mpfr_t v, const mpfr_t du, const mpfr_t dv, const mpfr_t q, const mpfr_t top, mpfr_t *t) {
  mpfr_ptr sh = t[0], ch = t[1], s = t[2], c = t[3], pr = t[4], pi = t[5], er = t[6], ei = t[7], a = t[8], b = t[9];
  mpfr_sinh_cosh(sh, ch, u, MPFR_RNDN); mpfr_sin_cos(s, c, v, MPFR_RNDN);
  mpfr_mul(pr, sh, c, MPFR_RNDN); mpfr_mul(pr, pr, x, MPFR_RNDN);          /* x sinh w */
  mpfr_mul(pi, ch, s, MPFR_RNDN); mpfr_mul(pi, pi, x, MPFR_RNDN);
  mpfr_mul(a, u, n, MPFR_RNDN); mpfr_sub(er, pr, a, MPFR_RNDN); mpfr_mul(a, v, n, MPFR_RNDN); mpfr_sub(ei, pi, a, MPFR_RNDN);
  mpfr_sub(a, er, top, MPFR_RNDN);
  if (mpfr_cmp_si(a, -90) < 0) return 0;
  mpfr_exp(er, er, MPFR_RNDN); mpfr_mul(er, er, q, MPFR_RNDN);
  mpfr_sin_cos(s, c, ei, MPFR_RNDN); mpfr_mul(ei, er, s, MPFR_RNDN); mpfr_mul(er, er, c, MPFR_RNDN);
  mpfr_mul(a, er, du, MPFR_RNDN); mpfr_mul(b, ei, dv, MPFR_RNDN); mpfr_sub(a, a, b, MPFR_RNDN);
  mpfr_mul(b, er, dv, MPFR_RNDN); mpfr_mul(ei, ei, du, MPFR_RNDN); mpfr_add(b, b, ei, MPFR_RNDN);
  mpfr_add(Sr, Sr, a, MPFR_RNDN); mpfr_add(Si, Si, b, MPFR_RNDN);
  mpfr_mul(sh, a, pr, MPFR_RNDN); mpfr_mul(ch, b, pi, MPFR_RNDN); mpfr_sub(sh, sh, ch, MPFR_RNDN); mpfr_add(Tr, Tr, sh, MPFR_RNDN);
  mpfr_mul(sh, a, pi, MPFR_RNDN); mpfr_mul(ch, b, pr, MPFR_RNDN); mpfr_add(sh, sh, ch, MPFR_RNDN); mpfr_add(Ti, Ti, sh, MPFR_RNDN);
  return 1;
}
/* J, x J', Y, x Y' of the order n > 0 or 0, for x > 0, not both small */
static void integral(mpfr_t *o, const mpfr_t n, const mpfr_t x) {
  long P = 200 + (mpfr_get_exp(x) > 0 ? mpfr_get_exp(x) : 0);
  double N = mpfr_get_d(n, MPFR_RNDN);
  mpfr_t pi, al, be, u, v, du, dv, q, s, top, g, h, E, one_, t[10];
  mpfr_inits2(P, pi, al, be, u, v, du, dv, q, s, top, g, h, E, one_, (mpfr_ptr)0);
  for (int i = 0; i < 10; i++) mpfr_init2(t[i], P);
  mpfr_set_prec(Sr, P); mpfr_set_prec(Si, P); mpfr_set_prec(Tr, P); mpfr_set_prec(Ti, P);
  mpfr_const_pi(pi, MPFR_RNDN); mpfr_set_ui(one_, 1, MPFR_RNDN);
  int below = mpfr_cmp(x, n) < 0;
  mpfr_sub(g, n, x, MPFR_RNDN); mpfr_abs(g, g, MPFR_RNDN); mpfr_add(h, x, n, MPFR_RNDN); mpfr_mul(g, g, h, MPFR_RNDN); mpfr_sqrt(g, g, MPFR_RNDN); /* |x^2 - n^2|^(1/2) */
  mpfr_set_ui(al, 0, MPFR_RNDN); mpfr_set_ui(be, 0, MPFR_RNDN);
  if (below) { mpfr_div(al, g, x, MPFR_RNDN); mpfr_asinh(al, al, MPFR_RNDN); } else { mpfr_set(h, n, MPFR_RNDN); mpfr_atan2(be, g, h, MPFR_RNDN); }
  double r = mpfr_get_d(g, MPFR_RNDN), L = cbrt(6. / fmax(N, 1)); /* the width of the peak */
  if (r > 0 && sqrt(2 / r) < L) L = sqrt(2 / r);
  /* the decreasing paths of B, w = alpha + s + i v, v = pi - (pi - beta) exp(-sqrt(3) s/(pi - beta)), and of A, w = -s + i beta exp(-s/beta)
     or, below, w = -alpha - s and w = -alpha + s up to alpha */
  double AL = mpfr_get_d(al, MPFR_RNDN);
  mpfr_t Zr, Zi, Wr, Wi; mpfr_inits2(P, Zr, Zi, Wr, Wi, (mpfr_ptr)0);
  mpfr_set_ui(Zr, 0, MPFR_RNDN); mpfr_set_ui(Zi, 0, MPFR_RNDN); mpfr_set_ui(Wr, 0, MPFR_RNDN); mpfr_set_ui(Wi, 0, MPFR_RNDN);
  for (int part = 0; part < 3; part++) {
    if (part == 2 && !below) break;
    mpfr_set_ui(Sr, 0, MPFR_RNDN); mpfr_set_ui(Si, 0, MPFR_RNDN); mpfr_set_ui(Tr, 0, MPFR_RNDN); mpfr_set_ui(Ti, 0, MPFR_RNDN);
    /* the real part of the exponent at the start */
    mpfr_sinh(top, al, MPFR_RNDN); mpfr_mul(top, top, x, MPFR_RNDN); mpfr_mul(q, al, n, MPFR_RNDN); mpfr_sub(top, top, q, MPFR_RNDN);
    if (part) mpfr_neg(top, top, MPFR_RNDN);
    int ts = part == 2 && 2 * AL < 60 * L;
    for (int i = ts ? -4 * STEP : -9 * STEP / 2; i <= 6 * STEP; i++) {
      if (ts && i > 4 * STEP) break;
      mpfr_set_d(s, (double)i / STEP, MPFR_RNDN); mpfr_neg(q, s, MPFR_RNDN); mpfr_exp(q, q, MPFR_RNDN);
      if (ts) { /* tanh-sinh on [0, 2 alpha] */
        mpfr_sinh_cosh(g, h, s, MPFR_RNDN); mpfr_mul(g, g, pi, MPFR_RNDN); mpfr_neg(g, g, MPFR_RNDN); mpfr_exp(g, g, MPFR_RNDN); mpfr_add_ui(q, g, 1, MPFR_RNDN);
        mpfr_mul_2ui(s, al, 1, MPFR_RNDN); mpfr_div(s, s, q, MPFR_RNDN);
        mpfr_mul(h, h, pi, MPFR_RNDN); mpfr_mul(h, h, s, MPFR_RNDN); mpfr_mul(h, h, g, MPFR_RNDN); mpfr_div(q, h, q, MPFR_RNDN);
      } else { /* s = L exp(t - exp(-t)) */
        mpfr_sub(s, s, q, MPFR_RNDN); mpfr_exp(s, s, MPFR_RNDN); mpfr_mul_d(s, s, L, MPFR_RNDN); mpfr_add_ui(q, q, 1, MPFR_RNDN); mpfr_mul(q, q, s, MPFR_RNDN);
        if (part == 2 && mpfr_get_d(s, MPFR_RNDN) > 2 * AL) break;
      }
      if (part == 0) {
        mpfr_add(u, al, s, MPFR_RNDN); mpfr_sub(g, pi, be, MPFR_RNDN); mpfr_sqrt_ui(h, 3, MPFR_RNDN);
        mpfr_mul(E, h, s, MPFR_RNDN); mpfr_div(E, E, g, MPFR_RNDN); mpfr_neg(E, E, MPFR_RNDN); mpfr_exp(E, E, MPFR_RNDN);
        mpfr_mul(v, g, E, MPFR_RNDN); mpfr_sub(v, pi, v, MPFR_RNDN); mpfr_mul(dv, h, E, MPFR_RNDN); mpfr_set(du, one_, MPFR_RNDN);
      } else if (below) {
        if (part == 1) { mpfr_add(u, al, s, MPFR_RNDN); mpfr_neg(u, u, MPFR_RNDN); } else mpfr_sub(u, s, al, MPFR_RNDN);
        mpfr_set_ui(v, 0, MPFR_RNDN); mpfr_set_ui(dv, 0, MPFR_RNDN); mpfr_set(du, one_, MPFR_RNDN);
      } else {
        mpfr_neg(u, s, MPFR_RNDN); mpfr_set_ui(E, 0, MPFR_RNDN);
        if (!mpfr_zero_p(be)) { mpfr_div(E, u, be, MPFR_RNDN); mpfr_exp(E, E, MPFR_RNDN); }
        mpfr_mul(v, be, E, MPFR_RNDN); mpfr_set(dv, E, MPFR_RNDN); mpfr_set(du, one_, MPFR_RNDN);
      }
      if (!add(x, n, u, v, du, dv, q, top, t) && i > 0 && !ts) break;
    }
    mpfr_add(Zr, Zr, Sr, MPFR_RNDN); mpfr_add(Zi, Zi, Si, MPFR_RNDN); mpfr_add(Wr, Wr, Tr, MPFR_RNDN); mpfr_add(Wi, Wi, Ti, MPFR_RNDN);
    if (part == 0) { mpfr_set(o[0], Zi, MPFR_RNDN); mpfr_set(o[1], Wi, MPFR_RNDN); } /* below n, J comes from B alone */
  }
  if (!below) { mpfr_set(o[0], Zi, MPFR_RNDN); mpfr_set(o[1], Wi, MPFR_RNDN); }
  mpfr_neg(o[2], Zr, MPFR_RNDN); mpfr_neg(o[3], Wr, MPFR_RNDN);
  mpfr_mul_ui(pi, pi, STEP, MPFR_RNDN);
  for (int i = 0; i < 4; i++) mpfr_div(o[i], o[i], pi, MPFR_RNDN);
  mpfr_clears(pi, al, be, u, v, du, dv, q, s, top, g, h, E, one_, Zr, Zi, Wr, Wi, (mpfr_ptr)0);
  for (int i = 0; i < 10; i++) mpfr_clear(t[i]);
}

/* the same by the power series of J_a and J_-a, a moved by 2^-450: 1200 bits lose at most about 460 at an integer or at a = 0, and a few at 0 < a < 2^-149 */
static void series(mpfr_t *o, const mpfr_t n, const mpfr_t x) {
  mpfr_t a, h, y, t, k, s[2], d[2], c, sn;
  mpfr_inits2(1400, a, h, y, t, k, s[0], s[1], d[0], d[1], c, sn, (mpfr_ptr)0);
  mpfr_set_ui_2exp(a, 1, -450, MPFR_RNDN); mpfr_add(a, a, n, MPFR_RNDN);
  mpfr_div_2ui(h, x, 1, MPFR_RNDN); mpfr_sqr(y, h, MPFR_RNDN); mpfr_neg(y, y, MPFR_RNDN);
  for (int i = 0; i < 2; i++) {
    /* t = (x/2)^b/Gamma(b + 1), b = a or -a */
    mpfr_pow(t, h, a, MPFR_RNDN); mpfr_add_ui(k, a, 1, MPFR_RNDN); mpfr_gamma(k, k, MPFR_RNDN); mpfr_div(t, t, k, MPFR_RNDN);
    mpfr_set(s[i], t, MPFR_RNDN); mpfr_mul(d[i], t, a, MPFR_RNDN);
    for (int j = 1; j < 260; j++) {
      mpfr_add_ui(k, a, j, MPFR_RNDN); mpfr_mul(t, t, y, MPFR_RNDN); mpfr_div_ui(t, t, j, MPFR_RNDN); mpfr_div(t, t, k, MPFR_RNDN);
      mpfr_add(s[i], s[i], t, MPFR_RNDN); mpfr_add_ui(k, k, j, MPFR_RNDN); mpfr_mul(k, k, t, MPFR_RNDN); mpfr_add(d[i], d[i], k, MPFR_RNDN); /* b + 2 j */
      if (mpfr_zero_p(t) || (j > 40 && mpfr_get_exp(t) < mpfr_get_exp(s[i]) - 1500)) break;
    }
    mpfr_neg(a, a, MPFR_RNDN);
  }
  mpfr_const_pi(c, MPFR_RNDN); mpfr_mul(a, a, c, MPFR_RNDN); mpfr_sin_cos(sn, c, a, MPFR_RNDN);
  mpfr_set(o[0], s[0], MPFR_RNDN); mpfr_set(o[1], d[0], MPFR_RNDN);
  mpfr_mul(s[0], s[0], c, MPFR_RNDN); mpfr_sub(s[0], s[0], s[1], MPFR_RNDN); mpfr_div(o[2], s[0], sn, MPFR_RNDN);
  mpfr_mul(d[0], d[0], c, MPFR_RNDN); mpfr_sub(d[0], d[0], d[1], MPFR_RNDN); mpfr_div(o[3], d[0], sn, MPFR_RNDN);
  mpfr_clears(a, h, y, t, k, s[0], s[1], d[0], d[1], c, sn, (mpfr_ptr)0);
}

static mpfr_t ca, cx, cz, cw, co[4], cp[4];
static void bessel(mpfr_t *o, const mpfr_t a, const mpfr_t x) { (mpfr_cmp_ui(a, 16) < 0 && mpfr_cmp_ui(x, 8) <= 0 ? series : integral)(o, a, x); }
/* f(v, x) in cz and its x f' in D, x > 0 */
static void value(int Y, double v, double x) {
  mpfr_set_d(ca, fabs(v), MPFR_RNDN); mpfr_set_d(cx, x, MPFR_RNDN); bessel(co, ca, cx);
  if (v >= 0) { mpfr_set(cz, co[2 * Y], MPFR_RNDN); mpfr_set(D, co[2 * Y + 1], MPFR_RNDN); return; }
  /* cos(pi a) and sin(pi a), a reduced to [0, 2) exactly */
  mpfr_t s, c; mpfr_inits2(400, s, c, (mpfr_ptr)0);
  double r = fmod(fabs(v), 2);
  mpfr_const_pi(c, MPFR_RNDN); mpfr_mul_d(c, c, r, MPFR_RNDN); mpfr_sin_cos(s, c, c, MPFR_RNDN);
  if (r == 0 || r == 1) mpfr_set_ui(s, 0, MPFR_RNDN);
  if (r == .5 || r == 1.5) mpfr_set_ui(c, 0, MPFR_RNDN);
  if (!Y) mpfr_neg(s, s, MPFR_RNDN);
  for (int i = 0; i < 2; i++) {
    mpfr_ptr z = i ? D : cz;
    mpfr_mul(z, c, co[2 * Y + i], MPFR_RNDN); mpfr_mul(cw, s, co[2 - 2 * Y + i], MPFR_RNDN); mpfr_add(z, z, cw, MPFR_RNDN);
  }
  mpfr_clears(s, c, (mpfr_ptr)0);
}

static double rel(const mpfr_t a, const mpfr_t b, const mpfr_t c) { /* |a - b| over |b| + |c| */
  mpfr_t s, t; mpfr_inits2(400, s, t, (mpfr_ptr)0);
  mpfr_abs(s, b, MPFR_RNDN); mpfr_abs(t, c, MPFR_RNDN); mpfr_add(s, s, t, MPFR_RNDN); mpfr_sub(t, a, b, MPFR_RNDN); mpfr_div(t, t, s, MPFR_RNDN);
  double r = fabs(mpfr_get_d(t, MPFR_RNDN)); mpfr_clears(s, t, (mpfr_ptr)0); return r;
}
static int self(void) {
  static const double V[] = {0, 0x1p-149, 1e-9, .25, .5, 1, 2.75, 3, 5.999, 10.5, 15.9, 16, 33.3, 150, 3000.7, 65536.5, 8388607.5, 16777216};
  static const double X[] = {0x1p-149, 1e-30, 1e-3, .7, 2, 5, 7.9, 8.1, 9, 15.9, 16, 33.25, 40, 151, 3001, 65536, 1.26e7, 16777216, 6.6e19, 3e38};
  int bad = 0;
  for (size_t i = 0; i < sizeof V / sizeof *V; i++) for (size_t j = 0; j < sizeof X / sizeof *X; j++) {
    mpfr_set_d(ca, V[i], MPFR_RNDN); mpfr_set_d(cx, X[j], MPFR_RNDN); bessel(co, ca, cx);
    /* J x Y' - x J' Y = 2/pi */
    mpfr_mul(cz, co[0], co[3], MPFR_RNDN); mpfr_mul(cw, co[1], co[2], MPFR_RNDN); mpfr_sub(cz, cz, cw, MPFR_RNDN);
    mpfr_const_pi(cw, MPFR_RNDN); mpfr_mul(cz, cz, cw, MPFR_RNDN); mpfr_div_2ui(cz, cz, 1, MPFR_RNDN); mpfr_sub_ui(cz, cz, 1, MPFR_RNDN);
    double e = fabs(mpfr_get_d(cz, MPFR_RNDN));
    if (!(e < 0x1p-50)) { printf("self: the Wronskian of (%g, %g) is off by %.3g\n", V[i], X[j], e); bad++; }
    /* both ways where both hold */
    if (V[i] < 40 && X[j] > 4 && X[j] < 41) {
      integral(co, ca, cx); series(cp, ca, cx);
      for (int k = 0; k < 4; k++) if (!((e = rel(co[k], cp[k], cp[k ^ 1])) < 0x1p-50)) { printf("self: part %d of (%g, %g) differs by %.3g\n", k, V[i], X[j], e); bad++; }
    }
    if (V[i] == floor(V[i]) && V[i] < 200) {
      bessel(co, ca, cx); long n = (long)V[i];
      mpfr_jn(cz, n, cx, MPFR_RNDN); if (!((e = rel(co[0], cz, co[1])) < 0x1p-50)) { printf("self: J_%ld(%g): %.3g\n", n, X[j], e); bad++; }
      mpfr_yn(cz, n, cx, MPFR_RNDN); if (!((e = rel(co[2], cz, co[3])) < 0x1p-50)) { printf("self: Y_%ld(%g): %.3g\n", n, X[j], e); bad++; }
    }
  }
  return bad;
}

static int near0; /* whether the points are aimed at zeros of f or of f' */
static void check(int Y, double v_, double x_) {
  volatile float v = (float)v_, x = (float)x_;
  if (!(x != 0 && isfinite(x) && fabsf(v) <= 0x1p24f) || (x < 0 && (Y || v != floorf(v)))) return;
  value(Y, v, fabsf(x));
  if (x < 0 && fmodf(v, 2) != 0) mpfr_neg(cz, cz, MPFR_RNDN);
  mpfr_abs(D, D, MPFR_RNDN);
  double a = fabsf(v), m = a * a, d = ((double)fabsf(x) - a) * ((double)fabsf(x) + a);
  wk = near0 ? ZERO : v < 0 && v != floorf(v) ? NEG : d >= 34 && d * d * d >= 25 * m * m ? OSC : a < 6 ? SMALL : d < 0 && -d * d * d >= 4 * m * m ? EXPO : TURN;
  if (Y) EXT_MODES(volatile float y = mathri_yvf_p0k(v, x); fesetround(FE_TONEAREST); one("mathri_yvf_p0k", ext_m, v, x, y, cz))
  else EXT_MODES(volatile float y = mathri_jvf_p0k(v, x); fesetround(FE_TONEAREST); one("mathri_jvf_p0k", ext_m, v, x, y, cz))
}
static void all(double v, double x) {
  for (int t = -1; t <= 1; t += 2) { check(0, t * v, x); check(1, t * v, x); if ((float)v == floorf((float)v)) check(0, t * v, -x); }
}
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static double lg(double lo, double hi) { return exp2(lo + (hi - lo) * unit()); }

/* a float next to a zero of f_v (or of x f'_v for `slope`) near x, by the reference; 0 if none is found */
static double zero(int Y, int slope, double v, double x) {
  double a = fabs(v), h = .4 * x / sqrt(fmax(x * x - a * a, pow(a, 4 / 3.) + 1)), p = (float)x, q = p;
  value(Y, v, p); int s = mpfr_sgn(slope ? D : cz), k = 0;
  for (; k < 12; k++) {
    float n = (float)(q + h); if (!(n > (float)q)) n = nextafterf((float)q, INFINITY);
    if (!isfinite(n)) return 0;
    q = n; value(Y, v, q); if (mpfr_sgn(slope ? D : cz) != s) break;
    p = q;
  }
  if (k == 12) return 0;
  uint32_t l = ext_b32((float)p), r = ext_b32((float)q);
  while (r - l > 1) { uint32_t m = l + (r - l) / 2; value(Y, v, ext_f32(m)); if (mpfr_sgn(slope ? D : cz) == s) l = m; else r = m; }
  return ext_f32(r);
}
static void zeros(double v, double x) {
  v = (float)v; if (!(fabs(v) <= 0x1p24 && isfinite((float)x) && x > 0)) return;
  near0 = 1;
  for (int Y = 0; Y < 2; Y++) for (int slope = 0; slope < 2; slope++) {
    double z = zero(Y, slope, v, x);
    if (z > 0) for (int k = -1; k <= 1; k++) check(Y, v, z * (1 + k * 0x1p-23));
    if (z > 0) check(Y, v * (1 + 0x1p-22), z);
  }
  near0 = 0;
}
/* the x with (x^2 - a^2) = S a^(4/3) */
static double at(double a, double S) { double q = a * a + S * cbrt(a) * a; return q > 0 ? sqrt(q) : 0; }

/* an order and an x of one sort, for the vector forms */
static void any(float *v, float *x) {
  static const float V[] = {0.f, -0.f, INFINITY, -INFINITY, NAN, 0x1p-149f, 0x1.fffffep127f, 1.f, -1.f, 2.f, 0x1.000002p24f, .5f, -.5f, -1.5f, -0x1.fffffep22f, -0x1p24f};
  switch (ext_next() % 6) {
  case 0: *v = (float)(13 * unit() - 6.5); *x = (float)(10 * unit()); break;
  case 1: *v = (float)(200 * unit() - 100); *x = (float)(200 * unit()); break;
  case 2: { double a = lg(2.5, 24); *v = (float)(ext_next() & 1 ? a : -a); *x = (float)at(a, 8 * unit() - 4); break; }
  case 3: *v = (float)lg(-149, 24); *x = (float)lg(-149, 128); break;
  case 4: *v = ext_f32((uint32_t)ext_next()); *x = ext_f32((uint32_t)ext_next()); break;
  default: *v = V[ext_next() & 15]; *x = V[ext_next() & 15];
  }
  if (ext_next() % 8 == 0) *v = rintf(*v);
  if (ext_next() % 8 == 0) *v = -*v;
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

/* J_v at 0, -0 and the infinities, Y_v at both zeros */
static void ends(float v, float p, float n, float i, float m, float y) {
  EXT_BITS(mathri_jvf_p0k(v, 0.f), p); EXT_BITS(mathri_jvf_p0k(v, -0.f), n); EXT_BITS(mathri_jvf_p0k(v, INFINITY), i); EXT_BITS(mathri_jvf_p0k(v, -INFINITY), m);
  EXT_BITS(mathri_jvf_p0k(v, NAN), NAN); EXT_BITS(mathri_yvf_p0k(v, NAN), NAN); EXT_BITS(mathri_yvf_p0k(v, INFINITY), 0.f); EXT_BITS(mathri_yvf_p0k(v, -INFINITY), NAN);
  EXT_BITS(mathri_yvf_p0k(v, -1.f), NAN); EXT_BITS(mathri_yvf_p0k(v, -0x1p-149f), NAN); EXT_BITS(mathri_yvf_p0k(v, -0x1.fffffep127f), NAN);
  EXT_BITS(y == 0 ? fabsf(mathri_yvf_p0k(v, 0.f)) : mathri_yvf_p0k(v, 0.f), y); EXT_BITS(y == 0 ? fabsf(mathri_yvf_p0k(v, -0.f)) : mathri_yvf_p0k(v, -0.f), y);
}

int main(int argc, char **argv) {
  long scale = argc > 1 ? atol(argv[1]) : 1;
  mpfr_set_emin(mpfr_get_emin_min()); mpfr_set_emax(mpfr_get_emax_max());
  mpfr_inits2(64, ca, cx, (mpfr_ptr)0); mpfr_inits2(400, cz, cw, D, Sr, Si, Tr, Ti, (mpfr_ptr)0);
  for (int i = 0; i < 4; i++) mpfr_inits2(400, co[i], cp[i], (mpfr_ptr)0);
  if (self()) return 1;
  for (long i = 0; i < 20 * scale; i++) {
    double a; int s = i & 1 ? -1 : 1;
    /* zeros of f and of x f': small orders, any order from its turning point on, x far beyond v, integers and half integers */
    zeros(s * 6 * unit(), lg(-2, 4)); a = lg(2, 24); zeros(s * a, at(a, 6 * unit())); a = lg(-3, 24); zeros(s * a, a * lg(0, 8)); zeros(s * a, a + lg(0, 60));
    a = floor(lg(0, 23)); zeros(s * a, at(a, 5 * unit())); zeros(s * (a + .5), at(a, 5 * unit())); zeros(s * (0x1p24 - floor(8 * unit())), at(0x1p24, lg(-1, 6)));
    zeros(-6 * unit(), 6 * unit()); zeros(-(floor(6 * unit()) + .5 + .5 * lg(-20, -1)), lg(-20, 2)); /* and those of v < 0 below |v| */
  }
  for (long i = 0; i < 40 * scale; i++) {
    double a, x;
    /* the borders of the regions: a = 6, S = -4^(1/3), S = 25^(1/3) with x^2 - a^2 = 34, on both sides */
    all(6 + (unit() - .5) * 0x1p-18, lg(-6, 4)); a = lg(2.585, 24); all(a, at(a, -1.5874) * (1 + (unit() - .5) * 0x1p-21)); all(a, at(a, 2.924) * (1 + (unit() - .5) * 0x1p-21));
    a = 7 * unit(); all(a, sqrt(a * a + 33.9998) * (1 + (unit() - .5) * 0x1p-20)); a = 0x1p24 - floor(100 * unit()); all(a, at(a, -1.5874 + unit() * 0x1p-8)); all(a, at(a, 2.924 + unit() * 0x1p-8));
    /* inside each */
    all(6 * unit(), 8 * unit()); a = lg(2.585, 24); all(a, at(a, -1.5874 + 4.512 * unit())); all(a, at(a, -1.5874 - lg(-3, 6))); all(a, at(a, 2.924 + lg(-3, 12)));
    all(6 + 200 * unit(), lg(-3, 8));
    /* integers and half integers, and next to them; the ends of small x */
    int k = (int)(ext_next() % 14);
    all(k / 2., 8 * unit()); all(k / 2. * (1 + (unit() - .5) * 0x1p-20), 8 * unit()); all(k / 2., lg(-149, 3)); all(6 * unit(), lg(-149, 0)); all(lg(-149, 0), lg(-149, 3)); all(lg(-149, 0), lg(3, 128));
    a = floor(lg(3, 23)); all(a + .5, lg(3, 24)); all(a, a * (1 + .2 * unit()));
    /* where the results overflow and underflow, x far beyond v, every float */
    a = lg(3, 24); x = 1 - pow(1.5 * (60 + 60 * unit()) / a, 2 / 3.) * .7937; if (x > 0) all(a, a * x);
    all(lg(-20, 24), lg(24, 128)); all(0x1p24 * (1 - lg(-24, -1)), lg(23, 128));
    all(lg(-149, 24), fabsf(ext_f32((uint32_t)ext_next())));
  }
  /* both ends of v and x */
  static const float V[] = {0.f, 0x1p-149f, 0x1p-126f, 0x1p-21f, .5f, 0x1.fffffep-1f, 1.f, 1.5f, 2.f, 3.f, 0x1.7ffffep2f, 6.f, 0x1.800002p2f, 0x1.fffffep22f, 0x1p23f, 0x1.000002p23f, 0x1.fffffep23f, 0x1p24f};
  static const float X[] = {0x1p-149f, 0x1p-126f, 0x1p-64f, .5f, 1.f, 2.f, 5.f, 6.f, 0x1.7524p2f, 10.f, 0x1p23f, 0x1.fffp23f, 0x1.fffffep23f, 0x1p24f, 0x1.000002p24f, 0x1.0004p24f, 0x1p25f, 0x1p64f, 0x1.fffffep127f};
  for (size_t i = 0; i < sizeof V / sizeof *V; i++) for (size_t j = 0; j < sizeof X / sizeof *X; j++) all(V[i], X[j]);
  /* the special values */
  static const float O[] = {1, 3, 8388607, 16777215}, W[] = {2, 4, 100, 16777216}, F[] = {0x1p-149f, .25f, .5f, 1.5f, 2.25f, 2.5f, 3.75f, 1000.5f, 1001.5f, 8388606.5f, 8388607.5f, 4194303.75f};
  ends(0.f, 1.f, 1.f, 0.f, 0.f, -INFINITY); ends(-0.f, 1.f, 1.f, 0.f, 0.f, -INFINITY);
  for (size_t i = 0; i < sizeof O / sizeof *O; i++) { ends(O[i], 0.f, -0.f, 0.f, -0.f, -INFINITY); ends(-O[i], -0.f, 0.f, -0.f, 0.f, INFINITY); }
  for (size_t i = 0; i < sizeof W / sizeof *W; i++) for (int t = -1; t <= 1; t += 2) ends(t * W[i], 0.f, 0.f, 0.f, 0.f, -INFINITY);
  for (size_t i = 0; i < sizeof F / sizeof *F; i++) {
    float g = fmodf(floorf(F[i]), 2) == 0 ? INFINITY : -INFINITY; /* the sign of Gamma(1 - a) */
    float r = fmodf(F[i], 2), y = r == .5f || r == 1.5f ? 0.f : r > .5f && r < 1.5f ? INFINITY : -INFINITY; /* that of -cos(pi a) */
    ends(F[i], 0.f, 0.f, 0.f, NAN, -INFINITY); ends(-F[i], g, g, 0.f, NAN, y);
    EXT_BITS(mathri_jvf_p0k(F[i], -1.f), NAN); EXT_BITS(mathri_jvf_p0k(-F[i], -0x1p-149f), NAN); EXT_BITS(mathri_jvf_p0k(F[i], -0x1.fffffep127f), NAN);
  }
  static const float B[] = {0x1.000002p24f, 0x1p25f, 0x1.fffffep127f, INFINITY, NAN}, Z[] = {0.f, -0.f, 1.f, -1.f, 0x1p-149f, 0x1p24f, 0x1.fffffep127f, INFINITY, -INFINITY, NAN};
  for (size_t i = 0; i < sizeof B / sizeof *B; i++) for (size_t j = 0; j < sizeof Z / sizeof *Z; j++) for (int t = -1; t <= 1; t += 2) {
    EXT_BITS(mathri_jvf_p0k(t * B[i], Z[j]), NAN); EXT_BITS(mathri_yvf_p0k(t * B[i], Z[j]), NAN);
  }
  SAME(mathri_jvf_p0k, 4, 4000 * scale); SAME(mathri_jvf_p0k, 8, 2000 * scale); SAME(mathri_jvf_p0k, 16, 1000 * scale);
  SAME(mathri_yvf_p0k, 4, 4000 * scale); SAME(mathri_yvf_p0k, 8, 2000 * scale); SAME(mathri_yvf_p0k, 16, 1000 * scale);
  static const char *const R[] = {"oscillating", "|v| < 6", "exponential", "turning point", "v < 0", "zeros"};
  for (int k = 0; k < NW; k++) printf("worst, of the bound: J %.4f, Y %.4f (%s)\n", worst[0][k], worst[1][k], R[k]);
  return ext_done();
}
