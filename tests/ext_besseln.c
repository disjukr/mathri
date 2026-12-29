/* jnf_p0k(n, x) and ynf_p0k(n, x) against MPFR (tests/ext.h), for n of int32_t. From n = 2 on the reference is Sommerfeld's integral
 * (DLMF 10.9.18),
 *   J_n(x) + i Y_n(x) = 1/(pi i) (integral from -inf to inf + pi i of exp(x sinh w - n w) dw),
 * by double exponential sums on two paths from the saddle point, w = i acos(n/x) or w = acosh(n/x), on which the exponential only
 * decreases: a few hundred points for every n and x. For n = 0, 1 it is MPFR's own; `self` compares the two.
 *
 * The promise is an error of at most ulp(f) + 2^-24 |x f'(x)|. */
#include "ext.h"
#include "ext_besseln_osc.h"
#include <math.h>

static double worst[2][5]; /* of J and Y, by the size of |n| and x: the errors over their bound */
static int wk;
static mpfr_t D;           /* |x f'(x)| of the reference */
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
    /* the sign of an underflow */
    if (y == 0 && !signbit(y) != (mpfr_sgn(v) > 0)) ok = 0;
    mpfr_clears(d, u, (mpfr_ptr)0);
  }
  if (!ok && ext_nbad++ < 40) printf("BAD %s %s: (%.0f, %a) gives %a, want %a (%.4g of the bound)\n", name, ext_mname[m], n, x, y, want, err);
}

/* sums of f dw and of x sinh(w) f dw, f = exp(x sinh w - n w) */
static mpfr_t Sr, Si, Tr, Ti;
/* the part of the path at w = u + i v, dw = (du + i dv) ds, of the weight q = ds; 0 if f is far below exp(top) */
static int add(const mpfr_t x, unsigned n, const mpfr_t u, const mpfr_t v, const mpfr_t du, const mpfr_t dv, const mpfr_t q, const mpfr_t top, mpfr_t *t) {
  mpfr_ptr sh = t[0], ch = t[1], s = t[2], c = t[3], pr = t[4], pi = t[5], er = t[6], ei = t[7], a = t[8], b = t[9];
  mpfr_sinh_cosh(sh, ch, u, MPFR_RNDN); mpfr_sin_cos(s, c, v, MPFR_RNDN);
  mpfr_mul(pr, sh, c, MPFR_RNDN); mpfr_mul(pr, pr, x, MPFR_RNDN);          /* x sinh w */
  mpfr_mul(pi, ch, s, MPFR_RNDN); mpfr_mul(pi, pi, x, MPFR_RNDN);
  mpfr_mul_ui(a, u, n, MPFR_RNDN); mpfr_sub(er, pr, a, MPFR_RNDN); mpfr_mul_ui(a, v, n, MPFR_RNDN); mpfr_sub(ei, pi, a, MPFR_RNDN);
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
/* f and |x f'| for a = x > 0, n >= 2 */
static void bessel(mpfr_t f, mpfr_t d, int Y, unsigned n, const mpfr_t x) {
  long P = 160 + (mpfr_get_exp(x) > 0 ? mpfr_get_exp(x) : 0);
  mpfr_t pi, al, be, u, v, du, dv, q, s, top, g, h, E, one_, t[10];
  mpfr_inits2(P, pi, al, be, u, v, du, dv, q, s, top, g, h, E, one_, (mpfr_ptr)0);
  for (int i = 0; i < 10; i++) mpfr_init2(t[i], P);
  mpfr_set_prec(Sr, P); mpfr_set_prec(Si, P); mpfr_set_prec(Tr, P); mpfr_set_prec(Ti, P);
  mpfr_const_pi(pi, MPFR_RNDN); mpfr_set_ui(one_, 1, MPFR_RNDN);
  int below = mpfr_cmp_ui(x, n) < 0;
  mpfr_ui_sub(g, n, x, MPFR_RNDN); mpfr_abs(g, g, MPFR_RNDN); mpfr_add_ui(h, x, n, MPFR_RNDN); mpfr_mul(g, g, h, MPFR_RNDN); mpfr_sqrt(g, g, MPFR_RNDN); /* |x^2 - n^2|^(1/2) */
  mpfr_set_ui(al, 0, MPFR_RNDN); mpfr_set_ui(be, 0, MPFR_RNDN);
  if (below) { mpfr_div(al, g, x, MPFR_RNDN); mpfr_asinh(al, al, MPFR_RNDN); } else { mpfr_set_ui(h, n, MPFR_RNDN); mpfr_atan2(be, g, h, MPFR_RNDN); }
  double r = mpfr_get_d(g, MPFR_RNDN), L = cbrt(6. / n); /* the width of the peak */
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
    mpfr_sinh(top, al, MPFR_RNDN); mpfr_mul(top, top, x, MPFR_RNDN); mpfr_mul_ui(q, al, n, MPFR_RNDN); mpfr_sub(top, top, q, MPFR_RNDN);
    if (part) mpfr_neg(top, top, MPFR_RNDN);
    int ts = part == 2 && 2 * AL < 60 * L;
    for (int i = ts ? -4 * 24 : -108; i <= 6 * 24; i++) {
      if (ts && i > 4 * 24) break;
      mpfr_set_d(s, i / 24., MPFR_RNDN); mpfr_neg(q, s, MPFR_RNDN); mpfr_exp(q, q, MPFR_RNDN);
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
    if (below && !Y) break; /* J comes from B alone */
  }
  mpfr_mul_ui(pi, pi, 24, MPFR_RNDN);
  mpfr_div(f, Y ? Zr : Zi, pi, MPFR_RNDN); mpfr_div(d, Y ? Wr : Wi, pi, MPFR_RNDN);
  if (Y) mpfr_neg(f, f, MPFR_RNDN);
  mpfr_abs(d, d, MPFR_RNDN);
  mpfr_clears(pi, al, be, u, v, du, dv, q, s, top, g, h, E, one_, Zr, Zi, Wr, Wi, (mpfr_ptr)0);
  for (int i = 0; i < 10; i++) mpfr_clear(t[i]);
}
/* MPFR's own, for n < 2 and for the comparison */
static void own(mpfr_t f, mpfr_t d, int Y, unsigned n, const mpfr_t x) {
  mpfr_t g; mpfr_init2(g, 200);
  (Y ? mpfr_yn : mpfr_jn)(f, n, x, MPFR_RNDN); (Y ? mpfr_yn : mpfr_jn)(g, n + 1, x, MPFR_RNDN);
  mpfr_mul(g, g, x, MPFR_RNDN); mpfr_mul_ui(d, f, n, MPFR_RNDN); mpfr_sub(d, d, g, MPFR_RNDN); mpfr_abs(d, d, MPFR_RNDN);
  mpfr_clear(g);
}

static mpfr_t cx, cz, cw, cd;
static int self(void) {
  static const double X[] = {0x1p-149, 1e-20, .3, 1.7, 2, 5, 9.9, 16, 16.1, 17, 30, 64, 100, 150.5, 1000, 1.5e4, 1e8, 3e38};
  static const unsigned N[] = {2, 3, 7, 16, 17, 64, 101, 150};
  int bad = 0;
  for (size_t i = 0; i < sizeof X / sizeof *X; i++) for (size_t j = 0; j < sizeof N / sizeof *N; j++) for (int Y = 0; Y < 2; Y++) {
    mpfr_set_d(cx, X[i], MPFR_RNDN); own(cz, D, Y, N[j], cx); bessel(cw, cd, Y, N[j], cx);
    mpfr_t s; mpfr_init2(s, 200); mpfr_abs(s, cz, MPFR_RNDN); mpfr_add(s, s, D, MPFR_RNDN);
    mpfr_sub(cw, cw, cz, MPFR_RNDN); mpfr_div(cw, cw, s, MPFR_RNDN); mpfr_sub(cd, cd, D, MPFR_RNDN); mpfr_div(cd, cd, s, MPFR_RNDN);
    double a = fabs(mpfr_get_d(cw, MPFR_RNDN)), b = fabs(mpfr_get_d(cd, MPFR_RNDN));
    if (!(a < 0x1p-50 && b < 0x1p-40)) { printf("self: %c_%u(%g): %.3g %.3g\n", "JY"[Y], N[j], X[i], a, b); bad++; }
    mpfr_clear(s);
  }
  return bad;
}

static void check(int Y, int32_t n, double a) {
  volatile float x = (float)a;
  if (!(x != 0 && isfinite(x)) || (Y && x < 0)) return;
  unsigned m = n < 0 ? 0u - (unsigned)n : (unsigned)n;
  mpfr_set_d(cx, fabs(x), MPFR_RNDN); (m < 2 ? own : bessel)(cz, D, Y, m, cx);
  if ((m & 1) && (n < 0) != (x < 0)) mpfr_neg(cz, cz, MPFR_RNDN);
  double s = ((double)fabsf(x) - m) * ((double)fabsf(x) + m), q = (double)m * m;
  wk = m < 2 ? 0 : s >= 64 && s * s * s >= 100 * q * q ? 1 : m < 16 ? 2 : s < 0 && -s * s * s >= 16 * q * q ? 3 : 4;
  if (Y) EXT_MODES(volatile float y = mathri_ynf_p0k(n, x); fesetround(FE_TONEAREST); one("mathri_ynf_p0k", ext_m, n, x, y, cz))
  else EXT_MODES(volatile float y = mathri_jnf_p0k(n, x); fesetround(FE_TONEAREST); one("mathri_jnf_p0k", ext_m, n, x, y, cz))
}
static void both(int32_t n, double x) { check(0, n, x); check(0, n, -x); check(1, n, x); if (n != INT32_MIN) { check(0, -n, x); check(1, -n, x); } }
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static uint32_t order(double lo, double hi) { return (uint32_t)(lo * pow(hi / lo, unit())); }
static int32_t signed_(uint32_t n) { return ext_next() & 1 || n > INT32_MAX ? (int32_t)(0u - n) : (int32_t)n; }

/* an order of one sort and an x of another, for the vector forms */
static void any(int32_t *n, float *x) {
  uint32_t m = 0; float v = 0;
  switch (ext_next() % 6) {
  case 0: m = (uint32_t)(ext_next() % 20); v = (float)(40 * unit()); break;
  case 1: m = order(1, 0x1p31); v = (float)(m * (2 * unit())); break;
  case 2: if (!osc_point(ext_next, (int)(ext_next() & 3), (int)(ext_next() & 1), 0, &m, &v)) m = 0; break;
  case 3: if (!trn_point(ext_next, (int)(ext_next() % 6), 0, &m, &v)) m = 0; break;
  case 4: m = (uint32_t)ext_next(); v = ext_f32((uint32_t)ext_next()); break;
  default: { static const float V[] = {0.f, -0.f, INFINITY, -INFINITY, NAN, 0x1p-149f, 0x1.fffffep127f, 1.f};
             static const uint32_t M[] = {0, 1, 2, 3, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe};
             m = M[ext_next() & 7]; v = V[ext_next() & 7]; *n = (int32_t)m; *x = v; return; }
  }
  *n = m > INT32_MAX ? (int32_t)m : signed_(m); *x = v;
}
#define SAME(fn, L, n) do { \
    for (long i = 0; i < (n); i++) { \
      mathri_f32x##L a, y; mathri_i32x##L k; volatile float s[L], w[L]; volatile int32_t o[L]; \
      for (int j = 0; j < L; j++) { int32_t p; float q; any(&p, &q); k[j] = o[j] = p; a[j] = s[j] = q; } \
      EXT_MODES(y = fn##_x##L(k, a); for (int j = 0; j < L; j++) w[j] = fn(o[j], s[j]); fesetround(FE_TONEAREST); \
                for (int j = 0; j < L; j++) ext_same(#fn, L, ext_m, o[j], s[j], y[j], w[j]);) \
    } \
  } while (0)

int main(int argc, char **argv) {
  long scale = argc > 1 ? atol(argv[1]) : 1;
  mpfr_set_emin(mpfr_get_emin_min()); mpfr_set_emax(mpfr_get_emax_max());
  mpfr_init2(cx, 64); mpfr_inits2(200, cz, cw, cd, D, Sr, Si, Tr, Ti, (mpfr_ptr)0);
  if (self()) return 1;
  uint32_t m; float x;
  /* the aimed points of the oscillating and the transition region */
  for (long i = 0; i < 40 * scale; i++) for (int Y = 0; Y < 2; Y++) {
    for (int w = 0; w < 4; w++) for (int z = 0; z < 2; z++) if (osc_point(ext_next, w, z, Y, &m, &x) && m <= 0x80000000u) check(Y, signed_(m), x);
    for (int w = 0; w < 6; w++) if (trn_point(ext_next, w, Y, &m, &x) && m <= 0x80000000u) check(Y, signed_(m), x);
  }
  for (long i = 0; i < 300 * scale; i++) {
    double n = order(16, 0x1p31), S = pow(16, 1 / 3. + unit() * unit()) * (1 + 0x1p-20 * unit());
    /* below the turning point: from the edge on, where the results underflow and overflow, and anywhere */
    double s = 1 - S * pow(n, -2 / 3.);
    if (s > 0) { x = (float)(n * sqrt(s)); check(0, signed_((uint32_t)n), x); check(1, signed_((uint32_t)n), x); }
    double z = 1 - pow(1.5 * (60 + 60 * unit()) / n, 2 / 3.) * 0.7937;
    if (z > 0) { check(0, signed_((uint32_t)n), n * z); check(1, signed_((uint32_t)n), n * z); }
    check((int)(i & 1), signed_((uint32_t)n), n * unit());
    check((int)(i & 1), signed_(order(16, 200)), exp2(-10 + 17 * unit()));
    /* the rows, with their upper ends, and the orders 0 and 1 */
    int k = 2 + (int)(ext_next() % 14); double e = sqrt(k * k + fmax(64, cbrt(100. * k * k * k * k)));
    check((int)(i & 1), signed_((uint32_t)k), e * unit()); check((int)(i & 1), signed_((uint32_t)k), e * (1 + (unit() - .5) * 0x1p-20));
    check((int)(i & 1), signed_((uint32_t)k), exp2(-149 + 153 * unit()));
    both((int)(ext_next() % 2), exp2(-149 + 277 * unit())); both((int)(ext_next() % 2), 30 * unit());
    /* every float, and every n */
    check((int)(i & 1), (int32_t)ext_next(), ext_f32((uint32_t)ext_next())); check((int)(i & 1), signed_(order(1, 0x1p31)), ext_f32((uint32_t)ext_next()));
  }
  /* the ends of n and of x */
  static const int32_t N[] = {0, 1, 2, 3, 15, 16, 17, 1000, 65536, 2147483646, INT32_MAX, INT32_MIN};
  static const float V[] = {0x1p-149f, 0x1.8p-148f, 0x1.fffffcp-127f, 0x1p-126f, 0x1p-75f, 1e-10f, .5f, 1.f, 2.f, 16.f, 24.5f, 1000.f, 0x1p24f, 0x1.fffffep30f, 0x1p31f, 0x1.000002p31f,
                            0x1.00002p31f, 0x1.00004p31f, 0x1.0001p31f, 0x1.001p31f, 0x1p32f, 0x1p62f, 0x1.fffffep127f};
  for (size_t i = 0; i < sizeof N / sizeof *N; i++) for (size_t j = 0; j < sizeof V / sizeof *V; j++) both(N[i], V[j]);
  for (size_t i = 0; i < sizeof N / sizeof *N; i++) for (int t = -1; t <= 1; t += 2) {
    int32_t n = t < 0 ? (int32_t)(0u - (uint32_t)N[i]) : N[i];
    int odd = n & 1; float z = odd && n < 0 ? -0.f : 0.f, y = odd ? -z : 0.f; /* the zeros for x > 0 and x < 0 */
    EXT_BITS(mathri_jnf_p0k(n, 0.f), n ? z : 1.f); EXT_BITS(mathri_jnf_p0k(n, -0.f), n ? y : 1.f);
    EXT_BITS(mathri_jnf_p0k(n, INFINITY), z); EXT_BITS(mathri_jnf_p0k(n, -INFINITY), y); EXT_BITS(mathri_jnf_p0k(n, NAN), NAN);
    float w = odd && n < 0 ? INFINITY : -INFINITY;
    EXT_BITS(mathri_ynf_p0k(n, 0.f), w); EXT_BITS(mathri_ynf_p0k(n, -0.f), w); EXT_BITS(mathri_ynf_p0k(n, INFINITY), 0.f);
    EXT_BITS(mathri_ynf_p0k(n, -INFINITY), NAN); EXT_BITS(mathri_ynf_p0k(n, NAN), NAN);
    EXT_BITS(mathri_ynf_p0k(n, -0x1p-149f), NAN); EXT_BITS(mathri_ynf_p0k(n, -1.f), NAN); EXT_BITS(mathri_ynf_p0k(n, -0x1.fffffep127f), NAN);
  }
  SAME(mathri_jnf_p0k, 4, 4000 * scale); SAME(mathri_jnf_p0k, 8, 2000 * scale); SAME(mathri_jnf_p0k, 16, 1000 * scale);
  SAME(mathri_ynf_p0k, 4, 4000 * scale); SAME(mathri_ynf_p0k, 8, 2000 * scale); SAME(mathri_ynf_p0k, 16, 1000 * scale);
  static const char *const R[] = {"|n| < 2", "oscillating", "rows", "exponential", "turning point"};
  for (int k = 0; k < 5; k++) printf("worst, of the bound: J %.4f, Y %.4f (%s)\n", worst[0][k], worst[1][k], R[k]);
  return ext_done();
}
