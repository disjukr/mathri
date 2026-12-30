/* jn_p0k(n, x) and yn_p0k(n, x) against MPFR (tests/ext.h), for n of int32_t. The reference is that of tests/ext_besseln_ref.h; `self`
 * compares its two ways.
 *
 * The promise is an error of at most ulp(f) + 2^-53 |x f'(x)|. */
#include "ext.h"
#define BESSELN_STEPS 32
#define BESSELN_BITS 260
#define BESSELN_CUT 110
#include "ext_besseln_ref.h"

static double worst[2][5]; /* of J and Y, by the region: the errors over their bound */
static int wk;
static mpfr_t D;           /* |x f'(x)| of the reference */
static void one(const char *name, int m, double n, double x, double y, const mpfr_t v) {
  ext_n++;
  double want = mpfr_get_d(v, MPFR_RNDN), err = 0;
  int ok;
  if (isnan(y)) ok = 0;
  else {
    mpfr_t d, u;
    mpfr_inits2(400, d, u, (mpfr_ptr)0);
    long e = mpfr_zero_p(v) ? -1074 : (long)mpfr_get_exp(v) - 53;
    mpfr_set_ui_2exp(u, 1, e < -1074 ? -1074 : e, MPFR_RNDN);
    mpfr_mul_2si(d, D, -53, MPFR_RNDN); mpfr_add(u, u, d, MPFR_RNDN);
    if (isinf(y)) { mpfr_abs(d, v, MPFR_RNDN); mpfr_add(d, d, u, MPFR_RNDN); ok = (y < 0) == (mpfr_sgn(v) < 0) && mpfr_cmp_d(d, 0x1.fffffffffffffp1023) > 0; }
    else {
      mpfr_sub_d(d, v, y, MPFR_RNDN); mpfr_div(d, d, u, MPFR_RNDN);
      err = fabs(mpfr_get_d(d, MPFR_RNDA)); ok = err <= 1;
      double *w = &worst[name[7] == 'y'][wk];
      if (m == 0 && err > *w) *w = err;
    }
    /* the sign of an underflow */
    if (y == 0 && !signbit(y) != (mpfr_sgn(v) > 0)) ok = 0;
    mpfr_clears(d, u, (mpfr_ptr)0);
  }
  if (!ok && ext_nbad++ < 40) printf("BAD %s %s: (%.0f, %a) gives %a, want %a (%.4g of the bound)\n", name, ext_mname[m], n, x, y, want, err);
}

static mpfr_t cx, cz, cw, cd;
static int self(void) {
  static const double X[] = {0x1p-1074, 1e-20, .3, 1.7, 2, 5, 9.9, 16, 16.1, 17, 30, 64, 100, 150.5, 1000, 1.5e4, 1e8, 1e300};
  static const unsigned N[] = {2, 3, 7, 16, 17, 64, 101, 150};
  int bad = 0;
  for (size_t i = 0; i < sizeof X / sizeof *X; i++) for (size_t j = 0; j < sizeof N / sizeof *N; j++) for (int Y = 0; Y < 2; Y++) {
    mpfr_set_d(cx, X[i], MPFR_RNDN); own(cz, D, Y, N[j], cx); bessel(cw, cd, Y, N[j], cx);
    mpfr_t s; mpfr_init2(s, 200); mpfr_abs(s, cz, MPFR_RNDN); mpfr_add(s, s, D, MPFR_RNDN);
    mpfr_sub(cw, cw, cz, MPFR_RNDN); mpfr_div(cw, cw, s, MPFR_RNDN); mpfr_sub(cd, cd, D, MPFR_RNDN); mpfr_div(cd, cd, s, MPFR_RNDN);
    double a = fabs(mpfr_get_d(cw, MPFR_RNDN)), b = fabs(mpfr_get_d(cd, MPFR_RNDN));
    if (!(a < 0x1p-70 && b < 0x1p-40)) { printf("self: %c_%u(%g): %.3g %.3g\n", "JY"[Y], N[j], X[i], a, b); bad++; }
    mpfr_clear(s);
  }
  return bad;
}

static void check(int Y, int32_t n, double a) {
  volatile double x = a;
  if (!(x != 0 && isfinite(x)) || (Y && x < 0)) return;
  unsigned m = n < 0 ? 0u - (unsigned)n : (unsigned)n;
  mpfr_set_d(cx, fabs(x), MPFR_RNDN); (m < 2 ? own : bessel)(cz, D, Y, m, cx);
  if ((m & 1) && (n < 0) != (x < 0)) mpfr_neg(cz, cz, MPFR_RNDN);
  double q = (double)m * m, z = fmin(fabs(x), 0x1p100), s = (z - m) * (z + m), w = -s / q;
  wk = m < 2 ? 0 : s >= 524.41 && s * s * s >= q * q / (.024 * .024) ? 1 : m < 16 ? 2 : s < 0 && w * w * w * q * (5 * w + 1) >= 511 ? 3 : 4;
  if (Y) EXT_MODES(volatile double y = mathri_yn_p0k(n, x); fesetround(FE_TONEAREST); one("mathri_yn_p0k", ext_m, n, x, y, cz))
  else EXT_MODES(volatile double y = mathri_jn_p0k(n, x); fesetround(FE_TONEAREST); one("mathri_jn_p0k", ext_m, n, x, y, cz))
}
static void both(int32_t n, double x) { check(0, n, x); check(0, n, -x); check(1, n, x); if (n != INT32_MIN) { check(0, -n, x); check(1, -n, x); } }
static double unit(void) { return (double)(ext_next() >> 11) * 0x1p-53; }
static uint32_t order(double lo, double hi) { return (uint32_t)(lo * pow(hi / lo, unit())); }
static int32_t signed_(uint32_t n) { return ext_next() & 1 || n > INT32_MAX ? (int32_t)(0u - n) : (int32_t)n; }
static double by(double x, int k) { return ext_f64(ext_b64(x) + (uint64_t)((int64_t)(ext_next() % (2 * (uint64_t)k + 1)) - k)); } /* x and its neighbours */

/* f, or x f', by the functions themselves: to find a zero */
static double at(int Y, int d, int32_t n, double x) {
  double f = Y ? mathri_yn_p0k(n, x) : mathri_jn_p0k(n, x);
  return d ? x * (Y ? mathri_yn_p0k(n - 1, x) : mathri_jn_p0k(n - 1, x)) - n * f : f;
}
/* next to a zero of f or of f' for x > n, where the bound is the least; 0 without one */
static double zero(int Y, int32_t n) {
  int d = (int)(ext_next() & 1);
  double c = pow(n, -2. / 3), x = n < 16 ? n * (1 + 6 * unit()) : n * (1 + c * unit() * (ext_next() & 1 ? 8 : 200));
  if (ext_next() % 3 == 0) x += exp(20 * unit());
  double w = 3.2 / sqrt((1 - n / x) * (1 + n / x) + c * .1), a = x, b = x, g = at(Y, d, n, x);
  int k = 0;
  for (; k < 60; k++) { b = a + w * .05 * (k + 1); if (g * at(Y, d, n, b) <= 0) break; }
  if (k == 60) return 0;
  for (k = 0; k < 80; k++) { double m = .5 * (a + b); if (m <= a || m >= b) break; if (g * at(Y, d, n, m) > 0) a = m; else b = m; }
  return by(a, 3);
}
/* for x < n, where |f| is monotone: next to where it passes a power of two, the bound being the least just below it; 0 without one */
static double power(int Y, int32_t n) {
  double z = 1 - pow(1.5 * 800 * pow(unit(), 2) / n, 2 / 3.) * .7937, a = n * (z > 0 ? z : unit()), f = fabs(at(Y, 0, n, a)), b, d = a * 0x1p-30;
  if (!(f > 0x1p-1000 && f < 0x1p1000)) return 0;
  double t = exp2(floor(log2(f)));
  do { d *= 2; b = Y ? a + d : a - d; if (!(b > 0 && b < n)) return 0; } while (fabs(at(Y, 0, n, b)) >= t);
  for (int k = 0; k < 80; k++) { double m = .5 * (a + b); if (m == a || m == b) break; if (fabs(at(Y, 0, n, m)) >= t) a = m; else b = m; }
  return by(b, 2);
}
/* near a border of two regions, n >= 2 */
static double border(int32_t n) {
  double q = (double)n * n;
  if (n < 16 || ext_next() & 1) { double r = fmax(22.9, cbrt(q / .024)); return by(sqrt(q + r * r), 1000); }
  double lo = 0, hi = 1;
  for (int j = 0; j < 60; j++) { double w = .5 * (lo + hi); if (w * w * w * q * (1 + 5 * w) > 511) hi = w; else lo = w; }
  return by(n * sqrt(1 - lo), 1000);
}

/* an order of one sort and an x of another, for the vector forms */
static void any(int32_t *n, double *x) {
  uint32_t m = 0; double v = 0;
  switch (ext_next() % 6) {
  case 0: m = (uint32_t)(ext_next() % 20); v = 40 * unit(); break;
  case 1: m = order(1, 0x1p31); v = m * (2 * unit()); break;
  case 2: m = order(2, 0x1p31); v = border((int32_t)m); break;
  case 3: m = order(16, 0x1p31); v = m * (1 + (unit() - .5) * 20 * pow(m, -2. / 3)); break;
  case 4: m = (uint32_t)ext_next(); v = ext_f64(ext_next()); break;
  default: { static const double V[] = {0., -0., INFINITY, -INFINITY, NAN, 0x1p-1074, 0x1.fffffffffffffp1023, 1.};
             static const uint32_t M[] = {0, 1, 2, 3, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe};
             m = M[ext_next() & 7]; v = V[ext_next() & 7]; *n = (int32_t)m; *x = v; return; }
  }
  *n = m > INT32_MAX ? (int32_t)m : signed_(m); *x = v;
}
#define SAME(fn, L, n) do { \
    for (long i = 0; i < (n); i++) { \
      mathri_f64x##L a, y; mathri_i32x##L k; volatile double s[L], w[L]; volatile int32_t o[L]; \
      for (int j = 0; j < L; j++) { int32_t p; double q; any(&p, &q); k[j] = o[j] = p; a[j] = s[j] = q; } \
      EXT_MODES(y = fn##_x##L(k, a); for (int j = 0; j < L; j++) w[j] = fn(o[j], s[j]); fesetround(FE_TONEAREST); \
                for (int j = 0; j < L; j++) ext_same(#fn, L, ext_m, o[j], s[j], y[j], w[j]);) \
    } \
  } while (0)

int main(int argc, char **argv) {
  long scale = argc > 1 ? atol(argv[1]) : 1;
  mpfr_set_emin(mpfr_get_emin_min()); mpfr_set_emax(mpfr_get_emax_max());
  mpfr_init2(cx, 64); mpfr_inits2(300, cz, cw, cd, D, Sr, Si, Tr, Ti, (mpfr_ptr)0);
  if (self()) return 1;
  for (long i = 0; i < 200 * scale; i++) {
    int32_t n = (int32_t)order(16, 0x1p31), k = 2 + (int32_t)(ext_next() % 14);
    int Y = (int)(i & 1);
    double x;
    /* the zeros of the functions and of their derivatives, and the borders of the regions */
    if ((x = zero(Y, n)) > 0) check(Y, signed_((uint32_t)n), x);
    if ((x = zero(Y, k)) > 0) check(Y, signed_((uint32_t)k), x);
    if ((x = power(Y, n)) > 0) check(Y, signed_((uint32_t)n), x);
    if ((x = power(Y, k)) > 0) check(Y, signed_((uint32_t)k), x);
    check(Y, signed_((uint32_t)n), border(n)); check(Y, signed_((uint32_t)k), border(k));
    /* about the turning point, and below it to where the results underflow and overflow */
    check(Y, signed_((uint32_t)n), n * (1 + (unit() - .5) * 20 * pow(n, -2. / 3)));
    double z = 1 - pow(1.5 * (600 + 200 * unit()) / n, 2 / 3.) * 0.7937;
    if (z > 0) check(Y, signed_((uint32_t)n), n * z);
    check(Y, signed_((uint32_t)n), n * unit()); check(Y, signed_(order(16, 400)), exp2(-10 + 18 * unit()));
    /* the rows, and the orders 0 and 1 */
    check(Y, signed_((uint32_t)k), 30 * unit()); check(Y, signed_((uint32_t)k), (Y ? .75 * k : .87 * k - .55) * (1 + 1e-3 * (unit() - .5)));
    check(Y, signed_((uint32_t)k), exp2(-1074 + 1080 * unit()));
    both((int)(ext_next() % 2), exp2(-1074 + 1100 * unit())); both((int)(ext_next() % 2), 30 * unit());
    /* every double, and every n */
    check(Y, (int32_t)ext_next(), ext_f64(ext_next())); check(Y, signed_(order(1, 0x1p31)), n + exp2(1023 * unit()));
  }
  /* the ends of n and of x */
  static const int32_t N[] = {0, 1, 2, 3, 15, 16, 17, 1000, 65536, 2147483646, INT32_MAX, INT32_MIN};
  static const double V[] = {0x1p-1074, 0x1.8p-1073, 0x1.ffffffffffffcp-1023, 0x1p-1022, 0x1p-537, 1e-10, .5, 1., 2., 16., 24.5, 1000., 0x1p24, 0x1.fffffep30, 0x1p31,
                             0x1.0000000000001p31, 0x1.00002p31, 0x1.0001p31, 0x1p32, 0x1p99, 0x1p100, 0x1.0000000000001p100, 0x1p500, 0x1p1000, 0x1.fffffffffffffp1023};
  for (size_t i = 0; i < sizeof N / sizeof *N; i++) for (size_t j = 0; j < sizeof V / sizeof *V; j++) both(N[i], V[j]);
  for (size_t i = 0; i < sizeof N / sizeof *N; i++) for (int t = -1; t <= 1; t += 2) {
    int32_t n = t < 0 ? (int32_t)(0u - (uint32_t)N[i]) : N[i];
    int odd = n & 1; double z = odd && n < 0 ? -0. : 0., y = odd ? -z : 0.; /* the zeros for x > 0 and x < 0 */
    EXT_BITS(mathri_jn_p0k(n, 0.), n ? z : 1.); EXT_BITS(mathri_jn_p0k(n, -0.), n ? y : 1.);
    EXT_BITS(mathri_jn_p0k(n, INFINITY), z); EXT_BITS(mathri_jn_p0k(n, -INFINITY), y); EXT_BITS(mathri_jn_p0k(n, NAN), NAN);
    double w = odd && n < 0 ? INFINITY : -INFINITY;
    EXT_BITS(mathri_yn_p0k(n, 0.), w); EXT_BITS(mathri_yn_p0k(n, -0.), w); EXT_BITS(mathri_yn_p0k(n, INFINITY), 0.);
    EXT_BITS(mathri_yn_p0k(n, -INFINITY), NAN); EXT_BITS(mathri_yn_p0k(n, NAN), NAN);
    EXT_BITS(mathri_yn_p0k(n, -0x1p-1074), NAN); EXT_BITS(mathri_yn_p0k(n, -1.), NAN); EXT_BITS(mathri_yn_p0k(n, -0x1.fffffffffffffp1023), NAN);
  }
  SAME(mathri_jn_p0k, 2, 4000 * scale); SAME(mathri_jn_p0k, 4, 2000 * scale); SAME(mathri_jn_p0k, 8, 1000 * scale);
  SAME(mathri_yn_p0k, 2, 4000 * scale); SAME(mathri_yn_p0k, 4, 2000 * scale); SAME(mathri_yn_p0k, 8, 1000 * scale);
  static const char *const R[] = {"|n| < 2", "oscillating", "n < 16", "exponential", "turning point"};
  for (int k = 0; k < 5; k++) printf("worst in RN, of the bound: J %.4f, Y %.4f (%s)\n", worst[0][k], worst[1][k], R[k]);
  return ext_done();
}
