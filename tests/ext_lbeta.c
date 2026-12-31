/* lbetaf and lbeta, log B(a, b) = log(Gamma(a) Gamma(b)/Gamma(a + b)), against MPFR (tests/ext.h), with a check of the
   reference by B(a + 1, b) = B(a, b) a/(a + b). */
#include "ext.h"

/* The size of the logarithms, at most 2^11 max(a, b), costs that many bits. */
static void ref(mpfr_t y, const mpfr_t a, const mpfr_t b) {
  mpfr_t s, t, u;
  long e = mpfr_get_exp(a) > mpfr_get_exp(b) ? mpfr_get_exp(a) : mpfr_get_exp(b);
  mpfr_inits2(200 + (e > 0 ? e : 0), s, t, u, (mpfr_ptr)0);
  mpfr_add(s, a, b, MPFR_RNDN);
  mpfr_lngamma(s, s, MPFR_RNDN);
  mpfr_lngamma(t, a, MPFR_RNDN);
  mpfr_lngamma(u, b, MPFR_RNDN);
  mpfr_sub(t, t, s, MPFR_RNDN);
  mpfr_add(y, t, u, MPFR_RNDN);
  mpfr_clears(s, t, u, (mpfr_ptr)0);
}

static double worst[2], worst_a[2], worst_b[2];

/* An ulp or a fixed error, 2^-53 in binary64 and 2^-51 in binary32, whichever is larger: the stronger bound of docs/lbeta.md. */
static void one(int bits, int p, double a, double b) {
  const char *name = bits == 32 ? "lbetaf" : "lbeta";
  mpfr_t x, y, v, d;
  mpfr_inits2(64, x, y, (mpfr_ptr)0);
  mpfr_inits2(200, v, d, (mpfr_ptr)0);
  mpfr_set_d(x, a, MPFR_RNDN); mpfr_set_d(y, b, MPFR_RNDN);
  ref(v, x, y);
  volatile double va = a, vb = b;
  for (int m = 0; m < 4; m++) {
    fesetround(ext_modes[m]);
    volatile double r = bits == 32 ? (double)(p ? mathri_lbetaf_p1k((float)va, (float)vb) : mathri_lbetaf_p0k((float)va, (float)vb))
                                   : p ? mathri_lbeta_p1k(va, vb) : mathri_lbeta_p0k(va, vb);
    fesetround(FE_TONEAREST);
    if (!isfinite(ext_round(bits, v, MPFR_RNDN))) { ext_one(name, bits, p, m, a, b, r, v); continue; }
    ext_n++;
    long e = mpfr_zero_p(v) ? -100000 : (long)mpfr_get_exp(v) - (bits == 32 ? 24 : 53), lo = bits == 32 ? -51 : -53;
    if (e < lo) e = lo;
    mpfr_sub_d(d, v, r, MPFR_RNDN);
    mpfr_div_2si(d, d, e, MPFR_RNDN);
    double err = isfinite(r) ? fabs(mpfr_get_d(d, MPFR_RNDA)) : INFINITY;
    int k = bits == 64;
    if (m == 0 && err > worst[k]) { worst[k] = err; worst_a[k] = a; worst_b[k] = b; }
    if (!(err <= ldexp(1, p)) && ext_nbad++ < 40)
      printf("BAD %s %s: (%a, %a) gives %a, error %.4g\n", name, ext_mname[m], a, b, r, err);
  }
  mpfr_clears(x, y, v, d, (mpfr_ptr)0);
}
static void box(int bits, double l1, double h1, double l2, double h2, long n) {
  for (long i = 0; i < n; i++) {
    double a = ext_input(bits, i, l1, h1), b = ext_input(bits, i < 2 ? i : 2 + (long)(ext_next() >> 2), l2, h2);
    if (i & 1) one(bits, 0, a, b); else one(bits, 0, b, a);
  }
}

/* The b next to the zero of log B(a, b), and its neighbours; log B falls in b. */
static void zero(double a) {
  int64_t lo = ext_ord(64, 0x1p-1000), hi = ext_ord(64, 0x1p1000);
  while (hi - lo > 1) {
    int64_t c = lo + (hi - lo) / 2;
    if (mathri_lbeta_p0k(a, ext_unord(64, c)) > 0) lo = c; else hi = c;
  }
  for (int64_t k = lo - 3; k <= lo + 4; k++) one(64, 0, a, ext_unord(64, k));
  for (int s = 8; s < 48; s += 10) { one(64, 0, a, ext_unord(64, lo + ((int64_t)1 << s))); one(64, 0, ext_unord(64, lo - ((int64_t)1 << s)), a); }
  float fa = (float)a;
  if (fa >= 0x1p-120f && fa <= 0x1p120f) {
    int64_t f = ext_ord(32, (float)ext_unord(64, lo));
    for (int64_t k = f - 2; k <= f + 2; k++) if (k > 0 && k < 0x7f800000) one(32, 0, fa, ext_unord(32, k));
  }
}

static void reference(void) {
  mpfr_t a, b, a1, u, v;
  mpfr_inits2(300, a, b, a1, u, v, (mpfr_ptr)0);
  for (int i = 0; i < 1000; i++) {
    mpfr_set_d(a, ext_input(64, i, 0x1p-20, 300), MPFR_RNDN);
    mpfr_set_d(b, ext_input(64, 2 + (long)(ext_next() >> 2), 0x1p-20, 300), MPFR_RNDN);
    mpfr_add_ui(a1, a, 1, MPFR_RNDN);
    ref(u, a, b);
    ref(v, a1, b);
    mpfr_sub(v, v, u, MPFR_RNDN);
    mpfr_div(u, b, a, MPFR_RNDN);
    mpfr_log1p(u, u, MPFR_RNDN);
    mpfr_add(v, v, u, MPFR_RNDN);
    ext_n++;
    if (fabs(mpfr_get_d(v, MPFR_RNDN)) > 0x1p-150 && ext_nbad++ < 40) printf("BAD reference\n");
  }
  mpfr_clears(a, b, a1, u, v, (mpfr_ptr)0);
}

int main(void) {
  const double inf = INFINITY, top = 0x1.fffffffffffffp1023, sub = 0x1p-1074;
  const float topf = 0x1.fffffep127f, subf = 0x1p-149f;
  reference();
  box(64, sub, top, sub, top, 30000);
  box(64, 0x1p-20, 20, 0x1p-20, 20, 40000);
  box(64, 0.5, 2, 0.5, 2, 20000);
  box(64, 15.9, 16.1, 0x1p-70, 40, 10000);         /* the bound of the asymptotic part */
  box(64, 16, 2000, 0x1p-10, 2000, 20000);
  box(64, 16, 0x1p60, 0x1p-70, 20, 20000);
  box(64, 0x1p60, top, 0x1p-70, 0x1p70, 20000);
  box(64, 0x1p-72, 0x1p-68, 0x1p-72, top, 20000);  /* the bound of the tiny b */
  box(64, sub, 0x1p-1000, sub, 1, 20000);
  box(64, 0x1p-203, 0x1p-197, 0x1p-203, 0x1p-120, 10000);
  box(64, 0x1p62, 0x1p66, 0x1p62, 0x1p200, 20000); /* the bound of the huge b */
  box(64, 0x1p1000, top, 0x1p1000, top, 20000);    /* overflow */
  box(32, subf, topf, subf, topf, 30000);
  box(32, 0x1p-20, 20, 0x1p-20, 20, 30000);
  box(32, 16, 0x1p60, 0x1p-30, 20, 20000);
  box(32, 0x1p100, topf, 0x1p100, topf, 10000);
  box(32, 0x1p-33, 0x1p-28, 0x1p-33, topf, 20000); /* the bound of the small b in binary32 */
  zero(1);
  zero(2);
  for (long i = 0; i < 1500; i++) zero(ext_input(64, i, 0x1p-60, 1));
  for (long i = 0; i < 1500; i++) zero(ext_input(64, i, 1, 64));
  for (long i = 0; i < 500; i++) zero(ext_input(64, i, 16, 0x1p100));
  for (long i = 0; i < 500; i++) { one(64, 1, ext_input(64, i, 0.1, 9), 1.5); one(32, 1, ext_input(32, i, 0.1, 9), 1.5); }
  for (int k = 0; k < 2; k++)
    printf("%s in RN: worst %.4f (ulp or 2^-%d) at (%a, %a)\n", k ? "lbeta_p0k" : "lbetaf_p0k", worst[k], k ? 53 : 51, worst_a[k], worst_b[k]);
#define T(a, b, w) EXT_BITS(mathri_lbeta_p0k(a, b), w); EXT_BITS(mathri_lbeta_p0k(b, a), w)
  T(0.0, 0.0, inf); T(-0.0, 0.0, inf); T(-0.0, sub, inf); T(top, -0.0, inf); T(1.0, 0.0, inf);
  T(inf, 0.0, NAN); T(-0.0, inf, NAN);
  T(inf, inf, -inf); T(inf, sub, -inf); T(top, inf, -inf); T(top, top, -inf);
  T(-1.5, 2.0, NAN); T(2.0, -sub, NAN); T(-inf, 2.0, NAN); T(inf, -inf, NAN); T(0.0, -1.0, NAN); T(-top, inf, NAN);
  T(NAN, 1.0, NAN); T(inf, NAN, NAN); T(0.0, NAN, NAN); T(NAN, -1.0, NAN);
#undef T
#define T(a, b, w) EXT_BITS(mathri_lbetaf_p0k(a, b), w); EXT_BITS(mathri_lbetaf_p0k(b, a), w)
  T(0.0f, 0.0f, inf); T(-0.0f, 0.0f, inf); T(-0.0f, subf, inf); T(topf, -0.0f, inf);
  T(INFINITY, 0.0f, NAN); T(-0.0f, INFINITY, NAN);
  T(INFINITY, INFINITY, -inf); T(INFINITY, subf, -inf); T(topf, INFINITY, -inf); T(topf, topf, -inf);
  T(-1.5f, 2.0f, NAN); T(-INFINITY, 2.0f, NAN); T(INFINITY, -INFINITY, NAN); T(0.0f, -1.0f, NAN); T(NAN, 1.0f, NAN); T(INFINITY, NAN, NAN);
  EXTSAME2_64(mathri_lbeta_p0k, 0x1p-1074, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000);
  EXTSAME2_64(mathri_lbeta_p0k, -1, 40, 0x1p-20, 40, 100000);
  EXTSAME2_32(mathri_lbetaf_p0k, 0x1p-149, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 100000);
  EXTSAME2_32(mathri_lbetaf_p0k, -1, 40, 0x1p-20, 40, 100000);
  return ext_done();
}
