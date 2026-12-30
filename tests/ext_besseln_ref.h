/* J_n(x) and Y_n(x) for tests/ext_besseln.c and tests/ext_besseln64.c. From n = 2 on, Sommerfeld's integral (DLMF 10.9.18),
 *   J_n(x) + i Y_n(x) = 1/(pi i) (integral from -inf to inf + pi i of exp(x sinh w - n w) dw),
 * by double exponential sums on two paths from the saddle point, w = i acos(n/x) or w = acosh(n/x), on which the exponential only
 * decreases: a few hundred points for every n and x. For n = 0, 1 it is MPFR's own.
 *
 * Define before: BESSELN_STEPS steps for one unit of the double exponential, BESSELN_BITS bits beyond those of a large x, and the sums
 * end at e^-BESSELN_CUT of the peak. */
#ifndef MATHRI_TESTS_EXT_BESSELN_REF_H
#define MATHRI_TESTS_EXT_BESSELN_REF_H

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
  if (mpfr_cmp_si(a, -BESSELN_CUT) < 0) return 0;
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
  long P = BESSELN_BITS + (mpfr_get_exp(x) > 0 ? mpfr_get_exp(x) : 0);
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
    for (int i = ts ? -4 * BESSELN_STEPS : -9 * BESSELN_STEPS / 2; i <= 6 * BESSELN_STEPS; i++) {
      if (ts && i > 4 * BESSELN_STEPS) break;
      mpfr_set_d(s, i / (double)BESSELN_STEPS, MPFR_RNDN); mpfr_neg(q, s, MPFR_RNDN); mpfr_exp(q, q, MPFR_RNDN);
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
  mpfr_mul_ui(pi, pi, BESSELN_STEPS, MPFR_RNDN);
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

#endif
