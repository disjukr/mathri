/* Si(x) = ∫₀ˣ sin(t)/t dt and Ci(x) = γ + ln x + ∫₀ˣ (cos(t) - 1)/t dt in MPFR, for x > 0 and to more than 200 bits:
 * their series up to 250; beyond, the asymptotic series of f and g, whose least term is below e^-250, in
 * Si = π/2 - f cos x - g sin x and Ci = f sin x - g cos x. */
#ifndef MATHRI_TESTS_REF_SICI_H
#define MATHRI_TESTS_REF_SICI_H
#include <mpfr.h>

static void ref_sici(int ci, mpfr_t y, const mpfr_t x) {
  mpfr_t a, p, s, t, f, g;
  if (mpfr_cmp_ui(x, 250) <= 0) {
    mpfr_prec_t prec = 1200; /* the terms are below e^250 = 2^361, and the result above 2^-200 */
    mpfr_inits2(prec, a, p, s, t, (mpfr_ptr)0);
    mpfr_sqr(a, x, MPFR_RNDN);
    if (ci) mpfr_set_ui(p, 1, MPFR_RNDN); else mpfr_set(p, x, MPFR_RNDN);
    if (ci) { mpfr_log(s, x, MPFR_RNDN); mpfr_const_euler(t, MPFR_RNDN); mpfr_add(s, s, t, MPFR_RNDN); }
    else mpfr_set(s, x, MPFR_RNDN);
    for (unsigned long n = ci ? 2 : 3;; n += 2) { /* p = ± xⁿ/n! */
      mpfr_mul(p, p, a, MPFR_RNDN);
      mpfr_div_ui(p, p, n * (n - 1), MPFR_RNDN);
      mpfr_neg(p, p, MPFR_RNDN);
      mpfr_div_ui(t, p, n, MPFR_RNDN);
      mpfr_add(s, s, t, MPFR_RNDN);
      if (mpfr_cmp_ui(a, n * n / 4) < 0 && (mpfr_zero_p(t) || mpfr_get_exp(t) < mpfr_get_exp(s) - 600)) break;
    }
    mpfr_set(y, s, MPFR_RNDN);
    mpfr_clears(a, p, s, t, (mpfr_ptr)0);
    return;
  }
  mpfr_inits2(500, a, p, s, t, f, g, (mpfr_ptr)0);
  mpfr_ui_div(a, 1, x, MPFR_RNDN);
  mpfr_set(p, a, MPFR_RNDN); /* ± n!/x^(n+1) */
  mpfr_set(f, a, MPFR_RNDN);
  mpfr_set_zero(g, 1);
  for (unsigned long n = 1; mpfr_cmp_ui(x, n) > 0 && mpfr_get_exp(p) > mpfr_get_exp(a) - 420; n++) {
    mpfr_mul(p, p, a, MPFR_RNDN);
    mpfr_mul_ui(p, p, n, MPFR_RNDN);
    if (n % 2 == 0) mpfr_neg(p, p, MPFR_RNDN);
    mpfr_add(n % 2 ? g : f, n % 2 ? g : f, p, MPFR_RNDN);
  }
  mpfr_sin_cos(s, t, x, MPFR_RNDN);
  if (ci) {
    mpfr_mul(f, f, s, MPFR_RNDN);
    mpfr_mul(g, g, t, MPFR_RNDN);
    mpfr_sub(y, f, g, MPFR_RNDN);
  } else {
    mpfr_mul(f, f, t, MPFR_RNDN);
    mpfr_mul(g, g, s, MPFR_RNDN);
    mpfr_add(f, f, g, MPFR_RNDN);
    mpfr_const_pi(t, MPFR_RNDN);
    mpfr_div_2ui(t, t, 1, MPFR_RNDN);
    mpfr_sub(y, t, f, MPFR_RNDN);
  }
  mpfr_clears(a, p, s, t, f, g, (mpfr_ptr)0);
}

#endif
