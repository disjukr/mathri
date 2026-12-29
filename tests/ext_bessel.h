/* What tests/ext_besselin.c and tests/ext_besselk.c share: the references for I_n and K_n, n = 0, 1, 2,
 * and `ext_parts`, which runs the parts of a test in processes of their own.
 *
 * Both references are right to 2^-110 relatively, for binary32 and binary64 alike, and are never
 * rounded to the format to be compared: the error in ulps is of the exact result, so that no rounding
 * boundary needs more bits. */
#ifndef MATHRI_TESTS_EXT_BESSEL_H
#define MATHRI_TESTS_EXT_BESSEL_H
#include <sys/wait.h>
#include <unistd.h>

#include "ext.h"

/* s = Sum (sg)^k (4n^2-1^2)(4n^2-3^2)...(4n^2-(2k-1)^2)/(k! (8a)^k), up to the first term below 2^-135 (DLMF 10.40.1 and
 * 10.40.2). For K_n the rest is below the first term left out; for I_n it is below (8+N)/binom(N-1/2, N) of it, about
 * 2^9, and e^(-7a/4) more. The terms fall to about e^(-2a) and then grow: where they do not reach 2^-135 (a < 47),
 * NaN, which no comparison accepts. */
static void ref_asy(mpfr_t s, const mpfr_t a, int n, int sg) {
  mpfr_t t;
  mpfr_init2(t, mpfr_get_prec(s));
  mpfr_set_ui(t, 1, MPFR_RNDN);
  mpfr_set_ui(s, 1, MPFR_RNDN);
  for (long k = 1; ; k++) {
    if (k == 200) { mpfr_set_nan(s); break; }
    mpfr_mul_si(t, t, sg * (4L * n * n - (2 * k - 1) * (2 * k - 1)), MPFR_RNDN);
    mpfr_div_ui(t, t, 8 * (unsigned long)k, MPFR_RNDN);
    mpfr_div(t, t, a, MPFR_RNDN);
    if (mpfr_zero_p(t) || mpfr_get_exp(t) < -135) break;
    mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_clear(t);
}

/* e^(-|x|) I_n(x) if sc, else I_n(x): the series up to `lim`, the asymptotic one above. */
static void ref_i_at(mpfr_t y, const mpfr_t x, int n, int sc, unsigned long lim) {
  mpfr_t a, s, t, u;
  mpfr_inits2(170, a, s, t, u, (mpfr_ptr)0);
  mpfr_abs(a, x, MPFR_RNDN);
  if (mpfr_cmp_ui(a, lim) <= 0) {
    /* t = (a/2)^(2k+n)/(k! (k+n)!), all positive */
    mpfr_div_2ui(t, a, 1, MPFR_RNDN);
    mpfr_sqr(u, t, MPFR_RNDN);
    mpfr_pow_ui(t, t, (unsigned long)n, MPFR_RNDN);
    if (n == 2) mpfr_div_2ui(t, t, 1, MPFR_RNDN);
    mpfr_set(s, t, MPFR_RNDN);
    for (unsigned long k = 1; k < 1000 && !mpfr_zero_p(t); k++) {
      mpfr_mul(t, t, u, MPFR_RNDN);
      mpfr_div_ui(t, t, k * (k + (unsigned long)n), MPFR_RNDN);
      mpfr_add(s, s, t, MPFR_RNDN);
      if (mpfr_get_exp(t) < mpfr_get_exp(s) - 165 && mpfr_cmp_ui(a, k) < 0) break;
    }
    if (sc) {
      mpfr_neg(t, a, MPFR_RNDN);
      mpfr_exp(t, t, MPFR_RNDN);
      mpfr_mul(s, s, t, MPFR_RNDN);
    }
  } else {
    ref_asy(s, a, n, -1);
    mpfr_const_pi(t, MPFR_RNDN);
    mpfr_mul(t, t, a, MPFR_RNDN);
    mpfr_mul_2ui(t, t, 1, MPFR_RNDN);
    mpfr_rec_sqrt(t, t, MPFR_RNDN);
    mpfr_mul(s, s, t, MPFR_RNDN);
    if (!sc) {
      mpfr_exp(t, a, MPFR_RNDN);
      mpfr_mul(s, s, t, MPFR_RNDN);
    }
  }
  if (n == 1 && mpfr_signbit(x)) mpfr_neg(s, s, MPFR_RNDN);
  mpfr_set(y, s, MPFR_RNDN);
  mpfr_clears(a, s, t, u, (mpfr_ptr)0);
}
static void ref_i(mpfr_t y, const mpfr_t x, int n, int sc) { ref_i_at(y, x, n, sc, 60); }

/* e^x K_n(x) if sc, else K_n(x), x > 0; NaN below 0, +inf at 0. The series with log x (DLMF 10.31.1) up to `lim`, with
 * 3x bits more for its cancellation (its parts are about e^(2x) times the result), the asymptotic series above. */
static void ref_k_at(mpfr_t y, const mpfr_t x, int n, int sc, unsigned long lim) {
  mpfr_t s, t, u, h, w, q;
  if (mpfr_sgn(x) < 0) { mpfr_set_nan(y); return; }
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, 1); return; }
  if (mpfr_cmp_ui(x, lim) <= 0) {
    mpfr_prec_t p = 180 + 3 * (mpfr_prec_t)mpfr_get_ui(x, MPFR_RNDU);
    mpfr_inits2(p, s, t, u, h, w, q, (mpfr_ptr)0);
    mpfr_div_2ui(h, x, 1, MPFR_RNDN); /* h = x/2, u = h^2 */
    mpfr_sqr(u, h, MPFR_RNDN);
    /* w = -2 log h - 2 gamma + (H_k + H_(k+n)), t = h^(2k+n)/(k! (k+n)!) */
    mpfr_log(w, h, MPFR_RNDN);
    mpfr_const_euler(q, MPFR_RNDN);
    mpfr_add(w, w, q, MPFR_RNDN);
    mpfr_mul_si(w, w, -2, MPFR_RNDN);
    mpfr_pow_ui(t, h, (unsigned long)n, MPFR_RNDN);
    if (n == 2) mpfr_div_2ui(t, t, 1, MPFR_RNDN);
    for (int k = 1; k <= n; k++) {
      mpfr_set_ui(q, 1, MPFR_RNDN);
      mpfr_div_ui(q, q, (unsigned long)k, MPFR_RNDN);
      mpfr_add(w, w, q, MPFR_RNDN);
    }
    mpfr_set_zero(s, 1);
    for (unsigned long k = 0; k < 1000; k++) {
      mpfr_mul(q, t, w, MPFR_RNDN);
      mpfr_add(s, s, q, MPFR_RNDN);
      if (mpfr_zero_p(t) || (mpfr_get_exp(t) < -p && mpfr_cmp_ui(x, k) < 0)) break;
      mpfr_mul(t, t, u, MPFR_RNDN);
      mpfr_div_ui(t, t, (k + 1) * (k + 1 + (unsigned long)n), MPFR_RNDN);
      mpfr_set_ui(q, 2 * k + 2 + (unsigned long)n, MPFR_RNDN); /* 1/(k+1) + 1/(k+1+n) */
      mpfr_div_ui(q, q, (k + 1) * (k + 1 + (unsigned long)n), MPFR_RNDN);
      mpfr_add(w, w, q, MPFR_RNDN);
    }
    mpfr_div_2ui(s, s, 1, MPFR_RNDN);
    if (n == 1) { /* 1/(2h) - s */
      mpfr_ui_div(q, 1, x, MPFR_RNDN);
      mpfr_sub(s, q, s, MPFR_RNDN);
    } else if (n == 2) { /* 1/(2u) - 1/2 + s */
      mpfr_ui_div(q, 1, u, MPFR_RNDN);
      mpfr_sub_ui(q, q, 1, MPFR_RNDN);
      mpfr_div_2ui(q, q, 1, MPFR_RNDN);
      mpfr_add(s, q, s, MPFR_RNDN);
    }
    if (sc) {
      mpfr_exp(t, x, MPFR_RNDN);
      mpfr_mul(s, s, t, MPFR_RNDN);
    }
  } else {
    mpfr_inits2(170, s, t, u, h, w, q, (mpfr_ptr)0);
    ref_asy(s, x, n, 1);
    mpfr_const_pi(t, MPFR_RNDN); /* sqrt(pi/(2x)) */
    mpfr_div(t, t, x, MPFR_RNDN);
    mpfr_div_2ui(t, t, 1, MPFR_RNDN);
    mpfr_sqrt(t, t, MPFR_RNDN);
    mpfr_mul(s, s, t, MPFR_RNDN);
    if (!sc) {
      mpfr_neg(t, x, MPFR_RNDN);
      mpfr_exp(t, t, MPFR_RNDN);
      mpfr_mul(s, s, t, MPFR_RNDN);
    }
  }
  mpfr_set(y, s, MPFR_RNDN);
  mpfr_clears(s, t, u, h, w, q, (mpfr_ptr)0);
}
static void ref_k(mpfr_t y, const mpfr_t x, int n, int sc) { ref_k_at(y, x, n, sc, 50); }

/* The two series of a reference against each other, where both hold: within 2^-110. */
typedef void (*ref_at)(mpfr_t, const mpfr_t, int, int, unsigned long);
static void ref_check(const char *name, ref_at ref, int lo, int hi) {
  mpfr_t x, a, b;
  mpfr_inits2(170, x, a, b, (mpfr_ptr)0);
  for (int n = 0; n < 3; n++)
    for (int i = 0; i <= 100; i++) {
      mpfr_set_d(x, lo + (hi - lo) * (i / 100.0), MPFR_RNDN);
      ref(a, x, n, 1, 1000);
      ref(b, x, n, 1, 0);
      mpfr_sub(b, b, a, MPFR_RNDN);
      ext_n++;
      if (!mpfr_zero_p(b) && !(mpfr_number_p(b) && mpfr_get_exp(b) <= mpfr_get_exp(a) - 110) && ext_nbad++ < 40)
        printf("BAD reference %s, n = %d, x = %a: the two series differ by %g of the value\n", name, n, mpfr_get_d(x, MPFR_RNDN),
               mpfr_get_d(b, MPFR_RNDN) / mpfr_get_d(a, MPFR_RNDN));
    }
  mpfr_clears(x, a, b, (mpfr_ptr)0);
}

/* Runs each part in a process, 8 at once (the builds with and without FMA run at the same time), with random numbers of its
 * own, and adds up their results. A part that does not come to its end is a bad result. */
typedef void (*ext_part)(void);
static void ext_parts(const ext_part *f, int n) {
  int fd[2], left = 0, done = 0;
  fflush(stdout);
  if (pipe(fd)) { perror("pipe"); exit(2); }
  for (int i = 0; i < n || left; ) {
    if (i < n && left < 8) {
      pid_t p = fork();
      if (p < 0) { perror("fork"); exit(2); }
      if (p == 0) {
        ext_s += 0x632be59bd9b4e019u * (uint64_t)(i + 1);
        f[i]();
        fflush(stdout);
        long r[2] = {ext_n, ext_nbad};
        _exit(write(fd[1], r, sizeof r) != (ssize_t)sizeof r);
      }
      i++, left++;
    } else {
      int st;
      if (wait(&st) < 0) { perror("wait"); exit(2); }
      left--;
      if (WIFEXITED(st) && WEXITSTATUS(st) == 0) done++;
      else { ext_nbad++; printf("BAD a part ended with the status %d\n", st); }
    }
  }
  for (; done; done--) {
    long r[2];
    if (read(fd[0], r, sizeof r) != (ssize_t)sizeof r) { ext_nbad++; printf("BAD a part without a count\n"); break; }
    ext_n += r[0], ext_nbad += r[1];
  }
  close(fd[0]), close(fd[1]);
}
#define EXT_PARTS(...) do { \
    static const ext_part ext_f[] = {__VA_ARGS__}; ext_parts(ext_f, (int)(sizeof ext_f / sizeof *ext_f)); \
  } while (0)

/* The scalar form against the reference, the SPMD forms against the scalar one. */
#define EXT1S(bits, fn, ref, lo, hi, n) do { \
    EXT1(bits, fn, ref, 0, lo, hi, n); EXTSAME1_##bits(fn, lo, hi, (n) / 8); \
  } while (0)
#endif
