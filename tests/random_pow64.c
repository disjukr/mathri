/* The pairs and the special results of binary64 pow, and with -DPOWR powr: on zeros, infinities,
 * x = 1, y = 0, NaN and the invalid cases, those of MPFR's mpfr_pow (C's Annex F) and mpfr_powr (IEEE 754's
 * powr). An infinity is also right where a value within 2^p ulp of x^y is beyond the largest finite one.
 * cr may fail in round-to-nearest (a NaN for finite arguments that are not special): counted apart.
 *
 * The pairs: random words; x a random word and y aimed at a result anywhere in 2^-1080 .. 2^1030
 * (overflow and underflow included); x < 0 with integer y, odd and even; x near 1 with large y
 * (|y| up to and past 2^64); small integers to integer powers (exact results); powers of two to
 * half-integer and integer powers (exact, also subnormal); r^(2^k)·2^(2^k·d) to the powers n/2^k
 * (exact results and midpoints); subnormal x; the special words; and, given CORE-MATH's pow.wc as
 * the second argument, its hard pairs.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_pow64 N THREADS [FILE]
 * Build: tools/checklib.py (onepass).
 */
#define MAY_FAIL
#define ARGS2
#define INF_OK
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static double unif(void) { return unif_in(&st, 0, 1); }
static void check(T x, T y);

/* A random positive finite word other than 1. */
static double rpos(void) {
  for (;;) {
    double x = of_bits(rnd64() % 0x7ff0000000000000u);
    if (x != 1 && x != 0) return x;
  }
}

#ifdef POWR
#define MPOW mpfr_powr
#else
#define MPOW mpfr_pow
#endif

/* powr is NaN on a NaN argument (C's F.10.4.7 and IEEE 754's 9.2.1 give powr(+1, y) = 1 for finite y only),
 * where mpfr_powr follows pow (powr(+1, NaN) = 1). */
static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)a;
#ifdef POWR
  if (isnan(a->x) || isnan(a->y)) { mpfr_set_nan(s); return 0; }
#endif
  return MPOW(s, x, y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->x == 0 || a->y == 0 || a->x == 1 || isinf(a->x) || isinf(a->y) || isnan(a->x) || isnan(a->y) ? S_RN : S_NONE;
}

static void pairs(long n, const char *file) {
  for (long i = 0; i < n; i++) check(of_bits(rnd64()), of_bits(rnd64()));
  /* y aimed at x^y = 2^t, t in [-1080, 1030] */
  for (long i = 0; i < n; i++) {
    double x = rpos();
    double t = -1080 + 2110 * unif();
    double y = t / log2(x);
    check(x, y);
    check(x, of_bits(bits(y) + 1));
  }
  /* x < 0, integer y: odd and even */
  for (long i = 0; i < n; i++) {
    double x = rpos();
    double t = -1080 + 2110 * unif();
    double yy = rint(t / log2(x));
    if (fabs(yy) > 0x1p53 || yy == 0) continue;
    check(-x, yy);
    check(-x, yy + (yy > 0 ? -1 : 1));
  }
  /* x near 1, large y, past 2^64 too */
  for (long i = 0; i < n; i++) {
    int k = (int)(rnd64() % 64) - 32;
    double x = of_bits(0x3ff0000000000000u + k);
    double t = -1080 + 2110 * unif();
    double y = t / log2(x);
    if (k != 0) {
      check(x, y);
      check(-x, rint(y));
      check(x, ldexp(y, (int)(rnd64() % 16)));
    }
  }
  /* small integers to integer powers: exact results */
  for (long i = 0; i < n / 8; i++) {
    int a = (int)(rnd64() % 2000) + 2, m = (int)(rnd64() % 90) + 1;
    double x = (double)(rnd64() & 1 ? -a : a);
    check(x, (double)m);
    check(x, (double)-m);
    check(1.0 / x, (double)m);
  }
  /* powers of two: exact, subnormal ones included */
  for (int e = -1074; e <= 1023; e += 3)
    for (int m = -300; m <= 300; m += 7) {
      check(ldexp(1, e), (double)m);
      check(ldexp(1, e), (double)m / 2);
      check(ldexp(1, e), (double)m / 4);
    }
  /* exact results and midpoints: x = r^(2^k)·2^(2^k·d), y = n/2^k, x^y = r^n·2^(n·d) (the exact
     path of _cr; r^n above 2^53 or subnormal gives a midpoint) */
  for (uint64_t r = 3; r < 200; r += 2)
    for (int k = 0; k <= 5; k++) {
      uint64_t R = r;
      int ok = 1;
      for (int i = 0; i < k && ok; i++) {
        if (R >= 1u << 27) ok = 0;
        else R *= R;
      }
      if (!ok || R >= (uint64_t)1 << 53) continue;
      for (int nn = 1; nn <= 34; nn++) {
        if (k > 0 && nn % 2 == 0) continue;
        double lm = nn * log2((double)r);
        if (lm >= 54) break;
        for (int d = -1100; d <= 1100; d += 1 + (int)(rnd64() % 23)) {
          long ex = (long)d << k;
          if (ex < -1074 || ex > 1023 - 53) continue;
          double x = ldexp((double)R, (int)ex), y = (double)nn / (1 << k);
          check(x, y);
          check(x, -y);
        }
      }
    }
  /* subnormal x */
  for (long i = 0; i < n; i++) {
    double x = of_bits(rnd64() & 0x000fffffffffffffu);
    check(x, -1.5 + 3 * unif());
    check(x, (-1 + 2 * unif()) * 0x1p-4);
  }
  static const uint64_t sp[] = {
      0, 0x8000000000000000, 1, 0x8000000000000001, 0x000fffffffffffff, 0x0010000000000000,
      0x3ff0000000000000, 0xbff0000000000000, 0x3ff0000000000001, 0x3fefffffffffffff,
      0xbfefffffffffffff, 0x4000000000000000, 0xc000000000000000, 0x3fe0000000000000,
      0xbfe0000000000000, 0x3ff8000000000000, 0xbff8000000000000, 0x4008000000000000,
      0xc008000000000000, 0x4330000000000000, 0x4330000000000001, 0x4340000000000000,
      0xc330000000000001, 0x43efffffffffffff, 0x43f0000000000000, 0xc3f0000000000000,
      0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000,
      0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001, 0x7ff7ffffffffffff};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(of_bits(sp[i]), of_bits(sp[j]));
  /* the hard pairs of CORE-MATH's pow.wc, both signs of y, given as the second argument */
  if (file) {
    FILE *in = fopen(file, "r");
    if (!in) { perror(file); exit(2); }
    char line[512];
    while (fgets(line, sizeof line, in)) {
      char *h = strchr(line, '#');
      if (h) *h = 0;
      char *c = strchr(line, ',');
      if (!c) continue;
      *c = 0;
      char *e1, *e2;
      double x = strtod(line, &e1), y = strtod(c + 1, &e2);
      if (e1 == line || e2 == c + 1) continue;
      check(x, y);
      check(x, -y);
      check(-x, y);
    }
    fclose(in);
  }
}

#include "onepass_run.h"
