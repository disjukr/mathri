/* The pairs and the special results of binary32 powf, and with -DPOWR powrf: on zeros, infinities,
 * x = 1, y = 0, NaN and the invalid cases, those of MPFR's mpfr_pow (C's Annex F) and mpfr_powr (IEEE 754's
 * powr). An infinity is also right where a value within 2^p ulp of x^y is beyond the largest finite one.
 *
 * The pairs: random words; x a random word and y aimed at a result anywhere in 2^-152 .. 2^130
 * (overflow and underflow included); x < 0 with integer y, odd and even; x near 1 with large y;
 * small integers to integer powers (exact results); powers of two to half-integer and integer
 * powers (exact, also subnormal); subnormal x; the special words; and, given a file in the
 * format of CORE-MATH's powf.wc (lines `x,y # k`), its hard pairs, also with -x for integer y.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_powf N THREADS [FILE]
 * Build: tools/checklib.py (onepass).
 */
#define F32
#define ARGS2
#define INF_OK
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static double unif(void) { return unif_in(&st, 0, 1); }
static void check(T x, T y);

/* A random positive finite word other than 1. */
static float rpos(void) {
  for (;;) {
    float x = of_bits((uint32_t)(rnd64() % 0x7f800000u));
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
  for (long i = 0; i < n; i++) check(of_bits((uint32_t)rnd64()), of_bits((uint32_t)rnd64()));
  /* y aimed at x^y = 2^t, t in [-152, 130] */
  for (long i = 0; i < n; i++) {
    float x = rpos();
    double t = -152 + 282 * unif();
    float y = (float)(t / log2((double)x));
    check(x, y);
    check(x, of_bits(bits(y) + 1));
  }
  /* x < 0, integer y: odd and even */
  for (long i = 0; i < n; i++) {
    float x = rpos();
    double t = -152 + 282 * unif();
    double yy = rint(t / log2((double)x));
    if (fabs(yy) > 0x1p24 || yy == 0) continue;
    check(-x, (float)yy);
    check(-x, (float)(yy + (yy > 0 ? -1 : 1)));
  }
  /* x near 1, large y */
  for (long i = 0; i < n; i++) {
    int k = (int)(rnd64() % 64) - 32;
    float x = of_bits((uint32_t)(0x3f800000 + k));
    double t = -152 + 282 * unif();
    float y = (float)(t / log2((double)x));
    if (k != 0) {
      check(x, y);
      check(-x, rintf(y));
    }
  }
  /* small integers to integer powers: exact results */
  for (long i = 0; i < n / 8; i++) {
    int a = (int)(rnd64() % 2000) + 2, m = (int)(rnd64() % 24) + 1;
    float x = (float)(rnd64() & 1 ? -a : a);
    check(x, (float)m);
    check(x, (float)-m);
    check(1.0f / x, (float)m);
  }
  /* powers of two: exact, subnormal ones included */
  for (int e = -149; e <= 127; e++)
    for (int m = -300; m <= 300; m++) {
      check(ldexpf(1, e), (float)m);
      check(ldexpf(1, e), (float)m / 2);
      check(ldexpf(1, e), (float)m / 4);
    }
  /* subnormal x */
  for (long i = 0; i < n; i++) {
    float x = of_bits((uint32_t)rnd64() & 0x007fffff);
    check(x, -1.5f + 3 * (float)unif());
    check(x, (float)(-1 + 2 * unif()) * 0x1p-4f);
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0xbf800000, 0x3f800001, 0x3f7fffff, 0xbf7fffff, 0x40000000,
                                0xc0000000, 0x3f000000, 0xbf000000, 0x3fc00000, 0xbfc00000,
                                0x40400000, 0xc0400000, 0x4b000000, 0x4b000001, 0x4b800000,
                                0xcb000001, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
                                0x7fc00000, 0xffc00000, 0x7f800001, 0x7fbfffff};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(of_bits(sp[i]), of_bits(sp[j]));
  if (file) {
    FILE *f = fopen(file, "r");
    if (!f) { perror(file); exit(2); }
    char line[256];
    long nh = 0;
    while (fgets(line, sizeof line, f)) {
      double x, y;
      if (line[0] == '#' || sscanf(line, "%la,%la", &x, &y) != 2) continue;
      nh++;
      check((float)x, (float)y);
      if (rint(y) == y) check((float)-x, (float)y);
    }
    fclose(f);
    printf("%ld hard pairs\n", nh);
  }
}

#include "onepass_run.h"
