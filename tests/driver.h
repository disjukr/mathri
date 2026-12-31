/* The tests of tests/driver.c on the programs of one format: included with BITS 32, then 64. */

#define N2_(a, b) a##_##b
#define N1_(a, b) N2_(a, b)
#define N(a) N1_(a, BITS)

#if BITS == 64
typedef double N(T);
typedef uint64_t N(W);
#define EXPW 0x7ff0000000000000u
#define SMALLW 0x001fffffffffffffu
#define ONEW 0x3ff0000000000000u
#define FMTW "%016" PRIx64
#define MINN DBL_MIN
#define MAXF DBL_MAX
#define SUBS 1074 /* the least subnormal is 2^-SUBS */
#else
typedef float N(T);
typedef uint32_t N(W);
#define EXPW 0x7f800000u
#define SMALLW 0x00ffffffu
#define ONEW 0x3f800000u
#define FMTW "%08" PRIx32
#define MINN FLT_MIN
#define MAXF FLT_MAX
#define SUBS 149
#endif
#define T N(T)
#define W N(W)
#define SIGNW ((W)1 << (BITS - 1))
#define MANTW ((W)(SMALLW >> 1))
#define QBIT ((W)((MANTW >> 1) + 1))

static inline T N(val)(W w) { T t; memcpy(&t, &w, sizeof t); return t; }
static inline W N(bits)(T t) { W w; memcpy(&w, &t, sizeof w); return w; }
#define VAL N(val)
#define WORD N(bits)
static inline int N(isnanw)(W w) { return (W)(w & ~SIGNW) > EXPW; }
#define NANW N(isnanw)

/* Calling a program. eval(p, x, y, n, lo, hi): the results of the program p of any number of lanes on the
 * n inputs x (a multiple of its lanes), y the second arguments: the word of a T, or an int64_t. An
 * interval version gives both ends, another program only lo. */
typedef void N(eval_t)(mathri_fnptr, const W *, const uint64_t *, long, W *, W *);
#define EVAL_(NAME, L, X, Y, R, LOADY, TYPE, CALL, STORE)                                              \
  static void NAME(mathri_fnptr f, const W *x, const uint64_t *y, long n, W *lo, W *hi) {              \
    R(*g) TYPE = (R(*) TYPE)f;                                                                         \
    (void)y, (void)hi;                                                                                 \
    for (long i = 0; i < n; i += L) {                                                                  \
      X a;                                                                                             \
      memcpy(&a, x + i, sizeof a);                                                                     \
      LOADY                                                                                            \
      R r = g CALL;                                                                                    \
      STORE                                                                                            \
    }                                                                                                  \
  }
#define ONE_ memcpy(lo + i, &r, sizeof r);
#define PAIR_ memcpy(lo + i, &r.lo, sizeof r.lo); memcpy(hi + i, &r.hi, sizeof r.hi);
#define LOADT_(L, X) W t[L]; for (int l = 0; l < L; l++) t[l] = (W)y[i + l]; X b; memcpy(&b, t, sizeof b);
#define LOADI_(I) I b; memcpy(&b, y + i, sizeof b);
#define EVALS_(L, X, I, P)                                                                             \
  EVAL_(N(eval1_##L), L, X, X, X, , (X), (a), ONE_)                                                    \
  EVAL_(N(eval2_##L), L, X, X, X, LOADT_(L, X), (X, X), (a, b), ONE_)                                  \
  EVAL_(N(eval3_##L), L, X, I, X, LOADI_(I), (X, I), (a, b), ONE_)                                     \
  EVAL_(N(evalin1_##L), L, X, X, P, , (X), (a), PAIR_)                                                 \
  EVAL_(N(evalin2_##L), L, X, X, P, LOADT_(L, X), (X, X), (a, b), PAIR_)                               \
  EVAL_(N(evalin3_##L), L, X, I, P, LOADI_(I), (X, I), (a, b), PAIR_)
#define ROW_(L) {{N(eval1_##L), N(eval2_##L), N(eval3_##L)}, {N(evalin1_##L), N(evalin2_##L), N(evalin3_##L)}}

#if BITS == 64
EVALS_(1, double, int64_t, mathri_f64_in)
EVALS_(2, mathri_f64x2, mathri_i64x2, mathri_f64x2_in)
#ifdef MATHRI_VEC256
EVALS_(4, mathri_f64x4, mathri_i64x4, mathri_f64x4_in)
#endif
#ifdef MATHRI_VEC512
EVALS_(8, mathri_f64x8, mathri_i64x8, mathri_f64x8_in)
#endif
#else
EVALS_(1, float, int64_t, mathri_f32_in)
EVALS_(4, mathri_f32x4, mathri_i64x4, mathri_f32x4_in)
#ifdef MATHRI_VEC256
EVALS_(8, mathri_f32x8, mathri_i64x8, mathri_f32x8_in)
#endif
#ifdef MATHRI_VEC512
EVALS_(16, mathri_f32x16, mathri_i64x16, mathri_f32x16_in)
#endif
#endif
static N(eval_t) *const N(evals)[NV][2][3] = {
#if BITS == 64
  ROW_(1), ROW_(2),
#ifdef MATHRI_VEC256
  ROW_(4),
#endif
#ifdef MATHRI_VEC512
  ROW_(8),
#endif
#else
  ROW_(1), ROW_(4),
#ifdef MATHRI_VEC256
  ROW_(8),
#endif
#ifdef MATHRI_VEC512
  ROW_(16),
#endif
#endif
};
#undef EVAL_
#undef ONE_
#undef PAIR_
#undef LOADT_
#undef LOADI_
#undef EVALS_
#undef ROW_
/* the lanes of version v (0: the scalar function) */
#define LANES(v) ((v) ? (BITS == 64 ? 1 : 2) << (v) : 1)
#define WIDE LANES(NV - 1)

static void N(eval)(const job_t *j, int v, const W *x, const uint64_t *y, long n, W *lo, W *hi) {
  N(evals)[v][j->in][j->args - 1](j->fn[v], x, y, n, lo, hi);
}

/* The first lane of the version `v` with the input in every lane. */
static void N(eval_splat)(const job_t *j, int v, const W *x, const uint64_t *y, long n, W *lo, W *hi) {
  int L = LANES(v);
  for (long i = 0; i < n; i++) {
    W a[LANES(NV - 1)], r[LANES(NV - 1)], h[LANES(NV - 1)];
    uint64_t b[LANES(NV - 1)];
    for (int l = 0; l < L; l++) a[l] = x[i], b[l] = y[i];
    N(eval)(j, v, a, b, L, r, h);
    lo[i] = r[0];
    if (j->in) hi[i] = h[0];
  }
}

/* The reference of the SPMD versions: the scalar function, or, where it runs a program of its own
 * (splat), the narrowest version. */
static void N(eval_ref)(const job_t *j, const W *x, const uint64_t *y, long n, W *lo, W *hi) {
  if (!j->splat) N(eval)(j, 0, x, y, n, lo, hi);
  else N(eval_splat)(j, 1, x, y, n, lo, hi);
}

static void N(say_input)(char *s, size_t n, const job_t *j, W x, uint64_t y) {
  if (j->args == 1) snprintf(s, n, "%a (" FMTW ")", (double)VAL(x), x);
  else if (j->args == 2) snprintf(s, n, "(%a, %a)", (double)VAL(x), (double)VAL((W)y));
  else snprintf(s, n, "(%a, %lld)", (double)VAL(x), (long long)y);
}

/* ---- spmd ---- */

static const W N(special)[] = {
#if BITS == 64
  0, 0x8000000000000000u, 1, 0x000fffffffffffffu, 0x0010000000000000u, 0x3ff0000000000000u,
  0x7fefffffffffffffu, 0x7ff0000000000000u, 0xfff0000000000000u, 0x7ff8000000000000u,
  0x7ff0000000000001u, 0x5fefffffffffffffu, 0x2000000000000000u
#else
  0, 0x80000000u, 1, 0x007fffffu, 0x00800000u, 0x3f800000u, 0x7f7fffffu, 0x7f800000u, 0xff800000u,
  0x7fc00000u, 0x7f800001u, 0x5f7fffffu, 0x1f800000u
#endif
};
enum { N(NSP) = sizeof N(special) / sizeof(W) };

/* The groups of WIDE inputs of a job of `spmd`; a version of fewer lanes takes each in parts. */
static uint64_t N(spmd_groups)(const job_t *j) {
  if (j->args > 1) {
    uint64_t pairs = N(NSP) * (uint64_t)(j->args == 2 ? (int)N(NSP) : NSPI);
    return (pairs + WIDE - 1) / WIDE + (uint64_t)j->n;
  }
#if BITS == 64
  return (uint64_t)j->n + j->list->n * (WIDE + 1);
#else
  return 2 * (j->list->n + (uint64_t)j->n);
#endif
}

#if BITS == 64
static double rand_exp(uint64_t *s, int lo, int hi) {
  uint64_t r = next(s);
  uint64_t e = (uint64_t)(lo + (int)(next(s) % (uint64_t)(hi - lo + 1)) + 1023);
  return VAL((r & 0x800fffffffffffffu) | (e << 52));
}
/* any word; |x| in [2^-30, 2^40); |x| >= 2^500; tiny: the lanes mostly take different branches */
static W rand_class(uint64_t *s) {
  switch (next(s) % 4) {
  case 0: return next(s);
  case 1: return WORD(rand_exp(s, -30, 39));
  case 2: return WORD(rand_exp(s, 500, 1023));
  default: return WORD(rand_exp(s, -1022, -27));
  }
}
#endif

/* Group g: of one argument in binary64, random words of different classes, then each hard input in each
 * lane among random words, and in every lane with alternating signs, so that the rare accurate path runs
 * in one lane or all; in binary32, each word of the list, then random ones, among its neighbours and
 * among random words; of two arguments, every pair of special words, then random pairs. */
static void N(spmd_group)(const job_t *j, uint64_t g, uint64_t *s, W *x, uint64_t *y) {
  if (j->args == 1) {
#if BITS == 64
    if (g < (uint64_t)j->n) {
      for (int l = 0; l < WIDE; l++) x[l] = rand_class(s);
      return;
    }
    g -= (uint64_t)j->n;
    W h = j->list->w[g / (WIDE + 1)];
    int k = (int)(g % (WIDE + 1));
    for (int l = 0; l < WIDE; l++) x[l] = k == WIDE ? (l % 2 ? h ^ SIGNW : h) : l == k ? h : rand_class(s);
#else
    uint64_t i = g / 2, r = 0x9e3779b97f4a7c15u * (i + 1);
    W w = i < j->list->n ? (W)j->list->w[i] : (W)(next(&r) >> 32);
    for (int l = 0; l < WIDE; l++)
      x[l] = g % 2 == 0 ? w - w % WIDE + (W)l : l == (int)(w % WIDE) ? w : (W)(next(s) >> 32);
#endif
    return;
  }
  uint64_t n2 = (uint64_t)(j->args == 2 ? (int)N(NSP) : NSPI), pairs = N(NSP) * n2;
  if (g < (pairs + WIDE - 1) / WIDE) {
    for (int l = 0; l < WIDE; l++) {
      uint64_t k = (g * WIDE + (uint64_t)l) % pairs;
      x[l] = N(special)[k / n2];
      y[l] = j->args == 2 ? N(special)[k % n2] : specialn[k % n2];
    }
    return;
  }
  for (int l = 0; l < WIDE; l++) {
    W u = (W)(next(s) >> (64 - BITS));
    if (j->args == 2) {
      W v = (W)(next(s) >> (64 - BITS));
      switch (next(s) % 4) {
      case 0: break;                                  /* random */
      case 1: v = (u & EXPW) ^ (v & ~EXPW); break;    /* close exponents */
      case 2: v = u + (v & 0xffff) - 0x8000; break;   /* neighbours */
      default: u &= SMALLW, v &= SMALLW; break;       /* subnormal and tiny */
      }
      x[l] = u, y[l] = v;
    } else {
      /* x random, the same exponent as 1, or subnormal; n random, small, or around 2^k */
      uint64_t v = next(s);
      switch (next(s) % 3) {
      case 0: break;
      case 1: u = (u & ~EXPW) | ONEW; break;
      default: u &= SMALLW; break;
      }
      switch (next(s) % 4) {
      case 0: break;
      case 1: v = (uint64_t)((int64_t)(v % 601) - 300); break;
      case 2: v = (uint64_t)1 << (v % 63); break;
      default: v = (uint64_t)(int64_t)(int32_t)(uint32_t)v; break;
      }
      x[l] = u, y[l] = v;
    }
  }
}

/* Every SPMD version against the reference, which is computed once for all of them: bit for bit, but
 * that of two arguments any NaN is any NaN. */
static void N(spmd)(job_t *j, uint64_t glo, uint64_t ghi, int chunk) {
  enum { M = 64 * WIDE };
  uint64_t s = 0x5eed0000u + (uint64_t)chunk, y[M] = {0}, n = 0, bad[NV] = {0};
  W x[M], r[M], rh[M], z[M], zh[M];
  char first[NV][FIRST] = {{0}};
  while (glo < ghi) {
    int m = 0;
    for (; m < M && glo < ghi; m += WIDE) N(spmd_group)(j, glo++, &s, x + m, y + m);
    n += (uint64_t)m;
    N(eval_ref)(j, x, y, m, r, rh);
    for (int v = 1; v < NV; v++) {
      N(eval)(j, v, x, y, m, z, zh);
      for (int i = 0; i < m; i++) {
        int lo = z[i] != r[i] && !(j->args > 1 && NANW(z[i]) && NANW(r[i]));
        int hi = j->in && zh[i] != rh[i] && !(j->args > 1 && NANW(zh[i]) && NANW(rh[i]));
        if ((lo || hi) && bad[v]++ == 0) {
          char in[100];
          N(say_input)(in, sizeof in, j, x[i], y[i]);
          snprintf(first[v], FIRST, "at %s, lane %d%s: %a, not %a", in, i % LANES(v),
                   j->in ? lo ? ", lo" : ", hi" : "", (double)VAL(lo ? z[i] : zh[i]),
                   (double)VAL(lo ? r[i] : rh[i]));
        }
      }
    }
  }
  spmd_add(j, n, bad, first);
}

/* ---- modes ---- */

/* The rounding-mode guard: in RU, RD and RZ the scalar function and its SPMD versions give the bits they
 * give in RN, and leave the caller's rounding mode as it was. With `dir` (a function correctly rounded
 * in every mode) the versions give in each mode the bits of the scalar function in that mode, which
 * differ from RN's on some words; with `any` too (a function proved in every mode, without the guard) they
 * may not. With `switch` L (tools/checklib.py, switch_lanes), the versions of L lanes and more give the bits
 * of RN, as they change the mode; with `apart` L (checklib.py, apart), they give those of the version of L
 * lanes, as they run another program in the caller's mode than the scalar function. With `alone`, the scalar function only. */
static void N(modes)(job_t *j) {
  long n = (j->n + 15) / 16 * 16;
  size_t nz = (size_t)n;
  W *x = grab(nz * sizeof *x), *r = grab(2 * nz * sizeof *r), *z = grab(2 * nz * sizeof *z), *rm[3], *ap[3];
  uint64_t *y = grab(nz * sizeof *y), s = 1;
  int ne = j->in ? 2 : 1;
  for (int a = 0; a < 2; a++)
    for (long i = 0; i < n; i++) {
      uint64_t q = next(&s);
      if (a && j->args == 3) { /* of 64 random bits, or small */
        y[i] = q & 1 ? q : (q >> 1) % 64;
        continue;
      }
      W w = q & 1 ? (W)(q >> (64 - BITS)) : WORD((T)((double)(q >> 11) * 0x1p-53 * 64.0 - 32.0));
      if (a) y[i] = w;
      else x[i] = w;
    }
  N(eval_ref)(j, x, y, n, r, r + n);
  for (int m = 0; m < 3; m++) {
    rm[m] = grab(2 * nz * sizeof(W));
    ap[m] = grab(2 * nz * sizeof(W));
    if (!j->dir) continue;
    fesetround(dir_mode[m]);
    N(eval_ref)(j, x, y, n, rm[m], rm[m] + n);
    for (int v = 1; v < NV && !j->alone; v++)
      if (LANES(v) == j->apart) N(eval_splat)(j, v, x, y, n, ap[m], ap[m] + n);
    fesetround(FE_TONEAREST);
    if (!j->any && memcmp(rm[m], r, (size_t)ne * nz * sizeof(W)) == 0) {
      j->bad = 1;
      say(j, "%s in %s: every result as in RN\n", j->name, dir_name[m]);
    }
  }
  for (int v = j->dir; v < (j->alone ? 1 : NV); v++)
    for (int m = 0; m < 3; m++) {
      const W *ref = j->dir ? rm[m] : r;
      const char *of = j->dir ? "the scalar function's" : "RN";
      if (v && j->sw && LANES(v) >= j->sw) ref = r, of = "RN";
      else if (v && j->dir && j->apart && LANES(v) >= j->apart) ref = ap[m], of = "the narrower version's";
      fesetround(dir_mode[m]);
      if (v) N(eval)(j, v, x, y, n, z, z + n);
      else N(eval_ref)(j, x, y, n, z, z + n);
      int kept = fegetround() == dir_mode[m];
      fesetround(FE_TONEAREST);
      long d = 0, first = -1;
      for (long i = 0; i < ne * n; i++)
        if (z[i] != ref[i] && !(NANW(z[i]) && NANW(ref[i])) && d++ == 0) first = i % n;
      if (!kept) say(j, "%s, x%d in %s: the rounding mode was not restored\n", j->name, LANES(v), dir_name[m]);
      if (d) {
        char in[100];
        N(say_input)(in, sizeof in, j, x[first], y[first]);
        say(j, "%s, x%d in %s: %ld of %ld results differ from %s, first at %s\n", j->name, LANES(v), dir_name[m],
            d, ne * n, of, in);
      }
      j->bad |= d || !kept;
    }
  if (!j->bad)
    say(j, "%s: RU, RD, RZ %s on %ld words%s\n", j->name,
        j->any ? "without the guard" : j->dir ? "directed" : "as RN", n, j->alone ? ", the scalar function" : "");
  for (int m = 0; m < 3; m++) free(rm[m]), free(ap[m]);
  free(x), free(y), free(r), free(z);
}

/* ---- flags ---- */

/* The floating-point exception flags of the scalar function against C's Annex F (F.10), as
 * tests/exhaustive32.c checks a binary32 function on every word, here on sampled inputs: the special
 * values and the thresholds of every function, all their pairs for two arguments, then n random ones
 * (random words, random magnitudes around 1, random subnormals, and those again among the special values).
 *
 * No flag but inexact on a quiet NaN; invalid exactly where non-NaN arguments give a NaN;
 * divide-by-zero exactly at a pole, overflow exactly where finite arguments give an infinity elsewhere;
 * underflow where the result is below the least normal and inexact. A zero result from finite arguments
 * whose first is not zero is an underflow with `zero_uf` (exp, exp2 and exp10, whose zero is below the
 * least subnormal; log10p1 of the least subnormals; atan2(y, x), whose y/x is). Inexact is not checked, and
 * neither are signaling NaNs. An integer second argument is a sampled value rounded to an integer of at
 * most 2^62 in magnitude, infinities and NaN dropped.
 *
 * With `dir` (a function correctly rounded in every mode), every input is also checked in round-down,
 * round-up and round-toward-zero, where an overflow may give the largest finite value: overflow is
 * required where the result is infinite, and not reported as spurious where it is the largest finite value. */

/* `pole`: 0 none, 1 at +-0 (log), 2 at +-1 (atanh), 3 at the odd multiples of 1/2 (tanpi), 4 at (+-0, y) for
 * finite y < 0 (pow, powr), 5 at -1 (log1p), 6 at (-1, n) for n < 0 (compoundn), 7 at +-0 and the negative
 * integers (lgamma). */
static int N(is_pole)(const job_t *j, const T *a) {
  double x = fabs((double)a[0]);
  int two = j->args > 1;
  switch (j->pole) {
  case 1: return !two && x == 0;
  case 2: return !two && x == 1;
  case 3: return !two && x < 0x1p60 && x - floor(x) == 0.5;
  case 4: return two && x == 0 && isfinite(a[1]) && a[1] < 0;
  case 5: return !two && a[0] == -1;
  case 6: return two && a[0] == -1 && a[1] < 0;
  case 7: return !two && (x == 0 || (a[0] < 0 && a[0] == floor((double)a[0])));
  default: return 0;
  }
}

/* Whether a tiny nonzero result is inexact. */
static int N(tiny_inexact)(const job_t *j, const T *a, T y) {
  switch (j->tiny) {
  case TINY_HYPOT: { /* exact when k^2 = m^2 + n^2 in units of the least subnormal */
    unsigned __int128 m = (uint64_t)ldexp(fabs((double)a[0]), SUBS);
    unsigned __int128 n = (uint64_t)ldexp(fabs((double)a[1]), SUBS);
    unsigned __int128 k = (uint64_t)ldexp(fabs((double)y), SUBS);
    return k * k != m * m + n * n;
  }
  case TINY_EXP2: return a[0] != floor((double)a[0]);
  case TINY_POW: return powl((long double)a[0], (long double)a[1]) != (long double)y;
  case TINY_ROOTN: /* a result below the least normal needs |n| = 1 */
    return a[1] == 1 ? 0 : a[1] == -1 ? (long double)a[0] * (long double)y != 1.0L : 1;
  case TINY_COMPOUND: return powl(1.0L + (long double)a[0], (long double)a[1]) != (long double)y;
  default: return 1;
  }
}

typedef struct {
  unsigned long long count[NFLAG];
  T first[NFLAG][2];
} N(flags_t);

static void N(note)(N(flags_t) *f, int k, const T *a) {
  if (f->count[k]++ == 0) f->first[k][0] = a[0], f->first[k][1] = a[1];
}

static void N(flags_one)(const job_t *j, N(flags_t) *f, const T *a0, int m) {
  T a[2] = {a0[0], a0[1]};
  int two = j->args > 1;
  uint64_t b = WORD(a[1]);
  if (j->args == 3) {
    if (!isfinite(a[1])) return;
    a[1] = (T)fmax(-0x1p62, fmin(0x1p62, rint((double)a[1])));
    b = (uint64_t)(int64_t)a[1];
  }
  int nan = 0, fin = 1;
  for (int i = 0; i <= two; i++) {
    W w = WORD(a[i]);
    if (NANW(w) && !(w & QBIT)) return;
    nan |= NANW(w);
    fin &= isfinite(a[i]) != 0;
  }
  W xw = WORD(a[0]), yw;
  fesetround(flag_mode[m]);
  FL_CLEAR();
  N(eval)(j, 0, &xw, &b, 1, &yw, NULL);
  int fl = FL_TEST();
  fesetround(FE_TONEAREST);
  T y = VAL(yw);
  int maxf = m != 0 && fabs((double)y) == (double)MAXF; /* an overflow in a directed mode, or not */
  if (nan) { /* hypot(inf, NaN) is inf, but a NaN argument raises nothing either way */
    if (fl & (F_INV | F_DZ | F_OF | F_UF)) N(note)(f, NAN_FLAG, a);
    return;
  }
  int inv = isnan(y) != 0;
  int dz = !inv && isinf(y) && fin && N(is_pole)(j, a);
  int of = !inv && isinf(y) && fin && !dz;
  if (inv && !(fl & F_INV)) N(note)(f, MISS_INV, a);
  if (dz && !(fl & F_DZ)) N(note)(f, MISS_DZ, a);
  if (of && !(fl & F_OF)) N(note)(f, MISS_OF, a);
  if (!inv && (fl & F_INV)) N(note)(f, SPUR_INV, a);
  if (!dz && (fl & F_DZ)) N(note)(f, SPUR_DZ, a);
  if (!of && !maxf && (fl & F_OF)) N(note)(f, SPUR_OF, a);
  int uf = !inv && y != 0 && fabs((double)y) < (double)MINN && N(tiny_inexact)(j, a, y);
  if (j->zero_uf) uf |= y == 0 && fin && a[0] != 0;
  /* compoundn(-1, n > 0) is an exact +0 */
  if (j->tiny == TINY_COMPOUND) uf |= y == 0 && fin && a[0] != 0 && a[0] != -1;
  if (uf && !(fl & F_UF)) N(note)(f, MISS_UF, a);
}

static T N(flags_pick)(uint64_t *s, const T *sp, int nsp) {
  uint64_t r = xorshift(s);
  switch (r & 7) {
  case 0: case 1: return sp[(r >> 8) % (uint64_t)nsp];
  case 2: return VAL((W)xorshift(s));
  case 3: return VAL((W)((W)xorshift(s) & MANTW) | (r >> 63 ? SIGNW : 0));
  default: { /* a magnitude 2^-16 .. 2^16, times 64 at times */
    double m = (double)(xorshift(s) >> 11) * 0x1p-53;
    return (T)((r & 8 ? -1 : 1) * ldexp(m, (int)((r >> 8) % 33) - 16) * (r & 16 ? 64 : 1));
  }
  }
}

static void N(flags)(job_t *j) {
  /* zeros, subnormals, the least normal, around 1, halves, infinities, NaN; then thresholds: exp, exp2,
     exp10, sinh, cosh overflow and underflow; tiny inputs */
  const double half[] = {0, MINN, MINN / 2, (double)MINN * (1 - 0x1p-20), (double)VAL(1), (double)VAL(2), 1,
    nextafter(1, 2), nextafter(1, 0), 0.5, 1.5, 2, 2.5, INFINITY, NAN, MAXF,
#if BITS == 64
    308.25, 323.6, 709.78, 710.5, 745.2, 1024, 1075, 1e300, 0x1p-600, 0x1p-1000, 0x1p-1020
#else
    38.53, 45.2, 88.8, 89.5, 104, 128, 150, 1e30, 0x1p-70, 0x1p-120, 0x1p-125
#endif
  };
  enum { NS = 2 * sizeof half / sizeof *half };
  T sp[NS];
  for (int i = 0; i < NS; i++) sp[i] = i % 2 ? -(T)half[i / 2] : (T)half[i / 2];
  N(flags_t) f;
  memset(&f, 0, sizeof f);
  int nm = j->dir ? 4 : 1, two = j->args > 1;
  uint64_t s = 0x9e3779b97f4a7c15u;
  for (int i = 0; i < NS; i++)
    for (int k = 0; k < (two ? NS : 1); k++)
      for (int m = 0; m < nm; m++) N(flags_one)(j, &f, (T[2]){sp[i], two ? sp[k] : 0}, m);
  for (long k = 0; k < j->n; k++) {
    T a[2] = {0, 0};
    for (int i = 0; i <= two; i++) a[i] = N(flags_pick)(&s, sp, NS);
    for (int m = 0; m < nm; m++) N(flags_one)(j, &f, a, m);
  }
  say(j, "%s: flags", j->name);
  for (int k = 0; k < NFLAG; k++) {
    if (!f.count[k]) continue;
    say(j, " %llu %s (%a", f.count[k], flag_name[k], (double)f.first[k][0]);
    if (two) say(j, ", %a", (double)f.first[k][1]);
    say(j, ");");
    j->bad = 1;
  }
  say(j, j->bad ? "\n" : " ok\n");
}

/* ---- diff ---- */

/* One line `name input output` (of an interval version, lo and hi): the samples of tests/DiffEval.lean,
 * tests/DiffEval64.lean and, of two arguments, tests/DiffEval2.lean. */
static void N(diff_line)(job_t *j, W x, uint64_t y) {
  W lo, hi;
  N(eval)(j, 0, &x, &y, 1, &lo, &hi);
  say(j, "mathri_impl_%s " FMTW, j->name + strlen("mathri_"), x);
  if (j->args == 2) say(j, " " FMTW, (W)y);
  if (j->args == 3) say(j, " %016" PRIx64, y);
  say(j, " " FMTW, lo);
  if (j->in) say(j, " " FMTW, hi);
  say(j, "\n");
}

static uint32_t N(lcg)(uint64_t *s) { return (uint32_t)(*s = (*s * 1103515245 + 12345) % 4294967296u); }

/* the next word: one step of the LCG for binary32, two (high, then low half) for binary64 */
static W N(lcg_word)(uint64_t *s) {
  uint64_t w = 0;
  for (int k = 0; k < BITS / 32; k++) w = w << 32 | N(lcg)(s);
  return (W)w;
}

static void N(diff)(job_t *j) {
  uint64_t s = 12345;
  if (j->args == 1) {
#if BITS == 64
    static const uint64_t fixed[] = {0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000,
      0xfff0000000000000, 0x7ff8000000000000, 0x0000000000000001, 0x7fefffffffffffff,
      0x3e4fffffffffffff, 0x3e50000000000000, 0x41cfffffffffffff, 0x41d0000000000000,
      0x3ff921fb54442d18, 0x400921fb54442d18, 0x7506ac5b262ca1ff};
#else
    static const uint32_t fixed[] = {0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
      0x00000001, 0x39800000, 0x397FFFFF, 0x43800000, 0x43800001, 0x40490FDB, 0x3FC90FDB, 0x4B400000};
#endif
    for (size_t i = 0; i < sizeof fixed / sizeof *fixed; i++) N(diff_line)(j, fixed[i], 0);
    for (long i = 0; i < j->n; i++) {
#if BITS == 64
      s = s * 6364136223846793005u + 1442695040888963407u;
      uint64_t w = s;
      s = s * 6364136223846793005u + 1442695040888963407u;
      uint64_t m = w & 0x800fffffffffffffu, e = (w >> 52) & 0x7ff;
      switch ((s >> 32) % 3) {
      case 0: break;
      case 1: w = m | (993 + e % 60) << 52; break;
      default: w = m | (1020 + e % 5) << 52; break;
      }
      N(diff_line)(j, w, 0);
#else
      uint32_t w = N(lcg)(&s);
      N(diff_line)(j, N(lcg)(&s) % 2 == 0 ? w : ((w % 0x43800001u) | (w & 0x80000000u)), 0);
#endif
    }
    return;
  }
  static const W fixed[] = {0, SIGNW, EXPW, SIGNW | EXPW, EXPW | QBIT, 1, MANTW, ONEW, EXPW - 1};
  enum { NF = sizeof fixed / sizeof *fixed, NN = 11 };
  for (int i = 0; i < NF; i++)
    for (int k = 0; k < (j->args == 2 ? (int)NF : (int)NN); k++)
      N(diff_line)(j, fixed[i], j->args == 2 ? fixed[k] : specialn[k]);
  for (long i = 0; i < j->n; i++) {
    W w = N(lcg_word)(&s);
    if (j->args == 2) { /* half of the pairs with the same exponent */
      W v = N(lcg_word)(&s);
      N(diff_line)(j, w, N(lcg)(&s) % 2 == 0 ? v : ((w & EXPW) | (v & ~EXPW)));
    } else { /* an integer of 64 random bits, of 32, or in [-300, 300] */
      uint64_t hi = N(lcg)(&s), lo = N(lcg)(&s), v = hi << 32 | lo;
      switch (N(lcg)(&s) % 4) {
      case 0: break;
      case 1: v = (uint64_t)(int64_t)(int32_t)(uint32_t)lo; break;
      default: v = (uint64_t)((int64_t)(v % 601) - 300); break;
      }
      N(diff_line)(j, w, v);
    }
  }
}

#undef EXPW
#undef SMALLW
#undef ONEW
#undef FMTW
#undef MINN
#undef MAXF
#undef SUBS
#undef T
#undef W
#undef SIGNW
#undef MANTW
#undef QBIT
#undef VAL
#undef WORD
#undef NANW
#undef LANES
#undef WIDE
#undef N
#undef N1_
#undef N2_
#undef BITS
