/* All the programs of one function against MPFR, on random and aimed inputs, in one pass.
 *
 * What costs is the reference, f(x) by MPFR: tens of times a call. So the inputs are taken in blocks: the
 * reference of a block is computed once, then every program runs on it, in each rounding mode it is
 * tested in, and each result is compared with what its promise requires.
 *
 * The programs come from a header that tools/checklib.py writes (onepass), given with -include, one
 * line each:
 *
 *     #define PROGRAMS(PN, CR, IN) \
 *       PN(mathri_sin_p0, mathri_impl_sin_p0, 0, 15) ...
 *
 * the program's name, its C function, p and the modes: a set of the bits 1 RN, 2 RD, 4 RU, 8 RZ.
 *
 * What a result must be:
 *
 * CR  f(x) rounded in the mode, bit for bit; a NaN where f(x) is NaN.
 * PN  in every mode within 2^p ulp of f(x), with ulp(v) the grid spacing at v (Flocq's), and the
 *     special results of round-to-nearest (special()). Finite where |f(x)| < 2^EMAX and an infinity
 *     from there on; with INF_OK, an infinity wherever a value within 2^p ulp is beyond the largest finite one.
 * IN  lo = RD(f(x)) and hi = RU(f(x)), bit for bit: lo = hi exactly where f(x) is in the format.
 *
 * Every call must leave the rounding mode as it was. With OVERFLOW_FLAG, a correctly rounded function in
 * a directed mode must also raise overflow exactly where f(x) rounded in the mode with an unbounded exponent
 * passes the largest finite value (Mathri.Emit.Library.dirOverflow); overflow_free(a): not checked at a.
 *
 * The reference: MPFR gives f(x) rounded down to REF_PREC bits, s, and whether that is exact. Where it
 * is not, f(x) lies strictly between s and its successor s⁺, and so does t, s with a bit more at
 * its end. The values of the format and the midpoints between them have at most PREC + 1 bits: none is
 * strictly between s and s⁺. So t rounds as f(x) does, in every mode, whatever REF_PREC > PREC is;
 * only the error in ulps is not exact, to 2^(PREC - REF_PREC).
 *
 * The test gives:
 *   int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r)
 *     f(a) in s, rounded in the mode r, and its ternary value; x (and y, with ARGS2) hold the arguments;
 *   int special(const arg_t *a, U *w)                           (S_…, tests/onepass.h);
 *   and the inputs. Of one argument: NCLASS classes with class_name(c), class_size(c, n) (0: n of
 *   them, in POOL_JOBS parts), SEED and input(c, &state, i); FILE is one of hard cases, one a line, taken
 *   with both signs (HARD_POSITIVE: as they are) and with their neighbours. Of two:
 *   void pairs(long n, const char *file), which calls check(x, y) on each.
 *
 * With CM_F, CORE-MATH's correctly rounded function is the reference, and MPFR decides where a result
 * differs from it and on the hard cases (they are CORE-MATH's own). A result that MPFR finds right
 * where CORE-MATH's differs is counted, not a failure.
 *
 * Usage: random_… N THREADS [FILE]. The last lines are `passed NAME` or `FAILED NAME` for each
 * program; the exit status is 1 if one failed. Not to be built with -frounding-math: only the calls run
 * in another mode. */
#ifndef PROGRAMS
#error "build with -include PROGRAMS_H (tools/checklib.py: onepass)"
#endif
#ifndef REF_PREC
#define REF_PREC 128
#endif
#define BLOCK 256

typedef union { T v[BLOCK]; IN_T in[BLOCK]; } out_t;

#if defined ARGS2 || defined INTARG
#define ARGS(a) (a).x, (a).y
#else
#define ARGS(a) (a).x
#endif

/* One caller for each program: the block in the current mode m. lost[i]: the call changed the mode;
 * ovf[i]: it raised overflow. */
#ifdef OVERFLOW_FLAG
#define BEFORE feclearexcept(FE_ALL_EXCEPT);
#define AFTER ovf[i] = fetestexcept(FE_OVERFLOW) != 0;
#else
#define BEFORE
#define AFTER
#endif
#define CALLER(field, name, fn) \
  static void call_##name(const arg_t *a, int n, int m, out_t *o, unsigned char *lost, unsigned char *ovf) { \
    (void)ovf; \
    for (int i = 0; i < n; i++) { \
      BEFORE \
      o->field[i] = fn(ARGS(a[i])); \
      AFTER \
      lost[i] = fegetround() != m; \
      if (lost[i]) fesetround(m); \
    } \
  }
#if defined INTARG
#define PARAMS (T, int64_t)
#elif defined ARGS2
#define PARAMS (T, T)
#else
#define PARAMS (T)
#endif
#define DECL_V(name, fn, p, modes) T fn PARAMS;
#define DECL_IN(name, fn, p, modes) IN_T fn PARAMS;
PROGRAMS(DECL_V, DECL_V, DECL_IN)
#define CALLER_V(name, fn, p, modes) CALLER(v, name, fn)
#define CALLER_IN(name, fn, p, modes) CALLER(in, name, fn)
PROGRAMS(CALLER_V, CALLER_V, CALLER_IN)

enum { P_PN, P_CR, P_IN };
typedef struct {
  const char *name;
  int kind, p, modes;
  void (*call)(const arg_t *, int, int, out_t *, unsigned char *, unsigned char *);
} prog_t;
#define ROW_PN(name, fn, p, modes) {#name, P_PN, p, modes, call_##name},
#define ROW_CR(name, fn, p, modes) {#name, P_CR, p, modes, call_##name},
#define ROW_IN(name, fn, p, modes) {#name, P_IN, p, modes, call_##name},
static const prog_t progs[] = {PROGRAMS(ROW_PN, ROW_CR, ROW_IN)};
#define NPROG ((int)(sizeof progs / sizeof progs[0]))

static const int fe_modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const mode_names[4] = {"RN", "RD", "RU", "RZ"};

typedef struct {
  uint64_t n, bad, exact, failed, cmdis, measured;
  arg_t first;       /* the first bad input, */
  T got, got_hi;     /* what it gave */
  const char *why, *where;
  double max_ulp;
  arg_t argmax;
} stat_t;

/* The reference of an input. */
typedef struct {
  int sp;          /* special() */
  U w;
  int known;       /* whether MPFR's f(x) is in t: always without CM_F */
  T r[4];          /* f(x) rounded in each mode */
  int exact;       /* whether f(x) is in the format */
  long ue;         /* ulp(f(x)) = 2^ue */
  double tail;     /* (f(x) - r[0])/ulp(f(x)), where r[0] is finite */
  mpfr_t t;
} ref_t;

/* A thread's working space. */
typedef struct {
  mpfr_t s, x, y, e, b;
  ref_t ref[BLOCK];
  out_t out;
  unsigned char lost[BLOCK], ovf[BLOCK];
  stat_t (*st)[4];
} work_t;

static int same(T a, T b) { return bits(a) == bits(b) || (isnan(a) && isnan(b)); }

static work_t *work_new(void) {
  work_t *w = calloc(1, sizeof *w);
  w->st = calloc((size_t)NPROG, sizeof *w->st);
  mpfr_inits2(REF_PREC, w->s, w->e, w->b, (mpfr_ptr)0);
  mpfr_inits2(64, w->x, w->y, (mpfr_ptr)0);
  for (int i = 0; i < BLOCK; i++) mpfr_init2(w->ref[i].t, REF_PREC + 64);
  return w;
}

static stat_t total[sizeof progs / sizeof progs[0]][4];
static pthread_mutex_t total_mu = PTHREAD_MUTEX_INITIALIZER;

/* Add a thread's counts to the total, and free its space. */
static void work_done(work_t *w) {
  pthread_mutex_lock(&total_mu);
  for (int k = 0; k < NPROG; k++)
    for (int m = 0; m < 4; m++) {
      stat_t *a = &total[k][m], *b = &w->st[k][m];
      if (b->bad && !a->bad) {
        a->first = b->first; a->got = b->got; a->got_hi = b->got_hi; a->why = b->why; a->where = b->where;
      }
      if (b->max_ulp > a->max_ulp) { a->max_ulp = b->max_ulp; a->argmax = b->argmax; }
      a->n += b->n; a->bad += b->bad; a->exact += b->exact; a->failed += b->failed;
      a->cmdis += b->cmdis; a->measured += b->measured;
    }
  pthread_mutex_unlock(&total_mu);
  mpfr_clears(w->s, w->x, w->y, w->e, w->b, (mpfr_ptr)0);
  for (int i = 0; i < BLOCK; i++) mpfr_clear(w->ref[i].t);
  mpfr_free_cache();
  free(w->st);
  free(w);
}

/* f(a) by MPFR, into r. */
static void by_mpfr(work_t *w, const arg_t *a, ref_t *r) {
  mpfr_set_T(w->x, a->x, MPFR_RNDN);
#if defined ARGS2 && !defined INTARG
  mpfr_set_T(w->y, a->y, MPFR_RNDN);
#endif
  int inex = reference(w->s, w->x, w->y, a, MPFR_RNDD);
  mpfr_set(r->t, w->s, MPFR_RNDN); /* exact */
  if (inex != 0) mpfr_nextabove(r->t);
  if (inex != 0 && mpfr_zero_p(r->t)) mpfr_set(r->t, w->s, MPFR_RNDN); /* s: -(the least of MPFR's numbers) */
  static const mpfr_rnd_t rnd[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
  for (int m = 0; m < 4; m++) r->r[m] = mpfr_get_T(r->t, rnd[m]);
  r->exact = same(r->r[1], r->r[2]);
  r->known = 1;
  if (!mpfr_number_p(r->t)) return;
  /* 2^E <= |f(x)| < 2^(E + 1); beyond the range of a long only the sign of E - … matters */
  mpfr_exp_t E = mpfr_zero_p(r->t) ? -SUBS : mpfr_get_exp(r->t) - 1;
  if (E > 1 << 20) E = 1 << 20;
  r->ue = E - (PREC - 1) < -SUBS ? -SUBS : (long)(E - (PREC - 1));
  if (isfinite(r->r[0])) {
    mpfr_set_T(w->b, r->r[0], MPFR_RNDN);
    mpfr_sub(w->e, r->t, w->b, MPFR_RNDN);
    mpfr_div_2si(w->e, w->e, r->ue, MPFR_RNDN);
    r->tail = mpfr_get_d(w->e, MPFR_RNDN);
  }
}

#ifdef CM_F
double CM_F(double);
static void refer(work_t *w, const arg_t *a, ref_t *r, int hard) {
  if (hard) { by_mpfr(w, a, r); return; }
  r->known = 0;
  for (int m = 0; m < 4; m++) {
    if (m) fesetround(fe_modes[m]);
    volatile T y = CM_F(a->x);
    r->r[m] = y;
  }
  fesetround(FE_TONEAREST);
  r->exact = same(r->r[1], r->r[2]);
}
#else
static void refer(work_t *w, const arg_t *a, ref_t *r, int hard) { (void)hard; by_mpfr(w, a, r); }
#endif

/* Whether |got - f(x)| <= 2^p ulp(f(x)), for a finite got; the error in ulps goes to *u. */
static int within(work_t *w, const ref_t *r, T got, int p, double *u) {
  /* far below the least subnormal (MPFR's own underflow included): it or the zero */
  if (!mpfr_zero_p(r->t) && mpfr_get_exp(r->t) < -(1 << 30)) p = 0;
  double bound = ldexp(1, p);
  if (isfinite(r->r[0])) {
    /* got - RN(f(x)) and the tail in doubles: right to 2^-50 of the sum of their sizes */
    double d = ldexp((double)got - (double)r->r[0], (int)-r->ue);
    double e = fabs(d - r->tail);
    *u = e;
    if (e < bound * (1 - 0x1p-30)) return 1;
    if (e > bound * (1 + 0x1p-30)) return 0;
  }
  mpfr_set_T(w->e, got, MPFR_RNDN);
  mpfr_sub(w->e, w->e, r->t, MPFR_RNDN);
  mpfr_abs(w->e, w->e, MPFR_RNDN);
  mpfr_div_2si(w->e, w->e, r->ue, MPFR_RNDN);
  *u = mpfr_get_d(w->e, MPFR_RNDU);
  return mpfr_cmp_d(w->e, bound) <= 0;
}

/* Why got is not what a program within 2^p ulp may give, or NULL. */
static const char *judge_pn(work_t *w, const arg_t *a, ref_t *r, T got, int p, stat_t *st) {
  if (r->sp == S_RN) return same(got, r->r[0]) ? NULL : "special";
  if (r->sp != S_NONE) return same(got, of_bits(r->w)) ? NULL : "special";
  if (isnan(r->r[0])) return isnan(got) ? NULL : "not a NaN";
  if (isnan(got)) return "a NaN";
#ifdef CM_F
  if (same(got, r->r[0])) return NULL;
  if (!r->known) {
    by_mpfr(w, a, r);
    if (same(got, r->r[0])) { st->cmdis++; return NULL; }
  }
  if (!isfinite(r->r[0]) || !isfinite(got)) return "an infinity";
#elif defined INF_OK
  if (isinf(got)) {
    /* max < |f(x)| + 2^p ulp(f(x)), and the sign of f(x) */
    if (mpfr_inf_p(r->t)) return same(got, r->r[0]) ? NULL : "an infinity";
    mpfr_set_ui_2exp(w->b, 1, r->ue + p, MPFR_RNDN);
    mpfr_abs(w->e, r->t, MPFR_RNDN);
    mpfr_add(w->e, w->e, w->b, MPFR_RNDN);
    return (got < 0) == (mpfr_sgn(r->t) < 0) && mpfr_cmp_d(w->e, (double)MAXF) > 0 ? NULL : "an infinity";
  }
  if (mpfr_inf_p(r->t)) return "finite";
#else
  if (mpfr_inf_p(r->t) || (!mpfr_zero_p(r->t) && mpfr_get_exp(r->t) > EMAX)) /* |f(x)| >= 2^EMAX */
    return isinf(got) && (got < 0) == (mpfr_sgn(r->t) < 0) ? NULL : "no overflow";
  if (isinf(got)) return "an infinity";
#endif
  (void)a;
  double u;
  int ok = within(w, r, got, p, &u);
  st->measured++;
  if (u > st->max_ulp) { st->max_ulp = u; st->argmax = *a; }
  return ok ? NULL : "over 2^p ulp";
}

/* Whether the results of a correctly rounded function in mode m are right. */
static const char *judge_cr(work_t *w, const arg_t *a, ref_t *r, T got, int m, int ovf, stat_t *st) {
  if (r->sp == S_ALWAYS || (r->sp == S_WORD && m == 0)) return same(got, of_bits(r->w)) ? NULL : "special";
  if (!same(got, r->r[m])) {
#ifdef MAY_FAIL
    if (m == 0 && isnan(got)) { st->failed++; return NULL; }
#endif
    if (r->known) return "not correctly rounded";
    by_mpfr(w, a, r);
    if (!same(got, r->r[m])) return "not correctly rounded";
    st->cmdis++;
  }
#ifdef OVERFLOW_FLAG
  if (m != 0 && mpfr_number_p(r->t) && !overflow_free(a)) {
    int want = 0;
    if (fabs((double)r->r[2]) >= MAXF || fabs((double)r->r[1]) >= MAXF) {
      /* f(x) to PREC bits in the mode, in MPFR's whole exponent range */
      mpfr_t v;
      mpfr_init2(v, PREC);
      mpfr_set(v, r->t, m == 1 ? MPFR_RNDD : m == 2 ? MPFR_RNDU : MPFR_RNDZ);
      want = mpfr_cmpabs(v, (mpfr_set_d(w->b, (double)MAXF, MPFR_RNDN), w->b)) > 0;
      mpfr_clear(v);
    }
    if (ovf != want) return ovf ? "spurious overflow" : "no overflow flag";
  }
#else
  (void)ovf;
#endif
  return NULL;
}

static const char *judge_in(work_t *w, const arg_t *a, ref_t *r, IN_T got, stat_t *st) {
  if (r->sp == S_ALWAYS) return same(got.lo, of_bits(r->w)) && same(got.hi, of_bits(r->w)) ? NULL : "special";
  if (!(same(got.lo, r->r[1]) && same(got.hi, r->r[2]))) {
    if (r->known) return "not [RD, RU]";
    by_mpfr(w, a, r);
    if (!(same(got.lo, r->r[1]) && same(got.hi, r->r[2]))) return "not [RD, RU]";
    st->cmdis++;
  }
  st->exact += (uint64_t)r->exact;
  return NULL;
}

/* Every program on a block of inputs. */
static void run_block(work_t *w, const arg_t *a, int n, const char *where, int hard) {
  for (int i = 0; i < n; i++) {
    w->ref[i].sp = special(&a[i], &w->ref[i].w);
    refer(w, &a[i], &w->ref[i], hard);
  }
  for (int k = 0; k < NPROG; k++) {
    const prog_t *g = &progs[k];
    for (int m = 0; m < 4; m++) {
      if (!(g->modes >> m & 1)) continue;
      fesetround(fe_modes[m]);
      g->call(a, n, fe_modes[m], &w->out, w->lost, w->ovf);
      fesetround(FE_TONEAREST);
      stat_t *st = &w->st[k][m];
      st->n += (uint64_t)n;
      for (int i = 0; i < n; i++) {
        ref_t *r = &w->ref[i];
        const char *why = g->kind == P_PN ? judge_pn(w, &a[i], r, w->out.v[i], g->p, st)
                        : g->kind == P_CR ? judge_cr(w, &a[i], r, w->out.v[i], m, w->ovf[i], st)
                        : judge_in(w, &a[i], r, w->out.in[i], st);
        if (w->lost[i]) why = "changed the rounding mode";
        if (why && !st->bad++) {
          st->first = a[i]; st->why = why; st->where = where;
          st->got = g->kind == P_IN ? w->out.in[i].lo : w->out.v[i];
          st->got_hi = g->kind == P_IN ? w->out.in[i].hi : 0;
        }
      }
    }
  }
}

static void print_arg(const arg_t *a) {
#ifdef INTARG
  printf("(%a, %lld)", (double)a->x, (long long)a->y);
#elif defined ARGS2
  printf("(%a, %a)", (double)a->x, (double)a->y);
#else
  printf("%a", (double)a->x);
#endif
}

/* The results of every program: 1 if one failed. */
static int report(void) {
  int fail = 0;
  for (int k = 0; k < NPROG; k++) {
    const prog_t *g = &progs[k];
    int bad = 0;
    for (int m = 0; m < 4; m++) {
      const stat_t *s = &total[k][m];
      if (!(g->modes >> m & 1)) continue;
      printf("  %-24s %s %11llu inputs", m == 0 || !(g->modes & 1) ? g->name : "", mode_names[m],
             (unsigned long long)s->n);
      if (g->kind == P_IN) printf(", %llu exact", (unsigned long long)s->exact);
      if (g->kind == P_PN && s->measured) {
        printf(", max %.4f ulp at ", s->max_ulp);
        print_arg(&s->argmax);
      } else if (g->kind == P_PN) printf(", max <= 0.5 ulp");
      if (s->failed) printf(", %llu undecided", (unsigned long long)s->failed);
      if (s->cmdis) printf(" [CORE-MATH differs from MPFR on %llu]", (unsigned long long)s->cmdis);
      if (s->bad) {
        printf(", %llu WRONG: first (%s, %s) ", (unsigned long long)s->bad, s->where, s->why);
        print_arg(&s->first);
        if (g->kind == P_IN) printf(" gives [%a, %a]", (double)s->got, (double)s->got_hi);
        else printf(" gives %a", (double)s->got);
        bad = 1;
      }
      if (!s->n) { printf(": NOT RUN"); bad = 1; }
      printf("\n");
    }
    fail |= bad;
  }
  for (int k = 0; k < NPROG; k++) {
    int bad = 0;
    for (int m = 0; m < 4; m++) bad |= (progs[k].modes >> m & 1) && (total[k][m].bad || !total[k][m].n);
    printf("%s %s\n", bad ? "FAILED" : "passed", progs[k].name);
  }
  return fail;
}

#if defined ARGS2 || defined INTARG

/* The pairs come from one thread, pairs(), in blocks that the others take. */
#define QUEUE 64
typedef struct { arg_t a[BLOCK]; int n; } blk_t;
static blk_t *queue[QUEUE], *cur;
static int q_head, q_len, q_end;
static pthread_mutex_t q_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t q_more = PTHREAD_COND_INITIALIZER, q_room = PTHREAD_COND_INITIALIZER;

static void push_block(void) {
  if (!cur) return;
  pthread_mutex_lock(&q_mu);
  while (q_len == QUEUE) pthread_cond_wait(&q_room, &q_mu);
  queue[(q_head + q_len++) % QUEUE] = cur;
  pthread_cond_signal(&q_more);
  pthread_mutex_unlock(&q_mu);
  cur = NULL;
}

static void check(T x, __typeof__(((arg_t *)0)->y) y) {
  if (!cur) { cur = malloc(sizeof *cur); cur->n = 0; }
  cur->a[cur->n].x = x;
  cur->a[cur->n++].y = y;
  if (cur->n == BLOCK) push_block();
}

static void *pair_worker(void *arg) {
  (void)arg;
  work_t *w = work_new();
  for (;;) {
    pthread_mutex_lock(&q_mu);
    while (!q_len && !q_end) pthread_cond_wait(&q_more, &q_mu);
    if (!q_len) { pthread_mutex_unlock(&q_mu); break; }
    blk_t *b = queue[q_head];
    q_head = (q_head + 1) % QUEUE;
    q_len--;
    pthread_cond_signal(&q_room);
    pthread_mutex_unlock(&q_mu);
    run_block(w, b->a, b->n, "pairs", 0);
    free(b);
  }
  work_done(w);
  return NULL;
}

static void pairs(long n, const char *file);

static void run_all(long n, int threads, const char *file) {
  pthread_t *th = malloc(sizeof *th * (size_t)threads);
  for (int i = 0; i < threads; i++) pthread_create(&th[i], NULL, pair_worker, NULL);
  pairs(n, file);
  push_block();
  pthread_mutex_lock(&q_mu);
  q_end = 1;
  pthread_cond_broadcast(&q_more);
  pthread_mutex_unlock(&q_mu);
  for (int i = 0; i < threads; i++) pthread_join(th[i], NULL);
  free(th);
  mpfr_free_cache();
}

#else

typedef struct { int cls; uint64_t seed, first, n; } job_t;
static T *hard;
static size_t nhard;

static void *run_job(void *arg) {
  const job_t *j = arg;
  work_t *w = work_new();
  arg_t a[BLOCK];
  int k = 0;
  uint64_t st = j->seed;
  const char *where = j->cls < 0 ? "hard cases" : class_name(j->cls);
  for (uint64_t i = 0; i < j->n; i++) {
    a[k++].x = j->cls < 0 ? hard[j->first + i] : input(j->cls, &st, i);
    if (k == BLOCK || i + 1 == j->n) { run_block(w, a, k, where, j->cls < 0); k = 0; }
  }
  work_done(w);
  return NULL;
}

/* The hard cases of the file, their neighbours and, but for HARD_POSITIVE, their opposites. */
static void read_hard(const char *file) {
  FILE *f = fopen(file, "r");
  if (!f) { perror(file); exit(2); }
  char line[256];
  size_t cap = 0;
  while (fgets(line, sizeof line, f)) {
    char *h = strchr(line, '#'), *end;
    if (h) *h = 0;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x)) continue;
    if (nhard + 6 > cap) hard = realloc(hard, sizeof *hard * (cap = 2 * cap + 4096));
#ifdef HARD_POSITIVE
    const int signs = 1;
#else
    const int signs = 2;
#endif
    for (int s = 0; s < signs; s++, x = -x) {
      hard[nhard++] = nextafter(x, -INFINITY);
      hard[nhard++] = x;
      hard[nhard++] = nextafter(x, INFINITY);
    }
  }
  fclose(f);
  if (!nhard) { fprintf(stderr, "%s: no hard case\n", file); exit(2); }
}

static void run_all(long n, int threads, const char *file) {
  if (file) read_hard(file);
  size_t part = 4096, nj = 0;
  job_t *jobs = calloc((size_t)NCLASS * POOL_JOBS + nhard / part + 1, sizeof *jobs);
  for (int c = 0; c < NCLASS; c++) {
    uint64_t size = class_size(c);
    int J = size ? 1 : POOL_JOBS;
    for (int i = 0; i < J; i++)
      jobs[nj++] = (job_t){.cls = c, .seed = SEED + (uint64_t)(c * 1000 + i),
                           .n = size ? size : pool_share((uint64_t)n, i, J)};
  }
  for (size_t i = 0; i < nhard; i += part)
    jobs[nj++] = (job_t){.cls = -1, .first = i, .n = nhard - i < part ? nhard - i : part};
  pool_run(jobs, sizeof *jobs, (int)nj, threads, run_job);
  if (nhard) printf("  %llu hard cases, with their neighbours\n", (unsigned long long)nhard);
  free(jobs);
}

#endif

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s N THREADS [FILE]\n", argv[0]); return 2; }
  int threads = atoi(argv[2]);
  run_all(atol(argv[1]), threads < 1 ? 1 : threads, argc > 3 ? argv[3] : NULL);
  return report();
}
