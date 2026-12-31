/* The tests that need no reference but the library itself, on any of its programs, which they find in
 * mathri_impls: one binary for each build of the library, whatever the number of functions.
 *
 *   spmd   every SPMD version against the scalar function
 *   modes  the rounding-mode guard, or the directed modes
 *   flags  the exception flags against C's Annex F, on sampled inputs
 *   diff   the lines tests/DiffEval*.lean print as well
 *
 * (tests/driver.h, once for each format).
 *
 * Usage: driver JOBS THREADS SECONDS [DIFF]
 * JOBS: a job a line, its fields separated by tabs: a number, the test, the program (mathri_sinf_p3), then
 * options `key=value`: n (the size of the sample); spmd: list (a file: of one binary32 argument the words
 * to try, each a 32-bit word or a float literal, taken plus and minus 1 and negated; of a binary64 one
 * hard-to-round inputs in CORE-MATH's .wc format); spmd, modes: splat; modes: alone, dir, any, switch, apart; flags:
 * dir, pole, zero_uf, tiny. DIFF: the file for the lines of `diff`, in the order of the jobs.
 *
 * What a job checks does not depend on THREADS. Standard output, for tools/checklib.py (Check.drive):
 *   @start I        job I starts
 *   ...             what it has to say
 *   @done I STATUS  it ended, STATUS 1 if it failed; the lines since the last `@` line are its own
 *   @crash I SIG    it raised the signal SIG, and the driver ends
 *   @hang I         a part of it (CHUNKS) ran for more than SECONDS seconds, and the driver ends
 * A driver that ends otherwise died of a job that started and is not done.
 * Exit status: 0 when every job ended, whatever the results; 2 for a mistake in the arguments; 3 after
 * @crash and @hang. */
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "mathri.h"
#include "pool.h"

#if defined(__SSE2__) && (defined(__x86_64__) || defined(__i386__))
#include <xmmintrin.h>
enum { F_INV = 0x01, F_DZ = 0x04, F_OF = 0x08, F_UF = 0x10 };
#define FL_CLEAR() _mm_setcsr(_mm_getcsr() & ~0x3fu)
#define FL_TEST() ((int)_mm_getcsr())
#else
enum { F_INV = FE_INVALID, F_DZ = FE_DIVBYZERO, F_OF = FE_OVERFLOW, F_UF = FE_UNDERFLOW };
#define FL_CLEAR() feclearexcept(FE_ALL_EXCEPT)
#define FL_TEST() fetestexcept(FE_ALL_EXCEPT)
#endif

/* The scalar function and the SPMD versions the target has. */
#if defined(MATHRI_VEC512)
enum { NV = 4 };
#elif defined(MATHRI_VEC256)
enum { NV = 3 };
#else
enum { NV = 2 };
#endif
enum { CHUNKS = 16, FIRST = 240 };
enum { SPMD, MODES, FLAGS, DIFF, NTEST };
static const char *const test_name[NTEST] = {"spmd", "modes", "flags", "diff"};

static const int dir_mode[3] = {FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
static const char *const dir_name[3] = {"RU", "RD", "RZ"};
static const int flag_mode[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
enum { MISS_INV, MISS_DZ, MISS_OF, MISS_UF, SPUR_INV, SPUR_DZ, SPUR_OF, NAN_FLAG, NFLAG };
static const char *const flag_name[NFLAG] = {
  "missing invalid", "missing divbyzero", "missing overflow", "missing underflow",
  "spurious invalid", "spurious divbyzero", "spurious overflow", "a flag on a quiet NaN"};
/* The families whose tiny nonzero results may be exact. */
enum { TINY_NONE, TINY_HYPOT, TINY_EXP2, TINY_POW, TINY_ROOTN, TINY_COMPOUND, NTINY };
static const char *const tiny_name[NTINY] = {"", "hypot", "exp2", "pow", "rootn", "compoundn"};

/* The special integers of a second argument; `diff` takes the first 11, as tests/DiffEval2.lean. */
static const uint64_t specialn[] = {0, 1, (uint64_t)-1, 2, (uint64_t)-2, 3, (uint64_t)-3, 0x1000001,
  0x20000000000001u, 0x7fffffffffffffffu, 0x8000000000000000u, 127, (uint64_t)-150};
enum { NSPI = sizeof specialn / sizeof *specialn };

/* A list of inputs, read once for all the jobs that name its file. */
typedef struct list_t {
  char *path;
  int bits;
  uint64_t *w;
  size_t n;
  struct list_t *next;
} list_t;

typedef struct {
  long id;
  int test;
  char *name;
  int bits, args, in; /* args: 1; 2 of the format; 3 the second one an int64_t */
  mathri_fnptr fn[NV];
  long n;
  const list_t *list;
  int splat, alone, dir, any, sw, apart, pole, zero_uf, tiny;
  /* its progress and results */
  int started, left;
  int bad;
  uint64_t lanes, vbad[NV];
  char first[NV][FIRST];
  char *text;
  size_t len, cap;
} job_t;

typedef struct {
  job_t *job;
  int part, parts;
} chunk_t;

static void die(const char *what, const char *arg) {
  fprintf(stderr, "driver: %s: %s\n", what, arg);
  exit(2);
}

static void *grab(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) die("malloc", "out of memory");
  return p;
}

/* Add to what the job has to say. */
#if defined(__GNUC__)
__attribute__((format(printf, 2, 3)))
#endif
static void say(job_t *j, const char *fmt, ...) {
  if (j->cap - j->len < 512) {
    j->cap = 2 * j->cap + 4096;
    j->text = realloc(j->text, j->cap);
    if (!j->text) die("realloc", "out of memory");
  }
  va_list ap;
  va_start(ap, fmt);
  int k = vsnprintf(j->text + j->len, j->cap - j->len, fmt, ap);
  va_end(ap);
  if (k < 0 || (size_t)k >= j->cap - j->len) die("a line too long", j->name);
  j->len += (size_t)k;
}

static uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static uint64_t xorshift(uint64_t *s) {
  *s ^= *s << 13;
  *s ^= *s >> 7;
  *s ^= *s << 17;
  return *s;
}

static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

/* The results of a part of a job of `spmd`. */
static void spmd_add(job_t *j, uint64_t n, const uint64_t *bad, char (*first)[FIRST]) {
  pthread_mutex_lock(&mu);
  j->lanes += n;
  for (int v = 1; v < NV; v++) {
    if (bad[v] && !j->vbad[v]) memcpy(j->first[v], first[v], FIRST);
    j->vbad[v] += bad[v];
  }
  pthread_mutex_unlock(&mu);
}

#define BITS 32
#include "driver.h"
#define BITS 64
#include "driver.h"

/* ---- crashes and hangs ---- */

/* What each thread runs: its job and since when, in ticks of the watchdog. A tick is a second slept, so
 * that the time a computer is suspended does not count. */
typedef struct {
  job_t *job;
  long since;
} slot_t;
static slot_t *slots;
static int nslots, used;
static long ticks, limit;
static __thread slot_t *slot;

/* The last words: written at once, not through stdio, whose lock another thread may hold. */
static void last_words(const char *what, long id, int sig) {
  char s[96];
  int k = snprintf(s, sizeof s, "\n@%s %ld %d\n", what, id, sig);
  if (write(1, s, (size_t)k) != k) _exit(4);
  _exit(3);
}

static void on_signal(int sig) {
  job_t *j = slot ? slot->job : NULL;
  if (j) last_words("crash", j->id, sig);
  _exit(4);
}

static void *watch(void *arg) {
  for (;;) {
    nanosleep(&(struct timespec){.tv_sec = 1}, NULL);
    long now = __atomic_add_fetch(&ticks, 1, __ATOMIC_RELAXED);
    for (int i = 0; i < nslots; i++) {
      long since = __atomic_load_n(&slots[i].since, __ATOMIC_ACQUIRE);
      job_t *j = __atomic_load_n(&slots[i].job, __ATOMIC_ACQUIRE);
      if (j && now - since > limit && __atomic_load_n(&slots[i].since, __ATOMIC_ACQUIRE) == since)
        last_words("hang", j->id, 0);
    }
  }
  return arg;
}

/* ---- running ---- */

static job_t *jobs;
static size_t njobs, flushed;
static FILE *diff_file;

static void finish(job_t *j) {
  if (j->test == SPMD) {
    for (int v = 1; v < NV; v++) {
      int lanes = (j->bits == 64 ? 1 : 2) << v;
      if (!j->vbad[v]) continue;
      j->bad = 1;
      say(j, "%s_x%d: %llu of %llu lanes differ from the scalar, first %s\n", j->name, lanes,
          (unsigned long long)j->vbad[v], (unsigned long long)j->lanes, j->first[v]);
    }
    if (!j->bad)
      say(j, "%s: %d SPMD version(s) as the scalar on %llu lanes (%zu listed inputs)\n", j->name, NV - 1,
          (unsigned long long)j->lanes, j->list ? j->list->n : 0);
  }
  pthread_mutex_lock(&mu);
  if (j->test != DIFF) {
    fwrite(j->text, 1, j->len, stdout);
    free(j->text);
    j->text = NULL;
  }
  j->left = -1;
  /* the lines of `diff` in the order of the jobs */
  for (; flushed < njobs && jobs[flushed].left == -1; flushed++) {
    job_t *d = &jobs[flushed];
    if (d->test != DIFF) continue;
    if (fwrite(d->text, 1, d->len, diff_file) != d->len || fflush(diff_file)) die("cannot write", "DIFF");
    free(d->text);
    d->text = NULL;
  }
  printf("@done %ld %d\n", j->id, j->bad);
  fflush(stdout);
  pthread_mutex_unlock(&mu);
}

static void *run(void *arg) {
  chunk_t *c = arg;
  job_t *j = c->job;
  if (!slot) slot = &slots[__atomic_fetch_add(&used, 1, __ATOMIC_RELAXED)];
  pthread_mutex_lock(&mu);
  if (!j->started) {
    j->started = 1;
    printf("@start %ld\n", j->id);
    fflush(stdout);
  }
  pthread_mutex_unlock(&mu);
  __atomic_store_n(&slot->since, __atomic_load_n(&ticks, __ATOMIC_RELAXED), __ATOMIC_RELEASE);
  __atomic_store_n(&slot->job, j, __ATOMIC_RELEASE);
  int f64 = j->bits == 64;
  switch (j->test) {
  case SPMD: {
    uint64_t n = f64 ? spmd_groups_64(j) : spmd_groups_32(j);
    uint64_t lo = n * (uint64_t)c->part / (uint64_t)c->parts, hi = n * (uint64_t)(c->part + 1) / (uint64_t)c->parts;
    (f64 ? spmd_64 : spmd_32)(j, lo, hi, c->part);
    break;
  }
  case MODES: (f64 ? modes_64 : modes_32)(j); break;
  case FLAGS: (f64 ? flags_64 : flags_32)(j); break;
  default: (f64 ? diff_64 : diff_32)(j); break;
  }
  __atomic_store_n(&slot->job, NULL, __ATOMIC_RELEASE);
  if (__atomic_sub_fetch(&j->left, 1, __ATOMIC_ACQ_REL) == 0) finish(j);
  return NULL;
}

/* ---- the jobs ---- */

static void push(list_t *l, size_t *cap, uint64_t w) {
  if (l->n == *cap) {
    *cap = 2 * *cap + 1024;
    l->w = realloc(l->w, *cap * sizeof *l->w);
    if (!l->w) die("realloc", "out of memory");
  }
  l->w[l->n++] = w;
}

static const list_t *list_of(const char *path, int bits) {
  static list_t *all;
  for (list_t *l = all; l; l = l->next)
    if (l->bits == bits && !strcmp(l->path, path)) return l;
  list_t *l = grab(sizeof *l);
  *l = (list_t){.path = strdup(path), .bits = bits, .next = all};
  all = l;
  size_t cap = 0;
  if (bits == 32) {
    static const uint32_t specials[] = {0x00000000, 0x00000001, 0x007fffff, 0x00800000, 0x3f800000,
      0x7f7fffff, 0x7f800000, 0x7f800001, 0x7fc00000, 0x7fffffff};
    for (size_t i = 0; i < sizeof specials / sizeof *specials; i++) {
      push(l, &cap, specials[i]);
      push(l, &cap, specials[i] | 0x80000000u);
    }
  }
  if (!*path) return l;
  FILE *f = fopen(path, "r");
  if (!f) die("cannot read", path);
  char line[256];
  while (fgets(line, sizeof line, f)) {
    char *h = strchr(line, '#'), *end;
    if (h) *h = 0;
    if (bits == 64) { /* one double a line */
      double x = strtod(line, &end);
      if (end == line || !isfinite(x)) continue;
      push(l, &cap, bits_64(x));
      continue;
    }
    if (sscanf(line, "%255s", line) != 1) continue;
    size_t k = strlen(line);
    int lit = strchr(line, '.') || strchr(line, 'p');
    while (k && strchr("uUfF", line[k - 1]) && (lit || strncmp(line, "0x", 2) || strchr("uU", line[k - 1])))
      line[--k] = 0;
    uint32_t w = lit ? bits_32(strtof(line, &end)) : (uint32_t)strtoul(line, &end, 0);
    if (end == line || *end) die("not a word", line);
    for (int s = 0; s < 2; s++, w ^= 0x80000000u)
      for (int d = -1; d <= 1; d++) push(l, &cap, w + (uint32_t)d);
  }
  fclose(f);
  return l;
}

static void parse(job_t *j, char *line) {
  char *f[16], *end;
  int nf = 0;
  for (char *p = line; p && nf < 16; nf++) {
    f[nf] = p;
    if ((p = strchr(p, '\t'))) *p++ = 0;
  }
  if (nf < 3) die("a job without a program", line);
  *j = (job_t){.id = strtol(f[0], &end, 10), .test = -1, .name = strdup(f[2]), .n = -1};
  if (*end) die("not a number", f[0]);
  for (int t = 0; t < NTEST; t++)
    if (!strcmp(f[1], test_name[t])) j->test = t;
  if (j->test < 0) die("unknown test", f[1]);
  for (unsigned i = 0; i < mathri_nimpls; i++) {
    const mathri_impl *p = &mathri_impls[i];
    if (strcmp(p->name, j->name)) continue;
    int v = 0;
    while (v < NV && (v ? (p->bits == 64 ? 1 : 2) << v : 1) != p->lanes) v++;
    if (v == NV || p->args < 1 || p->args > 3 || p->acc < -2) die("not a program for these tests", j->name);
    j->bits = p->bits, j->args = p->args, j->in = p->acc == -2, j->fn[v] = p->fn;
  }
  for (int v = 0; v < NV; v++)
    if (!j->fn[v]) die("no such program, or not every version of it", j->name);
  const char *path = "";
  for (int i = 3; i < nf; i++) {
    char *val = strchr(f[i], '=');
    if (!val) die("not an option", f[i]);
    *val++ = 0;
    if (!strcmp(f[i], "list")) { path = val; continue; }
    if (!strcmp(f[i], "tiny")) {
      while (j->tiny < NTINY && strcmp(val, tiny_name[j->tiny])) j->tiny++;
      if (j->tiny == NTINY) die("unknown family", val);
      continue;
    }
    long k = strtol(val, &end, 10);
    if (end == val || *end) die("not a number", val);
    if (!strcmp(f[i], "n")) j->n = k;
    else if (!strcmp(f[i], "splat")) j->splat = k != 0;
    else if (!strcmp(f[i], "alone")) j->alone = k != 0;
    else if (!strcmp(f[i], "dir")) j->dir = k != 0;
    else if (!strcmp(f[i], "any")) j->any = k != 0;
    else if (!strcmp(f[i], "switch")) j->sw = (int)k;
    else if (!strcmp(f[i], "apart")) j->apart = (int)k;
    else if (!strcmp(f[i], "pole")) j->pole = (int)k;
    else if (!strcmp(f[i], "zero_uf")) j->zero_uf = k != 0;
    else die("unknown option", f[i]);
  }
  if (j->n < 0) die("a job without n", j->name);
  if (j->test == FLAGS && j->in) die("an interval version has no flags to test", j->name);
  if (j->test == SPMD && j->args == 1) j->list = list_of(path, j->bits);
}

int main(int argc, char **argv) {
  if (argc < 4) die("usage", "driver JOBS THREADS SECONDS [DIFF]");
  int threads = atoi(argv[2]);
  limit = atol(argv[3]);
  if (threads < 1 || limit < 1) die("not a number of threads or of seconds", argv[threads < 1 ? 2 : 3]);
  FILE *f = fopen(argv[1], "r");
  if (!f) die("cannot read", argv[1]);
  static char line[8192];
  size_t cap = 0, nchunks = 0;
  while (fgets(line, sizeof line, f)) {
    line[strcspn(line, "\r\n")] = 0;
    if (njobs == cap) {
      jobs = realloc(jobs, (cap = 2 * cap + 64) * sizeof *jobs);
      if (!jobs) die("realloc", "out of memory");
    }
    parse(&jobs[njobs++], line);
  }
  fclose(f);
  chunk_t *chunks = grab(njobs * CHUNKS * sizeof *chunks);
  for (size_t i = 0; i < njobs; i++) {
    int parts = jobs[i].test == SPMD ? CHUNKS : 1;
    if (jobs[i].test == DIFF && !diff_file && (argc < 5 || !(diff_file = fopen(argv[4], "wb"))))
      die("cannot write", argc < 5 ? "DIFF" : argv[4]);
    jobs[i].left = parts;
    for (int k = 0; k < parts; k++) chunks[nchunks++] = (chunk_t){&jobs[i], k, parts};
  }
  nslots = threads;
  slots = calloc((size_t)threads, sizeof *slots);
  if (!slots) die("calloc", "out of memory");
  static const int sigs[] = {SIGSEGV, SIGILL, SIGFPE, SIGABRT,
#ifdef SIGBUS
    SIGBUS,
#endif
#ifdef SIGTRAP
    SIGTRAP,
#endif
  };
  for (size_t i = 0; i < sizeof sigs / sizeof *sigs; i++) signal(sigs[i], on_signal);
  pthread_t w;
  if (pthread_create(&w, NULL, watch, NULL)) die("pthread_create", "the watchdog");
  pool_run(chunks, sizeof *chunks, (int)nchunks, threads, run);
  if (diff_file && fclose(diff_file)) die("cannot write", argv[4]);
  return 0;
}
