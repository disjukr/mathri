/* The inputs and the special results of binary64 exp2, and with -DMATHRI_TEST_EXP exp (`Exp2Spec64 f p`,
 * `ExpSpec64 f p`): +inf from the first binary64 where f(x) >= 2^1024 on, +0 from the last one where
 * f(x) <= 2^-1075 down.
 *
 * Every program of the function runs on every input, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_exp2_64 N THREADS [HARD_CASES]   (N inputs per class)
 * Build: tools/checklib.py (onepass).
 */
#include "onepass.h"

#define SEED 0x6578703200u

enum { C_BITS, C_RANGE, C_ONE, C_SUB, C_TINY, C_GRID, C_INT, C_FIXED, NCLASS };

#ifdef MATHRI_TEST_EXP
#define MPFR_F mpfr_exp
#define X_HI 0x1.62e42fefa39fp9    /* the least binary64 above 1024·log 2 */
#define X_LO -0x1.74910d52d3052p9  /* the greatest binary64 below -1075·log 2 */
#define X_SUB -0x1.6232bdd7abcd2p9 /* the least binary64 above -1022·log 2 */
#define UNIT 0x1.62e42fefa39efp-13 /* log 2/4096 */
static const char *names[NCLASS] = {"any word", "(-1075, 1024)·log 2", "[-1, 1]",
                                    "(-1075, -1020)·log 2", "|x| in [2^-60, 2^-10)",
                                    "near k·log 2/4096", "near integers", "fixed cases"};

/* The ends of the domain and of its branches, both sides. */
static const uint64_t fixed[] = {
    0x40862e42fefa39ef, 0x40862e42fefa39f0, 0x40862e42fefa39f1, /* 1024·log 2 */
    0xc0874910d52d3051, 0xc0874910d52d3052, 0xc0874910d52d3053, /* -1075·log 2 */
    0xc0874385446d71c3, 0xc0874385446d71c4,                     /* -1074·log 2 */
    0xc086232bdd7abcd2, 0xc086232bdd7abcd3, 0xc086232bdd7abcd1, /* -1022·log 2 */
    0xc0874385446d71c2, 0xc0861da04cbafe43, 0xc0861da04cbafe44, /* -1074·log 2, -1021·log 2 */
    0x3d90000000000000, 0x3d8fffffffffffff, 0xbd90000000000000, 0xbd8fffffffffffff, /* 2^-38 */
    0x3ca0000000000000, 0x3c9fffffffffffff, 0xbca0000000000000, 0xbc9fffffffffffff, /* 2^-53 */
    0x3cb0000000000000, 0xbcb0000000000000, 0xbd8ffffffffffff0, 0x3d8ffffffffffff0,
#else
#define MPFR_F mpfr_exp2
#define X_HI 1024.0
#define X_LO -1075.0
#define X_SUB -1022.0
#define UNIT 0x1p-12
static const char *names[NCLASS] = {"any word", "(-1075, 1024)", "[-1, 1]", "(-1075, -1020)",
                                    "|x| in [2^-60, 2^-10)", "near k/4096", "near integers",
                                    "fixed cases"};

/* The ends of the domain and of its branches, both sides. */
static const uint64_t fixed[] = {
    0x408fffffffffffff, 0x4090000000000000, 0x4090000000000001, /* 1024 */
    0xc090cbffffffffff, 0xc090cc0000000000, 0xc090cc0000000001, /* -1075 */
    0xc090c80000000000, 0xc090c7ffffffffff, 0xc090c80000000001, /* -1074 */
    0xc08ff00000000000, 0xc08ff00000000001, 0xc08fefffffffffff, /* -1022 */
    0xc08ff80000000000, 0xc08ff40000000000,                     /* -1023, -1022.5 */
    0xc08fe80000000000, 0xc08fe80000000001, 0xc08fe7ffffffffff, /* -1021 */
#endif
    0x3c70000000000000, 0x3c6fffffffffffff, 0xbc70000000000000, 0xbc6fffffffffffff, /* 2^-56 */
    0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x7fefffffffffffff,
    0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
    0x3ff0000000000000, 0xbff0000000000000, 0x3fe0000000000000, 0xbfe0000000000000,
};

static const char *class_name(int c) { return names[c]; }
static uint64_t class_size(int c) { return c == C_FIXED ? sizeof fixed / sizeof fixed[0] : 0; }

static double input(int cls, uint64_t *st, uint64_t it) {
  double xd;
  switch (cls) {
  case C_BITS: xd = of_bits(next(st)); break;
  case C_RANGE: xd = unif_in(st, X_LO, X_HI); break;
  case C_ONE: xd = unif_in(st, -1, 1); break;
  case C_SUB: xd = unif_in(st, X_LO, X_SUB + 2 * (X_HI / 1024)); break;
  case C_TINY: {
    uint64_t e = (uint64_t)(1023 - 60 + (int)(next(st) % 50));
    xd = of_bits((next(st) & 0x800fffffffffffffu) | (e << 52));
    break;
  }
  case C_GRID: {
    /* k/4096 moved by up to 8 ulps: the branch points of the reduction */
    double k = (double)((int64_t)(next(st) % (2099u * 4096u)) - 1075 * 4096) * UNIT;
    int64_t d = (int64_t)(next(st) % 17) - 8;
    xd = k == 0 ? of_bits((uint64_t)(d < 0 ? -d : d)) : of_bits(bits(k) + (uint64_t)d);
    break;
  }
  case C_INT: {
    /* an integer k in [-1080, 1030] moved by up to 2 ulps: the exact results of exp2 */
    double k = (double)((int64_t)(next(st) % 2111u) - 1080);
    int64_t d = (int64_t)(next(st) % 5) - 2;
    xd = k == 0 ? of_bits((uint64_t)(d < 0 ? -d : d)) : of_bits(bits(k) + (uint64_t)d);
    break;
  }
  default: xd = of_bits(fixed[it]); break;
  }
  return xd;
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y; (void)a;
  return MPFR_F(s, x, r);
}

static int special(const arg_t *a, U *w) {
  if (isnan(a->x)) { *w = bits(NAN); return S_WORD; }
  if (a->x >= X_HI) { *w = INFW; return S_WORD; }
  if (a->x <= X_LO) { *w = 0; return S_WORD; }
  return S_NONE;
}

#include "onepass_run.h"
