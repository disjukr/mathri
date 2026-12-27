#!/usr/bin/env python3
"""Emit the certified C into c/ and check every binary64 function (manifest64.txt) against its
promise on random and targeted inputs, with MPFR as the reference (its cos for the functions
mathri_cos*, its tan for mathri_tan*; its sinpi, cospi and tanpi for mathri_{sin,cos,tan}pi_*, by
tests/random_pi64.c; its exp2 and exp for mathri_exp2_* and mathri_exp_*, by
tests/random_exp2_64.c; its log2 and log for mathri_log2_* and mathri_log_*, by
tests/random_log2_64.c; its atan, asin and acos for mathri_atan_*, mathri_asin_* and
mathri_acos_*, by tests/random_atan64.c; sinh, cosh, tanh, asinh, acosh and atanh for
mathri_sinh_* … mathri_atanh_*, by tests/random_hyp64.c; exp10, expm1, exp2m1, exp10m1, log10,
log1p, log2p1, log10p1, atanpi, asinpi, acospi, rsqrt, cbrt, erf, erfc, tgamma and lgamma by tests/random_cm64.c, with CORE-MATH's correctly rounded function as the
reference (CORE_MATH: a CORE-MATH checkout, default ../core-math) and MPFR deciding where the two
differ), its SPMD versions
against it, the rounding-mode guard, the exception flags against C's Annex F on sampled inputs
(tests/flags_sample.c), and the differential test of the printer; every public name
against the program it runs (tests/exports.c, both formats); the functions of two binary64 arguments
(manifest2.txt) as tools/check_c.py checks those of binary32 (tests/random_hypot.c for hypot,
tests/random_atan2.c for atan2).

Usage: tools/check_c64.py [OUTDIR [N]]   (objects and tests, default build/c; N inputs per class,
default 3200000, in a fixed set of jobs (tests/pool.h): the same inputs whatever NTHREADS)

Each function is tested by one program (tests/onepass_run.h), which computes the reference of an input
once and runs every program of the function on it, in round-to-nearest and in each directed mode the
program is proved in: a correctly rounded function that takes them from an interval version (its C has
MATHRI_RM_DIR) or rounds in every mode itself (Mathri.Registry.crModes64), one within 2^p ulp that
runs there a program proved in the caller's mode (MATHRI_RM_ALT, MATHRI_RM_ALT64), and an interval version.

A function with a correctly rounded or an interval version also runs on its hard-to-round inputs, with
their neighbours: those of $SIN_WC (EXP2_WC, … LGAMMA_WC), by default CORE-MATH's
(src/binary64/sin/sin.wc of $CORE_MATH), if there is a checkout.
With NOFMA=1 (default OUTDIR build/c-nofma), as for a target without FMA, and with LEAN=0, without
Lean: see tools/check_c.py.
A function whose C, test sources, inputs and compiler have not changed since it passed is not
checked again (tools/checklib.py; CHECK_ALL=1 checks every function).
In the other tests an interval version (p = in) gets -DMATHRI_TEST_IN, and no flag test (it is not a C
function); a function correctly rounded in every mode gets -DMATHRI_TEST_DIR in the rounding-mode test
and the flag test: its SPMD versions give the scalar function's bits in each mode, and its flags are
those of that mode; one proved in every mode within 2^p ulp gets -DMATHRI_TEST_DIR -DMATHRI_TEST_ANY in the
rounding-mode test.
ONLY=REGEX checks only the binary64 functions whose name matches REGEX from the start, of one
argument or two, and fails if none does. Run under tools/leanw.py: it builds and runs Lean (unless LEAN=0).
"""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import (LAYERS, ROOT, Check, Onepass, Program, alt_mode, check2, fail,  # noqa: E402
                      file_hash, flag_defs, of_build, rows2, run, say, switch_defs, try_mode)

PI = re.compile(r'mathri_(sin|cos|tan)pi_')
# atan, asin and acos (not mathri_atanf_ and the like: the underscore ends the name)
ATAN = ('mathri_atan_', 'mathri_asin_', 'mathri_acos_')
# The hyperbolic functions and their inverses, all by tests/random_hyp64.c: before cos and tan,
# which their names start with.
HYP = ('sinh', 'cosh', 'tanh', 'asinh', 'acosh', 'atanh')
POSIX = '-D_POSIX_C_SOURCE=200809L'
# The families checked by tests/random_cm64.c against CORE-MATH's correctly rounded function
# (cr_<f>, src/binary64/<f>/<f>.c of $CORE_MATH, default ../core-math), MPFR deciding where they differ.
CM = ('exp10', 'expm1', 'exp2m1', 'exp10m1', 'log10', 'log1p', 'log2p1', 'log10p1', 'atanpi', 'asinpi', 'acospi',
      'rsqrt', 'cbrt', 'erf', 'erfc', 'tgamma', 'lgamma')


def cm_of(name):
    """The CORE-MATH function of a family of CM, or None."""
    return next((f for f in CM if name.startswith(f'mathri_{f}_')), None)


def core_math():
    d = Path(os.environ.get('CORE_MATH') or ROOT.parent / 'core-math')
    if not (d / 'src' / 'binary64').is_dir():
        fail(f'no CORE-MATH checkout in {d}: set CORE_MATH to one')
    return d


def wc_of(name):
    """The file of hard-to-round inputs of the function: $SIN_WC, $EXP2_WC, … or CORE-MATH's, None
    without its checkout."""
    f = name.split('_')[1]
    if given := os.environ.get(f'{f.upper()}_WC'):
        if not Path(given).is_file():
            fail(f'{f.upper()}_WC={given}: no such file')
        return Path(given)
    wc = Path(os.environ.get('CORE_MATH') or ROOT.parent / 'core-math') / 'src' / 'binary64' / f / f'{f}.wc'
    return wc if wc.exists() else None


def random_test(name):
    """The source of the function's random test."""
    if cm_of(name):
        return 'random_cm64.c'
    if PI.match(name):
        return 'random_pi64.c'
    if name.startswith(('mathri_exp2_', 'mathri_exp_')):
        return 'random_exp2_64.c'
    if name.startswith(('mathri_log2_', 'mathri_log_')):
        return 'random_log2_64.c'
    if name.startswith(ATAN):
        return 'random_atan64.c'
    if name.startswith(tuple(f'mathri_{h}_' for h in HYP)):
        return 'random_hyp64.c'
    return 'random_sin64.c'


def test_defs(name):
    """The -D flags of the random test."""
    f = name.split('_')[1]
    if mt := PI.match(name):
        return [f'-DKIND={["sin", "cos", "tan"].index(mt.group(1))}']
    return [] if f in ('sin', 'exp2', 'log2', 'atan') else [f'-DMATHRI_TEST_{f.upper()}']


def main():
    c = Check('build/c')
    n = sys.argv[2] if len(sys.argv) > 2 else '3200000'
    c.emit()
    c.objects(*LAYERS)
    c.check_object()
    c.check_exports()
    c.check_default_link()
    # The lane counts the target has.
    macros = c.macros()
    lanes = [2] + [4] * ('define MATHRI_VEC256 ' in macros) + [8] * ('define MATHRI_VEC512 ' in macros)
    scripts = ['tools/check_c64.py', 'tools/checklib.py']
    common_c = c.common(*scripts, 'tests/spmd_ref.h', 'tests/vec_sin64.c', 'tests/rmode.c',
                        'tests/flags_sample.c')
    common_d = c.common(*scripts, 'tests/diff_sin64.c', 'tests/DiffEval64.lean')

    def altm(name):
        """Whether a function runs, outside round-to-nearest, a program proved in the caller's mode
        (MATHRI_RM_ALT, MATHRI_RM_ALT64, MATHRI_RM_TRY): its random test runs in each directed mode too."""
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        return name.split('_')[2] not in ('cr', 'in') and (alt_mode(ctext, c.nofma) or try_mode(ctext, c.nofma))

    def key64(name, p, req):
        """The key of a function's checks but the random test: it covers its file of hard cases."""
        wc = wc_of(name)
        return c.key(common_c, name, f'{name} {p} {req} {n} '
                     f'{file_hash(wc) if p in ("cr", "in") and wc else ""}{" alt" if altm(name) else ""}')

    def cm_src(f):
        return core_math() / 'src' / 'binary64' / f / f'{f}.c'

    def cm_obj(f):
        """CORE-MATH's cr_<f>, compiled with its own flags (every rounding mode)."""
        o = c.o(f'cm_{f}.o')
        run(c.cc, '-O2', '-std=gnu11', '-frounding-math', '-ffp-contract=off', '-w', '-c', cm_src(f),
            '-o', o)
        return o

    rows = [r for r in c.manifest('manifest64.txt', 3) if r[2] != ('fma' if c.nofma else 'nofma')]
    only = os.environ.get('ONLY')
    if only:
        rows = [r for r in rows if re.match(only, r[0])]
        if not rows and not rows2(c, 64):
            fail(f'ONLY={only}: no binary64 function matches')
    todo, diffs = [], []
    for name, p, req in rows:
        if not c.cached(name, 'diff', c.key(common_d, name, f'{name} {p} {req}')):
            diffs.append(name)
        if c.cached(name, 'c64', key64(name, p, req)):
            say(f'{name}: passed before')
        else:
            todo.append((name, p, req))

    def dirm(name, p):
        """Whether a correctly rounded function is correctly rounded in every mode: it takes the directed
        modes from an interval version (MATHRI_RM_DIR), or its program rounds in every mode itself
        (Mathri.Registry.crModes64, mathri-emit's comment)."""
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        return p == 'cr' and (re.search(r'MATHRI_RM_DIRA?\(', of_build(ctext, c.nofma)) is not None or
                              'by the same program without the rounding-mode guard' in ctext)

    # Random words and the hard cases against MPFR, all the programs of a function in one pass. An interval
    # version gives the same ends in every mode; a program that keeps its guard gives the results of
    # round-to-nearest in the others (tests/rmode.c).
    tabs = {}
    for name, p, req in rows:
        modes = 15 if p == 'in' or dirm(name, p) or altm(name) else 1
        tabs.setdefault(name.split('_')[1], []).append(Program(name, p, modes, len(c.spmd_fn(name, p, 64)) > 1))
    jobs = []
    for tab, progs in tabs.items():
        name, f = progs[0].name, cm_of(progs[0].name)
        hard = wc_of(name) if any(r.p in ('cr', 'in') for r in progs) else None
        jobs.append(Onepass(tab, random_test(name), test_defs(name) + ([f'-DCM_F=cr_{f}'] if f else []),
                            [cm_obj(f)] if f else [], hard, file_hash(cm_src(f)) if f else '', 64, 1, progs))
    c.onepass(jobs, n)

    # A function without its guard differs on most inexact results, so a few thousand words would show it.
    c.objects(('mathri_norm', '-DMATHRI_RM_GUARD=0'))
    tasks = []
    for name, p, req in todo:
        # SPMD: every NAME_xL (L = 2, 4, 8, as the target has them) against NAME, bit for bit, on random
        # words; with the target's layer, the reference layer (MATHRI_VEC_REFERENCE), the reference layer
        # without clang's vector builtins (MATHRI_VEC_NO_BUILTINS) and per-lane code only
        # (MATHRI_VEC_FALLBACK). The file of hard cases (millions of words for some functions) goes to
        # the target's layer only: the other layers differ from it in how lanes are spelled, not in the
        # paths the words take.
        wc = wc_of(name) if p in ('cr', 'in') else None
        ival = ['-DMATHRI_TEST_IN'] if p == 'in' else []
        for o, _ in LAYERS:
            for L in lanes:
                tasks.append((f'{name}, {o}', f'vec64_{name}_{o}_{L}',
                              [POSIX, c.spmd_fn(name, p, 64), f'-DLANES={L}', ival, c.inc, 'tests/vec_sin64.c',
                               c.lib(o), '-lpthread'], [n, 1], wc if o == 'mathri' else None, False))
        # Rounding modes: in RU, RD and RZ every function and its SPMD versions give the RN bits (the
        # guard), or those of the mode.
        rdefs = ['-DMATHRI_TEST_DIR'] if dirm(name, p) else []
        rdefs += ['-DMATHRI_TEST_DIR', '-DMATHRI_TEST_ANY', *switch_defs(
            (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8'),
            c.impl(name), c.nofma)] if altm(name) else []
        for i, fn in enumerate(c.rmode_fns(name, p, 64)):
            tasks.append((f'{name}, modes', f'rmode_{name}_{i}',
                          ['-frounding-math', '-DMATHRI_TEST_F64', ival, rdefs, fn, c.inc, 'tests/rmode.c', c.lib(),
                           '-lm'], [16384 if name.endswith('cr_acc') else 65536], None, False))
        # Exception flags (C's Annex F, all but inexact), on sampled inputs; an interval version
        # has none (it is not a C function). Only _cr promises them.
        if p != 'in':
            dflags = ['-DMATHRI_TEST_DIR', '-frounding-math'] if dirm(name, p) else []
            tasks.append((f'{name}, flags', f'flags64_{name}',
                          ['-DF64', *flag_defs(name), dflags, f'-DFN={c.impl(name)}', c.inc, 'tests/flags_sample.c',
                           c.lib(), '-lm'], [1000000], None, p != 'cr'))
    c.run_all(tasks)
    for name, p, req in todo:
        c.passed(name, 'c64', key64(name, p, req))

    check2(c, 64, lanes, scripts)

    # Differential: the C against FloatLib's semantics, bit for bit. The correctly rounded
    # functions get fewer words: FloatLib's semantics is slow on their accurate path.
    if not diffs:
        say('differential test: passed before')
        return
    nd, ndcr = 20000, 1000
    with open(c.o('diff64_c.txt'), 'wb') as f:
        for name, p, req in rows:
            if name in diffs:
                c.link(f'diff64_{name}', f'-DFN={c.impl(name)}', ['-DMATHRI_TEST_IN'] * (p == 'in'), c.inc,
                       'tests/diff_sin64.c', c.lib())
                c.run_exe(f'diff64_{name}', ndcr if p in ('cr', 'in') else nd, stdout=f)
    if not c.differential('diff64_c.txt', 'diff64_lean.txt',
                          ['diff-eval64', nd, ndcr, 'nofma' if c.nofma else 'all', diffs]):
        return
    for name, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {p} {req}'))


if __name__ == '__main__':
    main()
