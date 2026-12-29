#!/usr/bin/env python3
"""Estimated Apple M4 cycles of the library's programs (tools/m4cyc), without the hardware.

    tools/m4est.py exp_cr exp_in exp_p0:4 hypotf_in:8        programs of c/ (mathri_impl_<name>), `:L` lanes
    tools/m4est.py --new x.c exp_in exp_in:4                 the same names in x.c, printed by tools/emit1.py
    tools/m4est.py --c build/mini rcbrt_p0 sincos_p0         programs of another tree (tools/mini_emit.py)

The special functions (c/special) and `sincos` pairs (chained through both) are included.

Prints latency and throughput as in docs/timings.md (its inputs, `in` chained through lo, throughput per
element), instructions per call and mispredicts per call, and beside them the measured cell of docs/*.md
(round to nearest, with FMA). A docs cell may be of an older program: the pages say which.

An estimate, to compare designs: against the docs, the mean error of the scalar programs is 3-6% in latency and
10-13% in throughput, of the SPMD ones 7-17% in both, with the throughput 12-16% too low; single cells are off by
up to 40%, some throughputs by a factor of 2. Compare a new program with the estimate of the old one, not with
its measured cell, and take differences under 10% for none. Never put an estimate in a table of the docs.

The latency chains the result into the first argument, times 2^-200 (binary32: 2^-100). A result of about 1/that or more, or an
infinity, would change the argument: for such a scalar function --finite clears the top exponent bit of the result first, which
adds about 2 cycles to the latency.

Setup: python3 -m venv .venv; .venv/bin/pip install -r tools/m4cyc/requirements.txt ziglang (or zig in PATH).
Objects are kept in build/m4/. Options go before the names. --range LO:HI (one per argument) replaces the inputs.
"""
import argparse, glob, math, random, re, shlex, shutil, struct, subprocess, sys, tempfile
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if not sys.prefix.startswith(str(ROOT)) and (ROOT / '.venv/bin/python').exists():
    sys.exit(subprocess.call([str(ROOT / '.venv/bin/python'), __file__, *sys.argv[1:]]))
sys.path.insert(0, str(ROOT / 'tools' / 'm4cyc'))
import m4cyc                                                                                    # noqa: E402

ZIG = 'zig' if shutil.which('zig') else f'{shlex.quote(sys.executable)} -m ziglang'
CC = shlex.split(m4cyc.CC.replace('zig', ZIG, 1))
FLAGS = shlex.split(m4cyc.CFLAGS) + ['-std=c99', '-Wno-psabi', '-DMATHRI_IMPLS=1']
C = ROOT / 'c'
OUT = ROOT / 'build' / 'm4'
HALF_PI = math.pi / 2


def inputs(fam):
    """The ranges of tests/bench_table.c."""
    b = fam if fam == 'erf' else re.sub('f$', '', fam)
    if b in ('log', 'log2', 'log10', 'rsqrt'): return [(1e-9, HALF_PI)]
    if b in ('log1p', 'log2p1', 'log10p1'): return [(0, HALF_PI)]
    if b in ('asin', 'acos', 'atanh', 'asinpi', 'acospi'): return [(-1, 1)]
    if b in ('hypot', 'atan2', 'atan2pi'): return [(-1, 1)] * 2
    if b == 'acosh': return [(1, 1 + HALF_PI)]
    if b in ('pow', 'powr'): return [(1e-9, HALF_PI), (-4, 4)]
    if b in ('pown', 'rootn', 'compoundn'): sys.exit(f'{fam}: integer arguments are not supported')
    return [(-HALF_PI, HALF_PI)]


def tree(c):
    """Take the programs from the library in the directory `c`."""
    global C, OUT
    C = Path(c).resolve(); OUT = ROOT / 'build' / 'm4' / C.name


def compile_one(job):
    src, obj, *c_dir = job
    if c_dir and c_dir[0]: tree(c_dir[0])
    p = subprocess.run(CC + FLAGS + ['-I', str(C), '-c', str(src), '-o', str(obj)], capture_output=True, text=True)
    return p.returncode and f'{src}:\n{p.stderr[:2000]}'


def library(fams):
    """An archive of the programs of these families and what they use, those of c/special too."""
    dirs = [d for d in (C, C / 'special') if d.is_dir()]
    # only what the programs name, directly or through others: a tree has hundreds of tables
    at = {'mathri_' + ('tab_' if t == 'table' else '') + s.stem: s
          for d in dirs for t in ('shared', 'table', 'inline') for s in (d / t).glob('*.[ch]')}
    todo = [s for f in fams for d in dirs for s in (d / 'impl').glob(f + '_*.c')]
    src, seen = [], set(todo)
    while todo:
        q = todo.pop()
        if q.suffix == '.c': src.append(q)
        for n in set(re.findall(r'\bmathri_\w+', q.read_text(encoding='utf-8'))):
            r = at.get(n) or at.get(re.sub(r'_x\d+$', '', n))
            if r and r not in seen: seen.add(r); todo.append(r)
    newest = max(p.stat().st_mtime for d in dirs for g in ('*.h', 'inline/*.h') for p in d.glob(g))
    OUT.mkdir(parents=True, exist_ok=True)
    objs = {s: OUT / ('_'.join(s.relative_to(C).with_suffix('.o').parts)) for s in src}
    todo = [(s, o) for s, o in objs.items()
            if not o.exists() or o.stat().st_mtime < max(newest, s.stat().st_mtime)]
    if todo: print(f'compiling {len(todo)} files', file=sys.stderr)
    with Pool() as p:
        for e in p.imap_unordered(compile_one, [(s, o, C) for s, o in todo]):
            if e: sys.exit(e)
    lib = OUT / ('_'.join(fams)[:80] + '.a')
    lib.unlink(missing_ok=True)
    # the names in a file: on Windows they are too long for a command line
    rsp = lib.with_suffix('.rsp'); rsp.write_text('\n'.join(f'"{o.as_posix()}"' for o in objs.values()))
    subprocess.run(shlex.split(ZIG) + ['ar', 'rcs', str(lib), f'@{rsp}'], check=True)
    return lib


def draw(rng, r, f32):
    """An input of the range r; 'log': every binade alike, the subnormals as one, with a random sign, as the `log-uniform`
    of tests/bench_table.c for a function of all reals."""
    if r != 'log': return rng.uniform(*r)
    q, m, w, k = ('f', 23, 'I', 255) if f32 else ('d', 52, 'Q', 2047)
    u = rng.getrandbits(1) << (31 if f32 else 63) | rng.randrange(k) << m | rng.getrandbits(m)
    return struct.unpack(q, struct.pack(w, u))[0]


def estimate(job):
    spec, objs, prefix, ranges, c_dir, finite = job
    if c_dir: tree(c_dir)  # in a worker process
    name, _, L = spec.partition(':'); L = int(L or 1); fam, kind = name.rsplit('_', 1)
    f32 = fam.endswith('f') and fam not in ('erf', 'rerf'); w = 32 if f32 else 64; x = f'x{L}' if L > 1 else ''
    V = f'mathri_f{w}{x}' if x else ('float' if f32 else 'double')
    R, lo, inc = V, '', 'mathri_special.h' if (C / 'mathri_special.h').exists() else 'mathri.h'
    if kind == 'in': R, lo = f'mathri_f{w}{x}_in', '.lo'
    y = f'y{lo}'
    if fam.startswith('sincos'): R, y = f'mathri_f{w}{x}_sincos', '(y.sin+y.cos)'
    if finite:
        if x or kind == 'in' or fam.startswith('sincos'): return spec, '--finite is for a scalar function with one result'
        t, m = ('u32', '0xbfffffffu') if f32 else ('u64', '0xbfffffffffffffffull')
        y = f'vget_lane_f{w}(vreinterpret_f{w}_{t}(vand_{t}(vreinterpret_{t}_f{w}(vset_lane_f{w}(y,vdup_n_f{w}(0),0)),vdup_n_{t}({m}))),0)'
    fn = prefix + name + ('_' + x if x else ''); k = len(ranges); n = 320; m = n // L
    params = ','.join(f'const {V}*a{i}' for i in range(k)); rest = ''.join(f',a{i}[i]' for i in range(1, k))
    src = f'''#include <arm_neon.h>
#include "{inc}"
{R} {fn}({','.join([V] * k)});
__attribute__((noinline)) void T_({params},{R}*o,long n){{for(long i=0;i<n;i++)o[i]={fn}(a0[i]{rest});}}
__attribute__((noinline)) void L_({params},{R}*o,long n){{{R} y={{0}};
for(long i=0;i<n;i++)y={fn}(a0[i]+{y}*{'0' if ranges[0] == 'log' else '0x1p-100f' if f32 else '0x1p-200'}{rest});*({R}*)o=y;}}
int main(int c,char**v){{void*volatile p[]={{(void*)T_,(void*)L_}};return p[c]!=0;}}
'''
    try:
        with tempfile.TemporaryDirectory() as d:
            c, elf = Path(d) / 'd.c', Path(d) / 'e'; c.write_text(src)
            m4cyc._run(CC + ['-O3', '-w', '-fno-sanitize=all', '-fno-builtin', '-static', '-DMATHRI_IMPLS=1',
                             '-I', str(C), str(c), *objs, '-lm', '-o', str(elf)])
            emu = m4cyc.Emulator(elf)
        rng = random.Random(1); code = 'f' if f32 else 'd'
        ptr = [emu.alloc(struct.pack(f'<{n}{code}', *[draw(rng, r, f32) for _ in range(n)])) for r in ranges]
        out = emu.alloc(b'\0' * (16 * n + 256))
        lat = m4cyc.simulate(*emu.trace('L_', *ptr, out, m)).cycles / (.8 * m)
        insns, mem = emu.trace('T_', *ptr, out, m); t = m4cyc.simulate(insns, mem)
        return spec, (lat, t.cycles / (.8 * n), len(insns) / m, t.mispredicts / (.8 * m))
    except m4cyc.Error as e: return spec, str(e)[-1500:]


def measured():
    """The RN cells with FMA of docs/*.md."""
    cells = {}
    for f in sorted(glob.glob(str(ROOT / 'docs' / '*.md'))):
        for line in open(f, encoding='utf-8'):
            m = re.match(r'\| `mathri_(\w+)` \| ([\d.]+) / ([\d.]+)<br>', line)
            if m: cells.setdefault(m[1], (float(m[2]), float(m[3])))
    return cells


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--new', metavar='FILE.c', help='take the programs from this file')
    p.add_argument('--c', metavar='DIR', help='the library to take the programs from (default c/)')
    p.add_argument('--prefix', help='of the function names (default mathri_impl_, with --new mathri_new_)')
    p.add_argument('--range', action='append', metavar='LO:HI', help='of one argument, uniform; or log, every binade alike')
    p.add_argument('--finite', action='store_true', help='keep large and infinite results out of the latency chain')
    p.add_argument('names', nargs='+')
    a = p.parse_args()
    if a.c: tree(a.c)
    fams = sorted({n.partition(':')[0].rsplit('_', 1)[0] for n in a.names}); objs = [str(library(fams))]
    if a.new:
        o = OUT / 'new.o'; e = compile_one((a.new, o))
        if e: sys.exit(e)
        objs.insert(0, str(o))
    prefix = a.prefix or ('mathri_new_' if a.new else 'mathri_impl_')
    given = [r if r == 'log' else tuple(map(float, r.split(':'))) for r in a.range or []]
    jobs = [(n, objs, prefix, given or inputs(n.partition(':')[0].rsplit('_', 1)[0]), a.c, a.finite) for n in a.names]
    cells = measured(); bad = 0
    print(f'{"":24s}{"lat":>7s}{"thr":>7s}{"instr":>7s}{"miss":>6s}   docs, M4 measured')
    with Pool() as pool:
        for spec, r in pool.imap(estimate, jobs):
            if isinstance(r, str): print(f'{spec}: {r}', file=sys.stderr); bad = 1; continue
            c = cells.get(spec.replace(':', '_x')) if not given else None
            print(f'{spec:24s}{r[0]:7.1f}{r[1]:7.1f}{r[2]:7.0f}{r[3]:6.2f}' + (f'   {c[0]:g} / {c[1]:g}' if c else ''), flush=True)
    return bad


if __name__ == '__main__': sys.exit(main())
