#!/usr/bin/env python3
"""Build the Mathri modules in parallel within a memory budget.

A whole `lake build` runs every ready module at once, and their own memory adds up past the cap of
tools/leanw. Here a module is started as soon as its Mathri imports are built (so no two Lakes
write the same files; Lake locks only its configuration), those on the longest remaining path first
(a smaller one before one that does not fit, for 30 s at most), while

    in use now + sum over running modules of (estimate - private memory so far) + its estimate
        <= budget,

where `in use` is measured on the whole process tree as tools/leanw.py does (tools/memtree.py: the
private memory of every process plus the shared, memory-mapped .olean pages once, as the largest share of
a `lean` running now, and 3.6 GB at least), and an estimate is a module's peak private memory plus its
Lake's. A module's private memory is that of its `lean` process, its time that of the same process: not
since its Lake's start, which includes the trace checks and the wait for the rest of the batch. Every
second the total is measured; above the budget the newest Lake is killed, the estimate of its largest
module raised, and its modules are queued again. A single module above 12 GB (or its own cap in
tools/leancaps.txt) is a runaway proof: it is killed and counts as failed. Each module's peak private
memory and time are kept in .lake/buildcost.json for the next run; an unknown module is taken to need
what the other parts of its certificate do, else 2 GB if its source has a `decide`, `interval` or the
like, else 0.6 GB. No more than 1.4 modules for each processor run at once: some are still waiting for
their Lake. A final plain `lake build` catches whatever the test of `outdated` below missed. The whole
run is under tools/leanw.py, with 15% above the budget as its cap: modules that start together can pass
the budget for a second before the newest is stopped, and the backstop must not end the run for that.

On Windows, Lean reads the imported .olean files into each process's private memory instead of
sharing one mapping (Mathlib alone commits about 6 GB per process), so nothing is counted as shared
there, and an unmeasured module's estimate includes its imports.

Each Lake first checks the traces of everything below its modules, several seconds of CPU time however
little there is to build, so modules are started in batches, `lake build M1 M2 …`: the scheduler waits
until half of --batch N of them (else BUILDPAR_BATCH, else 4) fit at once, or every module that is ready
does, or as many as are still running, or one of those that fit takes 20 s or more. A batch holds nothing
back: a module counts as built, and those above it as ready, once its own trace is written, while the
rest of its batch still runs. Which `lean` builds which module is read from its command line.

The budget is --budget GB, else BUILDPAR_BUDGET (GB), else the larger of 80% of the memory available
at the start and 8 GB.

--root M builds M and its Mathri imports instead of the default target `Mathri`: e.g. `MathriTMD`, the
optional proofs of axioms that are too costly for the default build. Given several times, it builds every
root named, so a large set of certificates can be split across machines.

--jobs N (else BUILDPAR_JOBS) builds at most N modules at once, each `lean` on one thread, and runs
Lake's own work on N threads: about N threads in all, for a machine that must stay responsive. The
`lean` threads are set through Lake's configuration (`lake -R -K leanThreads=1`, lakefile.lean), which
Lake keeps for later runs: the run sets it at the start and elaborates the configuration again without
it at the end. A run killed in between leaves it set; the next run without --jobs resets it (so do not
start one beside a run with --jobs).

Usage: tools/buildpar.py [--budget GB] [--jobs N] [--batch N] [--root M]... [--dry-run]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import signal
import struct
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import leanw  # noqa: E402
import memtree  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
COSTS = ROOT / '.lake' / 'buildcost.json'
OLEAN = ROOT / '.lake' / 'build' / 'lib' / 'lean'
LEANW = ROOT / 'tools' / 'leanw.py'
GB = 1 << 30
# An unmeasured module: heavy, so it does not overcommit. Its imports' .olean pages are its own on
# Windows, shared elsewhere (see `shared` in `schedule`).
WIN = sys.platform == 'win32'
DEFAULT = {'mem': 4.0 if WIN else 2.0, 'time': 10.0}
# One without any of these is ordinary proofs: of 2477 measured, half take 0.4 GB and all but 1% at most 0.55 GB.
HEAVY = re.compile(r'decide \+kernel|by decide|float_decide|\binterval\b|maxRecDepth|maxHeartbeats')
LIGHT = {'mem': 4.0 if WIN else 0.6, 'time': 5.0}
MARGIN = 0.5  # GB kept free below the budget
SHARED = 0.0 if WIN else 3.6  # GB: the .olean pages, counted once, at least (a new `lean` has yet to read its own)
LONG = 20.0  # s: a module that does not wait for a batch
LAKE = 0.3  # GB: a Lake process of its own, one for each batch
MIN_BUDGET = 8.0  # GB: the default budget is at least this
RUNAWAY = 18.0 if WIN else 12.0  # GB: a module above it (or its line in tools/leancaps.txt) has failed
CROWD = 1.4  # modules for each processor, some of them still waiting for their Lake
PATIENCE = 30.0  # s: how long smaller modules may start before one that does not fit yet
BACKSTOP = 1.15  # the backstop's cap, relative to the budget


def src(mod):
    return ROOT / (mod.replace('.', '/') + '.lean')


def imports(mod):
    return re.findall(r'^(?:(?:public|meta|private)\s+)*import\s+(Mathri\S*)', src(mod).read_text(encoding='utf-8'), re.M)


def public_imports(mod):
    """Every module, Mathri or not, that `mod` imports with `public import`."""
    return set(re.findall(r'^(?:meta\s+)?public\s+(?:meta\s+)?import\s+(\S+)',
                          src(mod).read_text(encoding='utf-8'), re.M))


def graph(roots=('Mathri',)):
    deps, todo = {}, list(roots)
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        deps[m] = imports(m)
        todo.extend(deps[m])
    return deps


def topo(deps):
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        order.append(m)
    for m in sorted(deps):
        visit(m)
    return order


_M, _MASK = 0xc6a4a7935bd1e995, (1 << 64) - 1


def _murmur(b, seed=11):
    """Lean's hash of a string (MurmurHash64A, seed 11, as `lean_string_hash`)."""
    n = len(b)
    h = (seed ^ (n * _M)) & _MASK
    for (k,) in struct.iter_unpack('<Q', b[:n & ~7]):
        k = (k * _M) & _MASK
        k ^= k >> 47
        h = ((h ^ ((k * _M) & _MASK)) * _M) & _MASK
    if n & 7:
        h = ((h ^ int.from_bytes(b[n & ~7:], 'little')) * _M) & _MASK
    h = ((h ^ (h >> 47)) * _M) & _MASK
    return h ^ (h >> 47)


def _mix(h, k):
    """Lean's `mixHash`."""
    k = (k * _M) & _MASK
    k = (k ^ (k >> 47)) ^ _M
    return ((h ^ k) * _M) & _MASK


_NIL = 1723  # Lake's `Hash.nil`; `Hash.ofHashable a` is `mix nil (hash a)`


def _hex(h):
    return f'{h:016x}'


def _leaves(node, out):
    """The (caption, hash) leaves of a trace's tree of inputs, in order."""
    if isinstance(node, list):
        if len(node) == 2 and isinstance(node[0], str) and isinstance(node[1], str):
            out.append((node[0], node[1]))
        else:
            for n in node:
                _leaves(n, out)
    return out


def _trace(m):
    """The (caption, hash) leaves of a module's .trace, in order."""
    path = (OLEAN / m.replace('.', '/')).with_suffix('.trace')
    return _leaves(json.loads(path.read_text(encoding='utf-8'))['inputs'], [])


def _transitive(m, public):
    """Lake's hash of a module's transitive imports, as its importers record it: its imports' own
    such hashes and artifact hashes, mixed in order, as its .trace records them. `public` for a
    `module` (`transitive imports (public)`, `:importArts`, of its `public import`s only), else the
    legacy captions (of every import). It is current when the module is up to date."""
    keys = ((' transitive imports (public)', ':importArts') if public
            else (' transitive imports (legacy)', ':importAllArts'))
    shown = public_imports(m) if public else None
    h = _NIL
    for k, v in _trace(m):
        for key in keys:
            if k.endswith(key) and (shown is None or k[:-len(key)] in shown):
                h = _mix(h, int(v, 16))
    return _hex(h)


def _hash_file(m, ext):
    return int((OLEAN / (m.replace('.', '/') + ext + '.hash')).read_text(encoding='utf-8').strip(), 16)


def up_to_date(m, deps):
    """Whether Lake would replay the module: its .trace records the hash of its current source and,
    for each Mathri import, of its current .olean and of its transitive imports (so a change deep
    below that leaves the imports' .olean files as they were still counts). The test is Lake's (as
    of Lean 4.36: a `module` records its imports' public .olean; a file that is not one, all of
    their artifacts, which is tested exactly only when the import is not a `module` either, and
    otherwise counts as outdated), so a checkout that only touches sources costs nothing; if
    Lake's hashing changes, every module looks outdated and the build is merely slower. It reads
    the imports' traces, so it holds only once they are up to date (`outdated` goes in order)."""
    base = OLEAN / m.replace('.', '/')
    try:
        rec = dict(_trace(m))
        text = src(m).read_bytes().replace(b'\r\n', b'\n')
        if not any(k.endswith('.lean') and v == _hex(_mix(_NIL, _murmur(text))) for k, v in rec.items()):
            return False
        module = rec.get('isModule: true') is not None
        for d in deps[m]:
            olean = _hash_file(d, '.olean')
            if module:
                # a `module` sees only the public .olean of its imports
                if rec.get(f'{d}:importArts') != _hex(_mix(_NIL, olean)):
                    return False
                if rec.get(f'{d} transitive imports (public)') != _transitive(d, True):
                    return False
            else:
                if rec.get(f'{d}:importAllArts') != _hex(_mix(_NIL, olean)):
                    return False  # also when `d` is a `module`: Lake mixes in all its artifacts
                if rec.get(f'{d} transitive imports (legacy)') != _transitive(d, False):
                    return False
        return base.with_suffix('.olean').exists()
    except (OSError, ValueError, KeyError, TypeError):
        return False


def outdated(deps, order):
    """Modules that Lake would build: not up to date, or importing one that will be built."""
    out = set()
    for m in order:
        if any(d in out for d in deps[m]) or not up_to_date(m, deps):
            out.add(m)
    return out


def load_costs():
    try:
        costs = json.loads(COSTS.read_text(encoding='utf-8'))
        costs.pop('_shared', None)  # an older version kept the largest ever seen
        return costs
    except (OSError, ValueError):
        return {}


def save_costs(costs):
    COSTS.write_text(json.dumps(costs, indent=1, sort_keys=True), encoding='utf-8')


def cost(costs, m):
    return {**DEFAULT, **costs.get(m, {})}


def guesses(costs, mods):
    """`costs` with an estimate for each unmeasured module of `mods`: the largest of its family, else by its source."""
    like = {}
    for m, c in costs.items():
        x = like.setdefault(family(m), dict(c))
        x.update({k: max(x.get(k, 0), v) for k, v in c.items()})
    return {**costs, **{m: like.get(family(m)) or (DEFAULT if HEAVY.search(src(m).read_text(encoding='utf-8')) else LIGHT)
                        for m in mods if m not in costs}}


def family(m):
    """The modules that differ only in their number: the parts of one certificate."""
    return m.rstrip('0123456789')


def built(m, deps):
    """Whether a Lake that is still running has finished the module: its trace, which Lake writes after
    the outputs, is current, and so is the hash of its .olean, which Lake removes before it builds."""
    return (OLEAN / (m.replace('.', '/') + '.olean.hash')).exists() and up_to_date(m, deps)


def _path(s):
    """Text to look for paths in: Windows writes one path in several ways."""
    return s.replace('\\', '/').lower() if WIN else s


def commands(pids):
    """{pid: command line}."""
    if WIN:  # quotes dropped, so that ` PATH ` matches as below
        q = ' or '.join(f'ProcessId={p}' for p in pids)
        out = subprocess.run(['powershell', '-NoProfile', '-Command', '[Console]::OutputEncoding=[Text.Encoding]::UTF8;'
                              f'Get-CimInstance Win32_Process -Filter "{q}" | % {{ "$($_.ProcessId) $($_.CommandLine)" }}'],
                             capture_output=True, text=True, encoding='utf-8', errors='replace').stdout
        return {int(f[0]): f[1].replace('"', '') for line in out.splitlines()
                if len(f := line.split(None, 1)) == 2 and f[0].isdigit()}
    out = subprocess.run(['ps', '-ww', '-o', 'pid=,command=', '-p', ','.join(map(str, pids))],
                         capture_output=True, text=True).stdout
    return {int(f[0]): f[1] for line in out.splitlines() if len(f := line.split(None, 1)) == 2}


class Job:
    """`lake build M1 M2 …`, its output gathered in a thread. `left` are its modules not yet built,
    `peak` their peak private memory, `time` how long their `lean` has run, `lean` the module that each `lean`
    process below it builds."""

    def __init__(self, mods):
        self.left, self.t0, self.out, self.runaway = list(mods), time.time(), [], ''
        self.peak, self.lean, self.live = dict.fromkeys(mods, 0), {}, set()
        self.time, self.seen = dict.fromkeys(mods, 0.0), {}  # `seen`: when each `lean` was first seen
        group = ({'creationflags': subprocess.CREATE_NEW_PROCESS_GROUP} if os.name == 'nt' else
                 {'start_new_session': True})
        self.p = subprocess.Popen(['lake', 'build', *mods], cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, encoding='utf-8',
                                  errors='replace', **group)
        self.reader = threading.Thread(target=lambda: self.out.extend(self.p.stdout), daemon=True)
        self.reader.start()

    def sample(self, procs, kids):
        """Update `peak` and `live`, the modules with a `lean` now; the (rss, private) of each `lean`."""
        pids = [p for p in memtree.tree(self.p.pid, kids) if procs.get(p, (0, ''))[1] == 'lean']
        for p in pids:
            self.seen.setdefault(p, time.time())
        new = [p for p in pids if p not in self.lean]
        if len(self.peak) == 1:
            self.lean.update(dict.fromkeys(new, next(iter(self.peak))))
        elif new:
            for p, c in commands(new).items():
                c = _path(c)
                m = next((m for m in self.peak if _path(f' {src(m)} ') in c), None)
                if m:  # else not `lean` itself yet: look again in a second
                    self.lean[p] = m
        us = {p: u for p in pids if (u := memtree.usage(p)) is not None}
        self.live = {self.lean[p] for p in pids if p in self.lean}
        for p, (_, fp) in us.items():
            if p in self.lean:
                self.peak[self.lean[p]] = max(self.peak[self.lean[p]], fp)
                self.time[self.lean[p]] = time.time() - self.seen[p]
        return list(us.values())

    def failures(self):
        """After its end, those of `left` that failed: the ones Lake lists, or all if it lists none."""
        if self.p.returncode == 0:
            return set()
        listed = set(re.findall(r'^- (\S+)', ''.join(self.out), re.M))
        return {m for m in self.left if m in listed} or set(self.left)

    def kill(self):
        if os.name == 'nt':
            memtree.kill_tree(self.p.pid, grace=0)
        else:
            try:
                os.killpg(self.p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except PermissionError:  # macOS, when the group is down to zombies
                memtree.kill_tree(self.p.pid, grace=0)
        self.p.wait()


def schedule(deps, order, todo, costs, budget, jobs, batch, dry):
    users = {m: [] for m in deps}
    for u in deps:
        for m in set(deps[u]):
            users[m].append(u)
    known, costs = costs, guesses(costs, deps)  # what is saved, and what the schedule goes by
    prio = {}  # time along the longest path from the module to the end
    for m in reversed(order):
        prio[m] = cost(costs, m)['time'] + max((prio[u] for u in users[m]), default=0)
    done = set(deps) - todo
    now = {}  # {family: the memory of its modules measured in this run}
    stuck = {}  # when a module was first passed over for want of memory
    running = []  # the Lakes
    failed = set()
    total = len(todo)

    def tag():  # the progress: modules built of those to build
        return f'buildpar ({total - len(todo)}/{total}):'

    def finish(m, j=None):
        done.add(m)
        todo.discard(m)
        if j:
            j.left.remove(m)
            print(f'{tag()} built {m}{measured(m, j)}', flush=True)

    def measured(m, j):
        if not j.peak[m]:  # just Lake finding the module up to date
            return ' (no lean ran)'
        # its time: up to half a second before it was first seen, and after it was last
        c = costs[m] = known[m] = {'time': round(j.time[m] + 1, 1), 'mem': round(j.peak[m] / GB, 2)}
        now.setdefault(family(m), {})[m] = c['mem']
        save_costs(known)
        return f' ({c["time"]}s, {j.peak[m] / GB:.1f} GB)'

    def mem(m):
        """The estimate. A check that has changed changes the memory of every certificate it runs on:
        once two modules that differ from `m` only in their number are measured, `m` is not taken to
        need more than half as much again."""
        like, c = now.get(family(m), {}), cost(costs, m)['mem']
        return min(c, 1.5 * max(like.values())) if len(like) > 1 and m not in like else c

    def fail(m):  # keep going: drop the module and everything above it
        failed.add(m)
        stack = [m]
        while stack:
            x = stack.pop()
            todo.discard(x)
            stack += [u for u in users[x] if u in todo]

    while todo or running:
        if dry:  # nothing runs: a batch finishes at the next step
            for m in [m for ms in running for m in ms]:
                finish(m)
            running = []
        shared = SHARED  # or the largest of the `lean`s running now
        procs = {} if dry else memtree.processes()
        kids = memtree.children(procs)
        for j in list(running):
            for rss, fp in j.sample(procs, kids):
                if not WIN:
                    shared = max(shared, (rss - fp) / GB)
            over = [m for m in j.left if j.peak[m] / GB > (leanw.table_cap([m]) or RUNAWAY)]
            ended = j.p.poll() is not None
            if over and not ended:
                j.kill()
                m = over[0]
                j.runaway = (f'buildpar: killed {m} (memory {j.peak[m] / GB:.1f} GB > '
                             f'{leanw.table_cap([m]) or RUNAWAY:g} GB)\n')
            # finished modules
            for m in [m for m in j.left if j.peak[m] and m not in j.live and built(m, deps)]:
                finish(m, j)
            if not (ended or j.runaway):
                continue
            running.remove(j)
            j.reader.join()
            bad = {over[0]} if j.runaway else j.failures()
            for m in list(j.left):
                if m in bad:
                    print(f'{tag()} FAILED {m} ({time.time() - j.t0:.1f}s, {j.peak[m] / GB:.1f} GB)',
                          flush=True)
                    fail(m)
                elif not j.runaway:  # after a runaway the rest of its batch is still to do
                    finish(m, j)
            text = ''.join(j.out) + j.runaway
            if bad or re.search(r'warning|error', text):
                sys.stdout.write(text)
        # over the budget: kill the newest Lake and queue its modules again
        used, private = (0, 0) if dry else (x / GB for x in memtree.measure(memtree.tree(os.getpid(), kids))[:2])
        if used > budget and sum(len(j.left) for j in running) > 1:
            j = max(running, key=lambda j: j.t0)
            j.kill()
            running.remove(j)
            m = max(j.left, key=lambda m: j.peak[m])
            c = dict(cost(costs, m))
            c['mem'] = round(max(c['mem'], j.peak[m] / GB) * 1.5, 2)
            costs[m] = known[m] = c
            save_costs(known)
            print(f'{tag()} {used:.1f} GB in use; stopped {" ".join(j.left)}, to retry later', flush=True)
        # start ready modules that fit
        busy = {m for j in running for m in j.left}
        est = private + shared + sum(max(mem(m) - j.peak[m] / GB, 0)
                                      for j in running for m in j.left)

        def waiting():
            return sorted((m for m in todo if m not in busy and all(d in done for d in deps[m])),
                          key=lambda m: -prio[m])
        ready = waiting()
        # a module whose imports came out of their builds with the same public .olean (a `module`
        # importing a changed proof) is up to date after all: skip it without starting Lake
        while not dry and ready and (fresh := [m for m in ready if up_to_date(m, deps)]):
            for m in fresh:
                finish(m)
                print(f'{tag()} up to date {m}', flush=True)
            ready = waiting()
        group = []
        for m in ready:
            c = mem(m) + (0 if len(group) % batch else LAKE)
            n = len(busy) + len(group)
            if n and n >= jobs:
                break
            if n and est + c > budget:  # a smaller one may fit, but not for so long that this one never does
                if time.time() - stuck.setdefault(m, time.time()) > PATIENCE:
                    break
                continue
            group.append(m)
            est += c
        # wait until half a batch fits, or all that is ready, or as many as still run (a small budget);
        # not with a long module, for which a Lake's start is little
        if group and (len(group) >= min((batch + 1) // 2, len(ready), len(busy))
                      or any(cost(costs, m)['time'] >= LONG for m in group)):
            for k in range(0, len(group), batch):
                ms = group[k:k + batch]
                print(f'{tag()} start {" ".join(ms)} (est. {est:.1f} GB in all)', flush=True)
                running.append(ms if dry else Job(ms))
        if not dry:
            time.sleep(1)
    if failed:
        print('buildpar: FAILED', ' '.join(sorted(failed)), flush=True)
    return 1 if failed else 0


def reconfigure(*opts):
    """Elaborate Lake's configuration again, with the options OPTS (`-K key=value`)."""
    subprocess.run(['lake', '-R', *opts, 'env', 'true'], cwd=ROOT, check=True)


def limit_left():
    """Whether a run with --jobs that was killed left its limit in Lake's configuration."""
    return any(re.search(r'"leanThreads"', f.read_text(encoding='utf-8'))
               for f in (ROOT / '.lake' / 'config').glob('*/lakefile.olean.trace'))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--budget', type=float, metavar='GB',
                    default=float(os.environ.get('BUILDPAR_BUDGET') or 0) or None)
    ap.add_argument('--jobs', type=int, metavar='N',
                    default=int(os.environ.get('BUILDPAR_JOBS') or 0) or None)
    ap.add_argument('--batch', type=int, metavar='N', default=int(os.environ.get('BUILDPAR_BATCH') or 4))
    ap.add_argument('--root', action='append', metavar='M')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    for f in (sys.stdout, sys.stderr):  # Lake's output may not fit the console's code page
        f.reconfigure(errors='backslashreplace')
    if args.budget is None:
        avail = memtree.available() / GB
        args.budget = round(max(0.8 * avail, MIN_BUDGET), 1)
        print(f'buildpar: {avail:.1f} GB available, budget {args.budget:g} GB', flush=True)
    if not args.dry_run and not os.environ.get('BUILDPAR_UNDER_LEANW'):  # the backstop
        env = {**os.environ, 'BUILDPAR_UNDER_LEANW': '1', 'LEANW_MAX_GB': str(round(args.budget * BACKSTOP, 1)),
               'LEANW_TIMEOUT': os.environ.get('LEANW_TIMEOUT', '3600')}
        argv = [sys.executable, str(LEANW), sys.executable, __file__, *sys.argv[1:],
                '--budget', str(args.budget)]
        sys.exit(subprocess.run(argv, env=env).returncode)

    args.root = args.root or ['Mathri']
    deps = graph(args.root)
    order = topo(deps)
    todo = outdated(deps, order)
    costs = load_costs()
    if args.root == ['Mathri']:  # forget the modules that are gone
        costs = {m: c for m, c in costs.items() if src(m).exists()}
    print(f'buildpar: {len(todo)} of {len(deps)} modules to build', flush=True)
    t0 = time.time()
    limited = args.jobs and not args.dry_run
    if limited:
        print(f'buildpar: at most {args.jobs} modules at once, one thread each', flush=True)
        os.environ['LEAN_NUM_THREADS'] = str(args.jobs)  # Lake's own threads
        reconfigure('-K', 'leanThreads=1')
    elif not args.dry_run and limit_left():
        print('buildpar: a killed run left one thread per module set; resetting', flush=True)
        reconfigure()
    try:
        rc = schedule(deps, order, todo, costs, args.budget - MARGIN, args.jobs or int(CROWD * os.cpu_count()),
                      max(args.batch, 1), args.dry_run)
        if rc == 0 and not args.dry_run:
            target = [] if args.root == ['Mathri'] else args.root
            rc = subprocess.run(['lake', 'build', *target], cwd=ROOT).returncode
    finally:
        if limited:
            reconfigure()
    print(f'buildpar: done in {time.time() - t0:.0f}s, exit {rc}', flush=True)
    sys.exit(rc)


if __name__ == '__main__':
    main()
