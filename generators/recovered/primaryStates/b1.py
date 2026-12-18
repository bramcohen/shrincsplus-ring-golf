#!/usr/bin/env python3
"""B1: dependency-driven, memory-guarded parallel Lean checker for the 2753/2754 path.

Run from anywhere; paths resolve against the uniform2754 directory.  For a real check run it
under `lake env` in the pinned upstream checkout, exactly like build.py:

    (cd .upstream && lake env python3 -B ../hybrid-work/leader/record2756/trade2755/Uniform2754Build.py \
        Uniform2753SidesCore --workers 2)

It shares build.py's cache (.build/<Module>.olean + .sha256 stamp), so modules checked by either
tool are reused by the other.  Each Lean child is measured directly with wait4 (wall seconds, user
and system CPU, peak RSS) and logged to .build/runs.jsonl in the leanmetrics row format plus
scheduler fields, and to .build/b1_jobs.jsonl.

Scheduling: up to --workers Lean processes at once, highest remaining critical path first.  A job
is admitted only if the predicted peaks of the running jobs plus its own fit --budget-gib, unless
nothing else is running.  Predictions come from Uniform2754ChainProofMetrics.csv, Uniform2753Pairing
.csv and earlier runs.jsonl rows, matched by sha256 first and file name second.  A live guard reads
/proc/<pid>/status every 0.25 s: if the summed RSS exceeds --budget-gib, the most recently started
job is stopped and requeued to run alone; a single job above --job-cap-gib fails.

--plan prints the closure, cache state, estimate coverage and a simulated makespan without
running Lean.  --roots-2753 adds every Uniform2753*.lean module in trade2755 as a target.
"""
from __future__ import annotations
import argparse, csv, datetime as dt, fcntl, hashlib, heapq, json, os, platform, re, signal
import shutil, statistics, sys, time
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent              # .../record2756/trade2755
ROOT = HERE.parents[3]                              # uniform2754
BASE = ROOT/'hybrid-work/leader/record2756'
GiB = 1 << 30
PUBLIC = {'Mathlib','ToMathlib','VCVio','RiscvZkvm','Batteries','Lean','Init','Std','ShrincsGolf',
          'Aesop','Qq','Plausible','ProofWidgets','LeanSearchClient','ImportGraph','PolyFun','Loom'}
FALLBACK = []
IMPORT = re.compile(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)')

# ---------------------------------------------------------------- source index and graph
def source_index(roots_2753: bool, overlays=()):
    src = {n: ROOT/p for n, p in json.loads((ROOT/'sources.json').read_text()).items()}
    for f in HERE.glob('Uniform2754*.lean'):      # same override rule as build.py
        src[f.stem] = f
    extra = []
    for f in HERE.glob('Uniform2753*.lean'):
        if f.stem not in src:
            src[f.stem] = f
        extra.append(f.stem)
    for d in overlays:                             # review-branch files, kept out of the checkout
        for f in Path(d).glob('*.lean'):
            src[f.stem] = f.resolve()
    return src, sorted(extra) if roots_2753 else []

PUBLIC_USED = set()

def closure(src, targets):
    deps, pending, missing = {}, list(targets), set()
    while pending:
        k = pending.pop()
        if k in deps or k in missing: continue
        if k not in src:
            f = HERE/(k.replace('.', '/') + '.lean')     # unindexed file beside the 2753 sources
            if not f.exists():
                missing.add(k); continue
            src[k] = f; FALLBACK.append(k)
        text = src[k].read_text()
        names = set(IMPORT.findall(text))
        PUBLIC_USED.update(n for n in names if n.split('.')[0] in PUBLIC)
        deps[k] = sorted(n for n in names if n.split('.')[0] not in PUBLIC)
        pending.extend(deps[k])
    if missing:
        users = {m: sorted(k for k, d in deps.items() if m in d)[:3] for m in sorted(missing)}
        raise SystemExit('Missing modules (add to sources.json or check out the branch):\n' +
                         '\n'.join(f'  {m}  imported by {", ".join(u)}' for m, u in users.items()))
    for k in deps:
        deps[k] = [d for d in deps[k] if d in deps]
    return deps

def stamps(src, deps, order):
    st = {}
    for k in order:
        st[k] = hashlib.sha256(src[k].read_bytes() + ''.join(st[x] for x in deps[k]).encode()).hexdigest()
    return st

# ---------------------------------------------------------------- estimates
def load_history(out: Path):
    """Measured (seconds, peak bytes) by source sha256 and by module stem.  Modeled rows from the
    dispatch simulation are kept separately and used only when no measurement exists."""
    by_sha, by_name, modeled = {}, {}, {}
    def add(name, sha, secs, rss, table=None):
        try: rss = int(float(rss or 0)); secs = float(secs or 0)
        except ValueError: return
        if rss <= 0: return
        stem = Path(str(name)).name
        stem = stem[:-5] if stem.endswith('.lean') else stem
        if table is not None: table.setdefault(stem, []).append((secs, rss)); return
        if sha: by_sha[sha] = (secs, rss)
        by_name.setdefault(stem, []).append((secs, rss))
    for r in csv.DictReader((HERE/'Uniform2754ChainProofMetrics.csv').open()):
        add(r['file'], r.get('sha256'), r.get('seconds'), r.get('peak_rss_bytes'))
    for r in csv.DictReader((HERE/'uniform2754_lean_metrics.csv').open()):
        add(r['module'], r.get('source_sha256'), r.get('wall_s'), r.get('peak_rss_bytes'))
    for r in csv.DictReader((HERE/'Uniform2753Pairing.csv').open()):
        add(r['module'], None, None, r['peak_rss_bytes'])
    for r in csv.DictReader((HERE/'uniform2754_dispatch_whole.csv').open()):
        add(r['module'], None, float(r['end_s'])-float(r['start_s']), r['max_rss_bytes'], modeled)
    logs = [BASE/'leanmetrics/runs.jsonl', out/'runs.jsonl', HERE/'u2754overlay/metrics.jsonl',
            *sorted(HERE.glob('*Metrics.jsonl'))]
    for log in logs:
        if not log.exists(): continue
        for line in log.open():
            try: r = json.loads(line)
            except ValueError: continue
            if r.get('exit', 0) == 0 and not r.get('guard_hit'):
                add(r.get('b1_module') or r.get('module') or r.get('source', ''), r.get('sha256'),
                    r.get('wall_s'), r.get('peak_rss_bytes'))
    return by_sha, by_name, modeled

class Estimator:
    def __init__(self, src, out, default_gib=None, default_s=None):
        self.src = src
        self.by_sha, self.by_name, self.modeled = load_history(out)
        allr = [r for v in self.by_name.values() for r in v]
        self.d_rss = int((default_gib or 0)*GiB) or (int(statistics.median(r[1] for r in allr)) if allr else 6*GiB)
        self.d_s = default_s or (statistics.median(r[0] for r in allr if r[0] > 0) if allr else 60.0)
        self.kind = {}
    def __call__(self, k):
        f = self.src[k]
        sha = hashlib.sha256(f.read_bytes()).hexdigest()
        if sha in self.by_sha:
            self.kind[k] = 'sha'; s, r = self.by_sha[sha]
        elif k in self.by_name:
            self.kind[k] = 'name'; s, r = max(self.by_name[k], key=lambda x: x[1])
        elif k in self.modeled:
            self.kind[k] = 'modeled'; s, r = max(self.modeled[k], key=lambda x: x[1])
        else:
            self.kind[k] = 'default'; s, r = self.d_s, self.d_rss
        return (s if s > 0 else self.d_s), r

# ---------------------------------------------------------------- scheduling
def critical_paths(order, deps, est_s):
    users = {k: [] for k in order}
    for k in order:
        for d in deps[k]: users[d].append(k)
    cp = {}
    for k in reversed(order):
        cp[k] = est_s[k] + max((cp[u] for u in users[k]), default=0.0)
    return cp, users

def simulate(todo, deps, users, est_s, est_r, cp, workers, budget):
    """Event simulation of the admission rule.  Returns (makespan, peak_sum, solo_count)."""
    indeg = {k: sum(d in todo for d in deps[k]) for k in todo}
    ready = [(-cp[k], k) for k in todo if indeg[k] == 0]; heapq.heapify(ready)
    running, t, peak, solo = [], 0.0, 0, 0
    while ready or running:
        used = sum(est_r[k] for _, k in running)
        held = []
        while ready and len(running) < workers:
            _, k = heapq.heappop(ready)
            if running and used + est_r[k] > budget:
                held.append((-cp[k], k)); continue
            if est_r[k] > budget: solo += 1
            heapq.heappush(running, (t + est_s[k], k)); used += est_r[k]
            peak = max(peak, used)
        for h in held: heapq.heappush(ready, h)
        t, k = heapq.heappop(running)
        for u in users[k]:
            if u in indeg:
                indeg[u] -= 1
                if indeg[u] == 0: heapq.heappush(ready, (-cp[u], u))
    return t, peak, solo

def vmrss(pid):
    try:
        for line in open(f'/proc/{pid}/status'):
            if line.startswith('VmRSS:'): return int(line.split()[1]) * 1024
    except OSError:
        pass
    return 0

def mem_available():
    try:
        for line in open('/proc/meminfo'):
            if line.startswith('MemAvailable:'): return int(line.split()[1]) * 1024
    except OSError:
        return None

def log_row(path: Path, row):
    with path.open('a') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.write(json.dumps(row) + '\n'); f.flush()

def run(args, src, deps, order, st, est_s, est_r, cp, users, out):
    lean = shutil.which('lean') or sys.exit('lean not on PATH; run under `lake env` in .upstream')
    import subprocess
    ver = subprocess.check_output([lean, '--version'], text=True)
    if '4.33.1' not in ver: sys.exit('Expected Lean 4.33.1, got ' + ver)
    os.environ['LEAN_PATH'] = str(out) + os.pathsep + os.environ.get('LEAN_PATH', '')
    budget, cap = int(args.budget_gib*GiB), int(args.job_cap_gib*GiB)
    todo = [k for k in order if not cached(out, k, st)]
    indeg = {k: sum(d in todo for d in deps[k]) for k in todo}
    ready = [(-cp[k], k) for k in todo if indeg[k] == 0]; heapq.heapify(ready)
    running = {}             # pid -> dict
    solo_next, failed, blocked, done = set(), [], set(), 0
    t0 = time.monotonic()
    print(f'B1 run: {len(todo)} to check, {len(order)-len(todo)} cached, workers={args.workers}, '
          f'threads={args.threads}, budget={args.budget_gib} GiB, job cap={args.job_cap_gib} GiB', flush=True)

    def start(k, solo):
        dest = out/(k.replace('.', '/') + '.olean'); dest.parent.mkdir(parents=True, exist_ok=True)
        dest.with_suffix('.sha256').unlink(missing_ok=True)
        prefix = src[k].parents[k.count('.')]
        argv = [lean, '-j', str(args.threads), '-R', str(prefix), '-o', str(dest), str(src[k])]
        log = (out/'logs'); log.mkdir(exist_ok=True)
        fd = os.open(log/f'{k}.log', os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
        pid = os.posix_spawn(lean, argv, os.environ,
                             file_actions=[(os.POSIX_SPAWN_DUP2, fd, 1), (os.POSIX_SPAWN_DUP2, fd, 2)])
        os.close(fd)
        running[pid] = dict(k=k, t=time.monotonic(), started=dt.datetime.now(dt.timezone.utc).isoformat(),
                            argv=argv, live_peak=0, solo=solo, killed=None, conc=len(running) + 1)
        print(f'[{time.monotonic()-t0:8.1f}s] start {k} (est {est_r[k]/GiB:.2f} GiB, {est_s[k]:.0f}s'
              f'{", solo" if solo else ""})', flush=True)

    def admit():
        nonlocal ready
        held = []
        while ready and len(running) < args.workers:
            _, k = heapq.heappop(ready)
            if any(j['solo'] for j in running.values()):
                held.append((-cp[k], k)); break
            solo = k in solo_next
            used = sum(max(est_r[j['k']], j['live_peak']) for j in running.values())
            if running and (solo or used + est_r[k] > budget):
                held.append((-cp[k], k)); continue
            start(k, solo)
        for h in held: heapq.heappush(ready, h)

    def finish(pid, status, usage):
        nonlocal done
        j = running.pop(pid); k = j['k']
        code = os.waitstatus_to_exitcode(status)
        peak = usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
        wall = time.monotonic() - j['t']
        row = dict(source=os.path.relpath(src[k], BASE), sha256=hashlib.sha256(src[k].read_bytes()).hexdigest(),
                   system=platform.system(), arch=platform.machine(), args=j['argv'][1:], started=j['started'],
                   method='wait4', limit_kib=cap//1024, guard_hit=bool(j['killed']), lean_threads=args.threads,
                   pid=pid, wall_s=round(wall, 4), user_s=usage.ru_utime, sys_s=usage.ru_stime, exit=code,
                   peak_rss_bytes=peak, b1_module=k, b1_concurrent_at_start=j['conc'], b1_solo=j['solo'],
                   b1_est_rss=est_r[k], b1_est_s=round(est_s[k], 2), b1_killed=j['killed'])
        log_row(out/'runs.jsonl', row); log_row(out/'b1_jobs.jsonl', row)
        tag = f'[{time.monotonic()-t0:8.1f}s] '
        if code == 0 and not j['killed']:
            (out/(k.replace('.', '/') + '.sha256')).write_text(st[k]); done += 1
            print(f'{tag}ok    {k}  {wall:.1f}s  {peak/GiB:.2f} GiB', flush=True)
            for u in users[k]:
                if u in indeg:
                    indeg[u] -= 1
                    if indeg[u] == 0 and u not in blocked: heapq.heappush(ready, (-cp[u], u))
        elif j['killed'] == 'budget' and not j['solo']:
            print(f'{tag}requeue {k} alone (summed RSS over budget)', flush=True)
            solo_next.add(k); heapq.heappush(ready, (-cp[k], k))
        else:
            print(f'{tag}FAIL  {k}  exit {code} {j["killed"] or ""}  log {out}/logs/{k}.log', flush=True)
            failed.append(k)
            stack = list(users[k])
            while stack:
                u = stack.pop()
                if u not in blocked: blocked.add(u); stack.extend(users[u])

    def stop(sig, frame):
        for pid in running:
            try: os.kill(pid, signal.SIGTERM)
            except ProcessLookupError: pass
        sys.exit(130)
    signal.signal(signal.SIGINT, stop); signal.signal(signal.SIGTERM, stop)

    admit()
    while running:
        while True:
            try: pid, status, usage = os.wait4(-1, os.WNOHANG)
            except ChildProcessError: pid = 0
            if not pid: break
            if pid in running: finish(pid, status, usage)
        total = 0
        for pid, j in running.items():
            r = vmrss(pid); j['live_peak'] = max(j['live_peak'], r); total += r
            if r > cap and not j['killed']:
                j['killed'] = 'job_cap'; os.kill(pid, signal.SIGTERM)
                print(f'  guard: {j["k"]} at {r/GiB:.2f} GiB over job cap', flush=True)
        if total > budget and len(running) > 1:
            pid = max((p for p in running if not running[p]['killed']), key=lambda p: running[p]['t'], default=None)
            if pid:
                running[pid]['killed'] = 'budget'; os.kill(pid, signal.SIGTERM)
                print(f'  guard: summed RSS {total/GiB:.2f} GiB, stopping youngest {running[pid]["k"]}', flush=True)
        admit()
        if running: time.sleep(0.25)
    wall = time.monotonic() - t0
    print(f'B1 done: {done} checked, {len(failed)} failed, {len(blocked)} blocked, elapsed {wall:.1f}s')
    if failed: print('failed:', ' '.join(failed))
    return 1 if failed else 0

def missing_upstream():
    """Public imports with no .olean on LEAN_PATH (lake env sets it).  None if LEAN_PATH is unset."""
    paths = [Path(p) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    if not paths: return None
    return sorted(m for m in PUBLIC_USED
                  if not any((p/(m.replace('.', '/') + '.olean')).exists() for p in paths))

def build_upstream(mods, out):
    """Build missing Mathlib/VCVio modules with lake in the current (.upstream) directory."""
    import subprocess
    t = time.monotonic()
    print(f'lake build for {len(mods)} missing upstream modules: {" ".join(mods[:8])}{" ..." if len(mods) > 8 else ""}', flush=True)
    p = subprocess.Popen(['lake', 'build', *mods])
    _, status, usage = os.wait4(p.pid, 0)
    row = dict(b1_module='<lake build upstream>', modules=mods, wall_s=round(time.monotonic()-t, 2),
               exit=os.waitstatus_to_exitcode(status), peak_rss_bytes=usage.ru_maxrss*1024,
               started=dt.datetime.now(dt.timezone.utc).isoformat())
    log_row(out/'b1_upstream.jsonl', row)
    print(f'lake build exit {row["exit"]} in {row["wall_s"]}s', flush=True)
    return row['exit'] == 0

def cached(out, k, st):
    dest = out/(k.replace('.', '/') + '.olean'); tag = dest.with_suffix('.sha256')
    return dest.exists() and tag.exists() and tag.read_text() == st[k]

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('targets', nargs='*')
    ap.add_argument('--roots-2753', action='store_true', help='add every Uniform2753*.lean as a target')
    ap.add_argument('--plan', action='store_true')
    ap.add_argument('--overlay', action='append', default=[], help='directory of extra/overriding .lean files')
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--threads', type=int, default=int(os.environ.get('UNIFORM_LEAN_THREADS', 2)))
    avail = mem_available()
    ap.add_argument('--budget-gib', type=float,
                    default=round(min(22.0, 0.9*avail/GiB), 2) if avail else 22.0,
                    help='summed RSS budget (default min(22, 0.9*MemAvailable))')
    ap.add_argument('--job-cap-gib', type=float, default=15.0)
    ap.add_argument('--default-gib', type=float, help='estimate for unmeasured modules (default median)')
    ap.add_argument('--default-s', type=float, help='seconds estimate for unmeasured modules')
    ap.add_argument('--out', default=str(ROOT/'.build'))
    ap.add_argument('--no-upstream-build', action='store_true', help='fail instead of lake-building missing Mathlib modules')
    ap.add_argument('--json', help='write the plan as JSON here')
    a = ap.parse_args()
    a.job_cap_gib = min(a.job_cap_gib, a.budget_gib)
    src, extra = source_index(a.roots_2753, a.overlay)
    targets = a.targets + extra
    if not targets: ap.error('give targets or --roots-2753')
    deps = closure(src, targets)
    order = list(TopologicalSorter(deps).static_order())
    out = Path(a.out); out.mkdir(exist_ok=True)
    est = Estimator(src, out, a.default_gib, a.default_s)
    est_s, est_r = {}, {}
    for k in order: est_s[k], est_r[k] = est(k)
    cp, users = critical_paths(order, deps, est_s)
    st = stamps(src, deps, order)
    todo = [k for k in order if not cached(out, k, st)]
    kinds = {x: sum(1 for k in order if est.kind[k] == x) for x in ('sha', 'name', 'modeled', 'default')}
    budget = int(a.budget_gib*GiB)
    span, peak, solo = simulate(set(todo), deps, users, est_s, est_r, cp, a.workers, budget)
    span1, _, _ = simulate(set(todo), deps, users, est_s, est_r, cp, 1, budget)
    src_bytes = sum(src[k].stat().st_size for k in order)
    heavy = sorted(order, key=lambda k: -est_r[k])[:5]
    plan = dict(targets=len(targets), modules=len(order), to_check=len(todo), source_bytes=src_bytes,
                estimate_match=kinds, worker_seconds=round(sum(est_s[k] for k in todo), 1),
                critical_path_s=round(max((cp[k] for k in todo), default=0), 1),
                simulated_makespan_s={'1': round(span1, 1), str(a.workers): round(span, 1)},
                simulated_peak_sum_gib=round(peak/GiB, 2), over_budget_solo=solo,
                budget_gib=a.budget_gib, unindexed_fallback=sorted(FALLBACK), heaviest=[(k, round(est_r[k]/GiB, 2)) for k in heavy])
    mu = missing_upstream()
    plan['missing_upstream_oleans'] = mu if mu is not None else 'unknown (run under lake env)'
    print(json.dumps(plan, indent=1))
    if a.json: Path(a.json).write_text(json.dumps(dict(plan, order=order, deps=deps,
                                                      est={k: [est_s[k], est_r[k], est.kind[k]] for k in order}), indent=0))
    if a.plan: return 0
    if mu and (a.no_upstream_build or not build_upstream(mu, out)):
        sys.exit('Missing upstream oleans: ' + ' '.join(mu))
    return run(a, src, deps, order, st, est_s, est_r, cp, users, out)

if __name__ == '__main__':
    sys.exit(main())
