#!/usr/bin/env python3
"""Simulate a clean build of the checkable closure on W workers under a memory cap.

Reads per-module measurements from a checked-in table (default data/build_timings.csv,
columns module, wall_s, cpu_s, peak_mib; other columns are ignored, lines starting with
`#` are comments), builds the import DAG with tools/build.py's header parser, and
simulates a build in which:

  * each of W workers compiles one module at a time (one `lean` process);
  * a module starts only when all its local imports are done, and only if the summed
    peak resident memory of the running modules plus the new one stays at or below
    the cap (a hard cap on the sum of peaks, not an average);
  * idle workers pick the ready module of highest priority that fits (list scheduling).

Priorities: `cp` (default) is critical-path order (longest remaining path of durations
to any sink); `topo` is plain topological order (the baseline); `descendants` is the
number of transitive importers, the order tools of this kind often use. The report
always shows cp and topo.

Default targets: every module of src/ whose import closure is complete, i.e. reaches
no excluded table (tables/EXCLUDED.csv) and no missing local module. Positional
arguments replace this with the closures of the named modules; excluded tables in such
a closure are reported and left out. Other missing local imports are errors: the
scheduler cannot determine the named targets' dependencies.

Modules with no row in the table get a flagged default (--missing: the median or 90th
percentile of the measured rows in the target set, column by column, or zero); they are
listed in the report. If no selected module has a measurement, only --missing zero
can simulate the unmeasured modules. Durations are wall_s by default (--time cpu uses cpu_s).
Output: makespan for W workers, the lower bound max(critical path, total/W),
single-worker total CPU and wall, the peak summed memory reached, modules whose own
peak exceeds cap/W or the cap, and whether the makespan fits the budget (default 10 h).

    python tools/schedule.py                       # default table, 2 workers, 24 GiB
    python tools/schedule.py --workers 3 --cap-gib 30 --json
    python tools/schedule.py --list-missing-on-path  # unmeasured critical-path modules
    python tools/schedule.py --table other_machine.csv --mem-add-mib 2600 Uniform2754Roots

Deterministic: ties are broken by module name; no randomness, no wall clock.
"""
from pathlib import Path
import argparse, csv, heapq, json, math, statistics, sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import ROOT, EXTERNAL_ROOTS, header_imports, all_modules, excluded_tables, src_path  # noqa: E402


def read_graph(mods):
    """Local imports, excluded-table imports and unknown imports of every module."""
    tables = excluded_tables()
    have = set(mods)
    deps, absent, unknown = {}, {}, {}
    for m in mods:
        loc = []
        for imp in header_imports(src_path(m).read_text(errors='replace')):
            if imp in have: loc.append(imp)
            elif imp in tables: absent.setdefault(m, set()).add(imp)
            elif imp.split('.')[0] not in EXTERNAL_ROOTS: unknown.setdefault(m, set()).add(imp)
        deps[m] = sorted(set(loc))
    return deps, absent, unknown


def topo(deps, nodes):
    """Deterministic topological order of `nodes` (Kahn, smallest name first)."""
    indeg = {m: 0 for m in nodes}
    users = {m: [] for m in nodes}
    for m in nodes:
        for d in deps[m]:
            if d in indeg: indeg[m] += 1; users[d].append(m)
    heap = [m for m in nodes if indeg[m] == 0]; heapq.heapify(heap)
    out = []
    while heap:
        m = heapq.heappop(heap); out.append(m)
        for u in users[m]:
            indeg[u] -= 1
            if indeg[u] == 0: heapq.heappush(heap, u)
    if len(out) != len(nodes): sys.exit('import cycle among ' + ', '.join(sorted(set(nodes) - set(out))[:10]))
    return out


def complete_modules(deps, absent, unknown, order):
    bad = set(absent) | set(unknown)
    ok = set()
    for m in order:
        if m not in bad and all(d in ok for d in deps[m]): ok.add(m)
    return ok


def closure(deps, roots):
    seen, stack = set(), list(roots)
    while stack:
        m = stack.pop()
        if m in seen: continue
        seen.add(m); stack.extend(deps.get(m, ()))
    return seen


def nonnegative(value):
    message = 'expected a finite nonnegative number'
    try:
        number = float(value)
    except (ValueError, TypeError):
        raise argparse.ArgumentTypeError(message) from None
    if not math.isfinite(number) or number < 0:
        raise argparse.ArgumentTypeError(message)
    return number


def read_table(path):
    with open(path, newline='', encoding='utf-8') as f:
        reader = csv.DictReader((line for line in f if not line.startswith('#')), strict=True)
        try:
            fields = reader.fieldnames or []
            need = {'module', 'wall_s', 'cpu_s', 'peak_mib'}
            if not need <= set(fields): sys.exit(f'{path}: needs columns {sorted(need)}')
            if any(fields.count(key) > 1 for key in need | {'source'}):
                sys.exit(f'{path}: duplicate timing columns')
            rows = list(reader)
        except csv.Error as exc:
            sys.exit(f'{path}: invalid CSV: {exc}')
    out = {}
    for record, r in enumerate(rows, start=2):
        # DictReader stores surplus fields under None and pads short records with None.
        if None in r:
            sys.exit(f'{path}: CSV record {record}: extra fields after {len(fields)} columns')
        for key, value in r.items():
            if value is None: sys.exit(f'{path}: CSV record {record}: missing field for {key}')
        m = (r['module'] or '').strip()
        if not m: sys.exit(f'{path}: missing module name')
        if m in out: sys.exit(f'{path}: duplicate row for {m}')
        out[m] = {'source': (r.get('source') or '').strip()}
        for column in ('wall_s', 'cpu_s', 'peak_mib'):
            try:
                out[m][column] = nonnegative(r[column])
            except argparse.ArgumentTypeError as exc:
                sys.exit(f'{path}: {m}: {column}: {exc}')
    return out


def percentile(xs, q):
    xs = sorted(xs)
    if not xs: return 0.0
    k = (len(xs) - 1) * q
    lo = int(k); hi = min(lo + 1, len(xs) - 1)
    return xs[lo] + (xs[hi] - xs[lo]) * (k - lo)


def simulate(order, deps, dur, mem, workers, cap, prio):
    """List scheduling with a summed-memory cap. Returns makespan, peak memory sum and events."""
    rank = {m: i for i, m in enumerate(sorted(order, key=lambda m: (-prio[m], m)))}
    left = {m: len(deps[m]) for m in order}
    users = {m: [] for m in order}
    for m in order:
        for d in deps[m]: users[d].append(m)
    ready = [(rank[m], m) for m in order if left[m] == 0]; heapq.heapify(ready)
    running = []  # heap of (finish, module, worker)
    # No more than one worker per module can ever be active.
    free = list(range(min(workers, len(order))))
    t = used = peak = 0.0
    events, over_cap, blocked_s, last_t = [], [], 0.0, 0.0
    while ready or running:
        held = []
        while free and ready:  # fill idle workers in priority order with what fits
            r, m = heapq.heappop(ready)
            if used + mem[m] <= cap or not running:
                if used + mem[m] > cap: over_cap.append(m)  # cannot fit even alone: run it alone, flagged
                w = free.pop(0); used += mem[m]; peak = max(peak, used)
                heapq.heappush(running, (t + dur[m], m, w)); events.append((t, t + dur[m], w, m, used))
            else:
                held.append((r, m))
        for x in held: heapq.heappush(ready, x)
        if not running: break
        nt = running[0][0]
        if free and ready: blocked_s += (nt - t) * min(len(free), len(ready))
        t = nt
        while running and running[0][0] == t:
            _, m, w = heapq.heappop(running); free.append(w); free.sort()
            for u in users[m]:
                left[u] -= 1
                if left[u] == 0: heapq.heappush(ready, (rank[u], u))
        # Repeated subtraction can leave a residue even after all jobs finish.
        used = math.fsum(mem[m] for _, m, _ in running)
        last_t = t
    return {'makespan_s': last_t, 'peak_sum_mib': peak, 'memory_blocked_worker_s': blocked_s,
            'over_cap': sorted(over_cap), 'events': events}


def bottom_levels(order, deps, dur):
    users = {m: [] for m in order}
    for m in order:
        for d in deps[m]: users[d].append(m)
    bl = {}
    for m in reversed(order):
        bl[m] = dur[m] + max((bl[u] for u in users[m]), default=0.0)
    return bl


def descendants(order, deps):
    users = {m: [] for m in order}
    for m in order:
        for d in deps[m]: users[d].append(m)
    desc = {}
    for m in reversed(order):
        s = set()
        for u in users[m]: s |= desc[u]; s.add(u)
        desc[m] = s
    return {m: len(desc[m]) for m in order}


def hms(s):
    s = int(round(s)); return f'{s // 3600}h{s % 3600 // 60:02d}m'


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('targets', nargs='*', help='modules whose closures to schedule (default: every complete module)')
    ap.add_argument('--table', default=str(ROOT / 'data' / 'build_timings.csv'))
    ap.add_argument('--workers', '-w', type=int, default=2)
    ap.add_argument('--cap-gib', type=nonnegative, default=24.0, help='hard cap on the summed peaks of running modules')
    ap.add_argument('--budget-hours', type=nonnegative, default=10.0)
    ap.add_argument('--time', choices=['wall', 'cpu'], default='wall', help='column used as module duration')
    ap.add_argument('--priority', choices=['cp', 'topo', 'descendants'], default='cp')
    ap.add_argument('--missing', choices=['p90', 'median', 'zero'], default='p90',
                    help='default for modules with no row (per column, over measured target modules)')
    ap.add_argument('--mem-scale', type=nonnegative, default=1.0, help='multiply every peak')
    ap.add_argument('--mem-add-mib', type=float, default=0.0,
                    help='add to every peak after scaling (e.g. memory another platform counts and this table does not)')
    ap.add_argument('--time-scale', type=nonnegative, default=1.0, help='multiply every duration (e.g. a faster machine)')
    output = ap.add_mutually_exclusive_group()
    output.add_argument('--json', action='store_true', help='print the report as JSON')
    output.add_argument('--list-missing-on-path', action='store_true',
                        help='list only unmeasured modules on the critical path, dependencies first')
    ap.add_argument('--schedule-out', help='write the simulated schedule (start, end, worker, module) as CSV')
    a = ap.parse_args(argv)
    if a.workers < 1: sys.exit('--workers must be at least 1')
    if a.workers > sys.float_info.max: ap.error('--workers exceeds the finite range for per-worker estimates')

    cap = a.cap_gib * 1024
    budget = a.budget_hours * 3600
    if not math.isfinite(cap): ap.error('--cap-gib overflows in MiB')
    if not math.isfinite(budget): ap.error('--budget-hours overflows in seconds')
    if not math.isfinite(a.mem_add_mib): ap.error('--mem-add-mib must be finite')

    mods = all_modules()
    deps, absent, unknown = read_graph(mods)
    full_order = topo(deps, mods)
    complete = complete_modules(deps, absent, unknown, full_order)
    if a.targets:
        for t in a.targets:
            if t not in deps: sys.exit('no module ' + t + ' in src/')
        nodes = closure(deps, a.targets)
        unresolved = sorted({x for m in nodes for x in unknown.get(m, ())})
        if unresolved:
            ap.error('unknown local imports in selected closure: ' + ', '.join(unresolved))
        left_out = sorted({x for m in nodes for x in absent.get(m, ())})
    else:
        nodes, left_out = complete, []
    order = [m for m in full_order if m in nodes]
    sub = {m: [d for d in deps[m] if d in nodes] for m in order}

    table = read_table(a.table)
    if a.schedule_out and Path(a.schedule_out).exists() and Path(a.schedule_out).samefile(a.table):
        ap.error('--schedule-out must not overwrite the timing table')
    measured = [m for m in order if m in table]
    missing = [m for m in order if m not in table]
    if missing and not measured and a.missing != 'zero':
        ap.error(f'cannot estimate {a.missing}: no measured modules in the selected closure; '
                 'supply timings with --table or use --missing zero for a lower bound')
    stat = {'p90': lambda xs: percentile(xs, 0.9), 'median': lambda xs: percentile(xs, 0.5),
            'zero': lambda xs: 0.0}[a.missing]
    default = {c: stat([table[m][c] for m in measured]) for c in ('wall_s', 'cpu_s', 'peak_mib')}
    row = {m: table.get(m, default) for m in order}
    col = 'wall_s' if a.time == 'wall' else 'cpu_s'
    dur = {m: row[m][col] * a.time_scale for m in order}
    mem = {m: row[m]['peak_mib'] * a.mem_scale + a.mem_add_mib for m in order}
    for m, peak in mem.items():
        if not math.isfinite(peak) or peak < 0:
            ap.error(f'{m}: adjusted peak must be finite and nonnegative')
    total_wall = sum(row[m]['wall_s'] for m in order) * a.time_scale
    total_cpu = sum(row[m]['cpu_s'] for m in order) * a.time_scale
    total_dur = sum(dur.values())
    if not all(map(math.isfinite, (total_wall, total_cpu, total_dur))):
        ap.error('total time exceeds the finite range; check timings and --time-scale')

    bl = bottom_levels(order, sub, dur)
    prios = {'cp': bl, 'topo': {m: -i for i, m in enumerate(order)}}
    if a.priority == 'descendants': prios['descendants'] = descendants(order, sub)
    runs = {p: simulate(order, sub, dur, mem, a.workers, cap, prios[p]) for p in dict.fromkeys(['cp', 'topo', a.priority])}
    main_run = runs[a.priority]
    cp_len = max(bl.values(), default=0.0)
    lower = max(cp_len, total_dur / a.workers)
    crit = []
    m = max((x for x in order if not sub[x]), key=lambda x: (bl[x], x), default=None)
    users = {x: [] for x in order}
    for x in order:
        for d in sub[x]: users[d].append(x)
    while m is not None:  # walk the critical path from its source
        crit.append(m)
        # Follow the same maximum as bottom_levels, without subtracting rounded durations.
        m = min(users[m], key=lambda u: (-bl[u], u), default=None)
    missing_on_path = [m for m in crit if m not in table]
    big_half = sorted((m for m in order if mem[m] > cap / a.workers), key=lambda m: (-mem[m], m))
    big_cap = sorted(m for m in order if mem[m] > cap)
    sources = {}
    for m in measured:
        sources[table[m]['source'] or '(none)'] = sources.get(table[m]['source'] or '(none)', 0) + 1
    fits_mem = not main_run['over_cap'] and main_run['peak_sum_mib'] <= cap
    rep = {
        'table': Path(a.table).name, 'targets': a.targets or 'complete closures',
        'modules': len(order), 'measured': len(measured), 'missing': len(missing),
        'missing_default': {k: round(v, 2) for k, v in default.items()}, 'missing_policy': a.missing,
        'missing_modules': missing, 'excluded_tables_left_out': left_out,
        'workers': a.workers, 'cap_mib': cap, 'time_column': col, 'mem_scale': a.mem_scale, 'mem_add_mib': a.mem_add_mib, 'time_scale': a.time_scale,
        'priority': a.priority,
        'makespan_s': round(main_run['makespan_s'], 1),
        'makespan_by_priority_s': {p: round(r['makespan_s'], 1) for p, r in runs.items()},
        'lower_bound_s': round(lower, 1), 'critical_path_s': round(cp_len, 1), 'critical_path_modules': len(crit),
        'critical_path_without_row': len(missing_on_path),
        'critical_path_head': crit[:5], 'critical_path_tail': crit[-5:],
        'single_worker_total_cpu_s': round(total_cpu, 1), 'single_worker_total_wall_s': round(total_wall, 1),
        'peak_sum_mib': round(main_run['peak_sum_mib']),
        'peak_sum_by_priority_mib': {p: round(r['peak_sum_mib']) for p, r in runs.items()},
        'memory_blocked_worker_s': round(main_run['memory_blocked_worker_s'], 1),
        'largest_peaks_mib': [[m, round(mem[m])] for m in sorted(order, key=lambda m: (-mem[m], m))[:5]],
        'over_half_cap': [[m, round(mem[m])] for m in big_half], 'over_cap': big_cap,
        'budget_s': budget, 'fits_time': main_run['makespan_s'] <= budget, 'fits_memory': fits_mem,
        'rows_by_source': dict(sorted(sources.items())),
    }
    rep['fits'] = rep['fits_time'] and rep['fits_memory']
    if a.schedule_out:
        with open(a.schedule_out, 'w', newline='') as f:
            w = csv.writer(f); w.writerow(['start_s', 'end_s', 'worker', 'module', 'peak_mib', 'running_sum_mib'])
            for s, e, wk, m, u in main_run['events']:
                w.writerow([round(s, 1), round(e, 1), wk, m, round(mem[m]), round(u)])
    if a.list_missing_on_path:
        for name in missing_on_path:
            print(name)
        return
    if a.json:
        print(json.dumps(rep, indent=1)); return
    print(f"{rep['modules']} modules ({rep['targets'] if a.targets else 'every module with a complete closure'}); "
          f"{rep['measured']} measured, {rep['missing']} without a row (given the {a.missing} default: "
          f"wall {default['wall_s']:.0f} s, cpu {default['cpu_s']:.0f} s, peak {default['peak_mib']:.0f} MiB)")
    if missing: print('  no row:', ', '.join(missing[:12]) + (' ...' if len(missing) > 12 else ''))
    if left_out: print(f'  {len(left_out)} excluded tables in the closure left out')
    print(f"{a.workers} workers, summed-peak cap {a.cap_gib:g} GiB, durations = {col}"
          + (f', mem x{a.mem_scale:g}' if a.mem_scale != 1 else '') + (f', mem +{a.mem_add_mib:g} MiB' if a.mem_add_mib else '') + (f', time x{a.time_scale:g}' if a.time_scale != 1 else ''))
    for p, r in runs.items():
        print(f"  makespan ({p:>11}): {hms(r['makespan_s'])} ({r['makespan_s']:.0f} s), peak summed memory "
              f"{r['peak_sum_mib'] / 1024:.1f} GiB")
    print(f"  lower bound max(critical path, total/{a.workers}): {hms(lower)}; critical path {hms(cp_len)} "
          f"over {len(crit)} modules, {rep['critical_path_without_row']} of them without a row "
          f"({crit[0] if crit else '-'} ... {crit[-1] if crit else '-'})")
    print(f"  single worker: total CPU {hms(total_cpu)} ({total_cpu:.0f} s), total wall {hms(total_wall)} ({total_wall:.0f} s)")
    print(f"  worker-time idle for memory: {main_run['memory_blocked_worker_s']:.0f} s")
    print('  largest peaks: ' + ', '.join(f'{m} {v} MiB' for m, v in rep['largest_peaks_mib']))
    half = rep['over_half_cap']
    print(f"  modules over cap/{a.workers} ({cap / a.workers / 1024:.1f} GiB): "
          + (f'{len(half)}: ' + ', '.join(f'{m} {v} MiB' for m, v in half[:10]) + (' ...' if len(half) > 10 else '')
             if half else 'none')
          + f"; over the cap: {', '.join(big_cap) or 'none'}")
    verdict = 'FITS' if rep['fits'] else 'DOES NOT FIT'
    print(f"Budget {a.budget_hours:g} h: {verdict} ({a.priority} makespan {hms(main_run['makespan_s'])}, "
          f"{(budget - main_run['makespan_s']) / 3600:+.2f} h margin; memory {'within' if fits_mem else 'OVER'} the cap)")


if __name__ == '__main__':
    main(sys.argv[1:])
