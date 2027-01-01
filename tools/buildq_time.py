"""Summarize buildq compilation timings and schedule the source import DAG.

A cost of zero for an unmeasured module is used only in the explicitly
partial projection. External packages are assumed already built. Costs use
measured user plus system CPU on one worker slot. The schedule excludes
memory admission, export, replay, and work outside the source DAG.
"""
import argparse
import csv
from graphlib import TopologicalSorter
import hashlib
import heapq
import re
from pathlib import Path
import runpy
import statistics
import subprocess

header_imports = runpy.run_path(str(Path(__file__).with_name('build.py')))['header_imports']
VM_TIME = {
    'user': re.compile(r'^\s*User time \(seconds\): ([\d.]+)', re.M),
    'sys': re.compile(r'^\s*System time \(seconds\): ([\d.]+)', re.M),
    'wall': re.compile(r'^\s*Elapsed \(wall clock\) time \([^)]+\): ([\d:.]+)', re.M),
}
HOST_TIME = re.compile(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys')
NORMAL_EXIT = re.compile(r'^\s*Exit status: 0\s*$', re.M)
BUILD_SUMMARY = re.compile(r'^built (\d+) failed (\d+) ', re.M)
PROBE_ONLY = re.compile(r'^probe, imports only, not compiled:\s+(\S+)', re.M)
JOB_FAILURE = re.compile(r'^(\S+) rc (?!0\s)-?\d+\b', re.M)


def read_manifest(path):
    with path.open() as stream:
        return {row['module']: row for row in csv.DictReader(stream, delimiter='\t')}


def seconds(stamp):
    return sum(float(v) * 60**i for i, v in enumerate(reversed(stamp.split(':'))))


def parse_timing(text):
    vm = {name: field.findall(text) for name, field in VM_TIME.items()}
    if all(len(values) == 1 for values in vm.values()):
        return (float(vm['user'][0]) + float(vm['sys'][0]), seconds(vm['wall'][0]))
    host = HOST_TIME.findall(text)
    if len(host) == 1:
        wall, user, system = map(float, host[0])
        return user + system, wall
    return None


def collect_logs(directory, manifest, failures):
    success = {}
    other = {}
    for module, row in manifest.items():
        log = directory / (module + '.log')
        if not log.is_file():
            continue
        text = log.read_text(errors='replace')
        timing = parse_timing(text)
        trace = directory / (module + '.trace')
        if timing is None:
            continue
        killed = 'Command terminated by signal' in text or 'OOM: killed' in text
        bad_exit = 'Exit status:' in text and not NORMAL_EXIT.search(text)
        if (module not in failures and not killed and not bad_exit and
                row['state'] == 'build' and trace.is_file() and
                trace.read_text().strip() == row['trace']):
            success[module] = timing
        else:
            other[module] = timing
    return success, other


def revisions(repo, rev):
    if rev is None:
        return {}
    listing = subprocess.check_output(
        ['git', 'ls-tree', '-r', '-z', rev, '--', 'src/'], cwd=repo)
    paths = {}
    for line in listing.decode().split('\0'):
        if line.endswith('.lean'):
            entry, path = line.split('\t', 1)
            paths[path[4:-5].replace('/', '.')] = entry.split()[2]
    return paths


def read_blob(proc, object_id):
    proc.stdin.write((object_id + '\n').encode())
    proc.stdin.flush()
    header = proc.stdout.readline().split()
    if len(header) != 3 or header[1] != b'blob':
        raise ValueError(f'could not read source blob {object_id}')
    data = proc.stdout.read(int(header[2]))
    if proc.stdout.read(1) != b'\n':
        raise ValueError(f'incomplete source blob {object_id}')
    return data


def source_imports(data, expected_hash):
    if hashlib.sha256(data).hexdigest() == expected_hash:
        return header_imports(data.decode())
    normalized = data.replace(b'\r\n', b'\n').replace(b'\r', b'\n')
    if hashlib.sha256(normalized).hexdigest() == expected_hash:
        return header_imports(normalized.decode())
    return None


def import_graph(manifest, source_dirs, repo, rev):
    paths = revisions(repo, rev)
    deps = {}
    outside = set()
    missing = []
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=repo,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for module, row in manifest.items():
            imports = None
            for directory in source_dirs:
                flat = directory / (module + '.lean')
                nested = directory / (module.replace('.', '/') + '.lean')
                for path in dict.fromkeys((flat, nested)):
                    if path.is_file():
                        imports = source_imports(path.read_bytes(), row['sha256'])
                        if imports is not None:
                            break
                if imports is not None:
                    break
            if imports is None and module in paths:
                imports = source_imports(read_blob(proc, paths[module]), row['sha256'])
            if imports is None:
                missing.append(module)
            else:
                deps[module] = set(imports) & manifest.keys()
                outside.update(set(imports) - manifest.keys())
        proc.stdin.close()
        if proc.wait():
            raise ValueError('git cat-file failed')
    return deps, outside, missing


def schedule(deps, costs):
    order = list(TopologicalSorter(deps).static_order())
    next_modules = {module: [] for module in order}
    for module, imports in deps.items():
        for imported in imports:
            next_modules[imported].append(module)

    distances = {}
    successor = {}
    for module in reversed(order):
        child = max(next_modules[module], key=lambda m: (distances[m], m), default=None)
        distances[module] = costs[module] + (distances[child] if child is not None else 0)
        successor[module] = child
    roots = (module for module in order if not deps[module])
    root = max(roots, key=lambda m: (distances[m], m), default=None)
    critical_path = []
    current = root
    while current is not None:
        critical_path.append(current)
        current = successor[current]

    remaining = {module: len(dep) for module, dep in deps.items()}
    ready = [(-distances[m], m) for m in order if remaining[m] == 0]
    heapq.heapify(ready)
    running = []
    done = 0
    wall = 0
    while ready or running:
        while ready and len(running) < 2:
            _, module = heapq.heappop(ready)
            heapq.heappush(running, (wall + costs[module], module))
        wall = running[0][0]
        while running and running[0][0] == wall:
            _, module = heapq.heappop(running)
            done += 1
            for child in next_modules[module]:
                remaining[child] -= 1
                if remaining[child] == 0:
                    heapq.heappush(ready, (-distances[child], child))
    assert done == len(order)
    return wall, distances[root] if root is not None else 0, critical_path


def report(args):
    build_out = args.build_out.read_text(errors='replace')
    logs = args.logs or args.build_out.parent
    manifest = read_manifest(args.manifest or logs / 'MANIFEST.tsv')
    failures = set(JOB_FAILURE.findall(build_out))
    fresh, other = collect_logs(logs, manifest, failures)
    excluded = set(PROBE_ONLY.findall(build_out)) & manifest.keys()
    weights = dict(fresh)
    historical = {}
    for path in args.history:
        old_manifest = read_manifest(path / 'MANIFEST.tsv')
        old_out = path / 'build.out'
        if not old_out.is_file():
            raise ValueError(f'missing build.out for historical logs in {path}')
        old_failures = set(JOB_FAILURE.findall(old_out.read_text(errors='replace')))
        old, _ = collect_logs(path, old_manifest, old_failures)
        for name, timing in old.items():
            if name in manifest and name not in fresh and all(
                    old_manifest[name][k] == manifest[name][k] for k in ('sha256', 'trace')):
                historical.setdefault(name, []).append(timing)
    for name, values in historical.items():
        weights[name] = tuple(statistics.mean(times) for times in zip(*values))

    untimed = manifest.keys() - weights.keys() - excluded
    print(f'Modules: {len(manifest)} · measured fresh: {len(fresh)} · '
          f'trace-matched historical: {len(historical)} · untimed: {len(untimed)} · '
          f'imports-only probes: {len(excluded)}')
    print(f'Fresh successful CPU: {sum(t[0] for t in fresh.values()):.2f} s')
    print(f'Failed or unverified logged CPU: {sum(t[0] for t in other.values()):.2f} s')
    cpu_demand = sum(t[0] for t in weights.values())
    print(f'CPU used for projection: {cpu_demand:.2f} s')
    summary = BUILD_SUMMARY.findall(build_out)
    complete_run = bool(summary) and summary[-1][1] == '0'
    if untimed:
        print('Untimed examples: ' + ', '.join(sorted(untimed)[:12]))

    deps, outside, missing = import_graph(
        manifest, [logs, *args.source_dir], args.repo, args.rev)
    print(f'Import DAG: {len(deps)} source-verified nodes, {sum(map(len, deps.values()))} '
          f'local edges, {len(outside)} names outside manifest')
    if missing:
        print(f'Scheduling unavailable: {len(missing)} module sources missing or mismatched.')
        print('Examples: ' + ', '.join(sorted(missing)[:12]))
    elif not weights:
        print('Scheduling unavailable: no trace-verified process timings.')
    else:
        unresolved = any(line.startswith('UNRESOLVED ') for line in build_out.splitlines())
        private = re.findall(r'^private-only imports from old snapshot: (\d+)', build_out, re.M)
        partial = bool(untimed or not complete_run or unresolved or any(int(n) for n in private))
        scope = 'partial; unpriced modules set to zero' if partial else 'fully priced module compilation'
        wall, critical, path = schedule(deps, {m: weights.get(m, (0, 0))[0] for m in manifest})
        print(f'Two-slot wall estimate: {wall:.2f} s ({scope})')
        print(f'Critical path: {critical:.2f} s · ' + ' → '.join(path))
        print(f'Ideal lower bound for priced work: {max(cpu_demand/2, critical):.2f} s')
        print('CPU-weighted schedule assumes two available workers and no memory contention.')
        print(f'Budget {args.budget:,.0f} s; projection margin {args.budget-wall:+,.2f} s '
              '(before exports and comparator replay)')
    print('Top 30 by CPU, with observed wall time')
    print('module\tcpu_s\telapsed_s\ttiming_source')
    for module in sorted(weights, key=lambda m: (-weights[m][0], m))[:30]:
        cpu, elapsed = weights[module]
        source = 'fresh' if module in fresh else 'historical'
        print(f'{module}\t{cpu:.2f}\t{elapsed:.2f}\t{source}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build_out', type=Path)
    parser.add_argument('--logs', type=Path, help='directory of process logs and receipts')
    parser.add_argument('--manifest', type=Path, help='default: MANIFEST.tsv beside logs')
    parser.add_argument('--rev', help='job Git revision used to recover unsaved sources')
    parser.add_argument('--repo', type=Path, default=Path.cwd(), help='Git repository containing --rev')
    parser.add_argument('--source-dir', action='append', type=Path, default=[],
                        help='additional source snapshot, checked against manifest hashes')
    parser.add_argument('--history', action='append', type=Path, default=[],
                        help='additional build dir on the same platform for exact-trace timing')
    parser.add_argument('--budget', type=float, default=34500)
    report(parser.parse_args())


if __name__ == '__main__':
    main()
