"""Measure signer source dependencies at pinned commits without a checkout or Lean build."""
import csv
import io
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
from build import EXTERNAL_ROOTS, header_imports

BASE = '7861ba0a8'
WALK = 'df3dfa691'
ENTRY = 'SignLogOwnerComplete2752'
FLOOR = ('SignCallFloor2752', 'SignLogBootComplete2752')
LOCAL = 'SignLogCapLocalWitness2752'
SECURITY = 'SecurityClose2752'


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT).decode()


def sources(ref):
    result = {}
    for row in git('ls-tree', '-r', ref, 'src').splitlines():
        meta, path = row.split('\t', 1)
        if path.endswith('.lean'):
            result[path[4:-5].replace('/', '.')] = meta.split()[2]
    return result


def measurements(closure, files, folder):
    """Compare source-identical modules only. Dependency and compiler states may differ."""
    import re
    jobs = {
        'P-20261229T232229-primary-capsplit2': '9c1dd1ff6',
        'P-20261230T032701-primary-capsplit3': '9c1dd1ff6',
        'P-20261230T150400-primary-a5lower2': '2d983209f',
    }
    import decimal
    times = {}
    rss = {}
    for job, ref in jobs.items():
        done = sources(ref)
        for log in sorted((folder / job).glob('*.log')):
            mod = log.stem
            if mod not in closure or files[mod] != done.get(mod):
                continue
            data = log.read_bytes()
            seconds = re.findall(rb'([0-9.]+)\s+real\s+', data)
            sizes = re.findall(rb'(\d+)\s+maximum resident set size', data)
            if not sizes or not seconds:
                continue
            peak = max(map(int, sizes))
            rss[mod] = max(rss.get(mod, 0), peak)
            if not log.with_suffix('.olean').exists() or b'error:' in data or b'error(' in data:
                continue
            duration = sum(decimal.Decimal(s.decode()) for s in seconds)
            times[mod] = min(times.get(mod, duration), duration)
    print('time samples', len(times), 'serial real seconds', sum(times.values()))
    print('rss samples', len(rss), 'max', max(((s, m) for m, s in rss.items()), default=None))
    print('untimed', len(closure - times.keys()))
    print('missing peaks', len(closure - rss.keys()))


def inventory():
    table = csv.DictReader(io.StringIO(git('show', BASE + ':tables/EXCLUDED.csv')))
    excluded = {r['module']: int(r['bytes']) for r in table}
    files = sources(BASE)
    fallback = sources(WALK)
    cache = {}
    redirects = {}
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:

        def get(name):
            if name not in cache:
                reader.stdin.write((files[name] + '\n').encode())
                reader.stdin.flush()
                sha, kind, length = reader.stdout.readline().split()
                if kind != b'blob' or sha.decode() != files[name]:
                    raise ValueError(name)
                n = int(length)
                data = reader.stdout.read(n)
                if len(data) != n or reader.stdout.read(1) != b'\n':
                    raise EOFError(name)
                cache[name] = n, header_imports(data.decode())
            return cache[name]

        def walk(roots):
            todo, seen, gaps = list(roots), set(), set()
            while todo:
                name = todo.pop()
                if name in seen or name.partition('.')[0] in EXTERNAL_ROOTS:
                    continue
                if name not in files:
                    gaps.add(name)
                    continue
                seen.add(name)
                todo.extend(redirects.get((name, dep), dep) for dep in get(name)[1])
            return seen, gaps

        def report(label, *roots):
            seen, gaps = walk(roots)
            tables = gaps & excluded.keys()
            missing = gaps - tables
            print(label, len(seen), sum(get(m)[0] for m in seen),
                  len(tables), sum(excluded[m] for m in tables), len(missing))
            return missing

        print('graph files bytes excluded historical_bytes unresolved')
        report('security', SECURITY)
        report('owner', ENTRY)
        report('floor', *FLOOR)
        report('local', LOCAL)
        roots = (ENTRY, *FLOOR, LOCAL)
        report('union', *roots)
        redirects['SignLogComplete2752', SECURITY] = 'Assembly2752Limits'
        report('split-completeness', *roots)
        redirects['ReaderOwnerIssue2752', 'Uniform2752MaskFirstFacts'] = 'Uniform2752MaskOwnerWitness'
        missing = report('split-both', *roots)
        print('unresolved:', *sorted(missing))
        added = set()
        while True:
            new = (missing & fallback.keys()) - excluded.keys() - files.keys()
            if not new:
                break
            files.update({m: fallback[m] for m in new})
            added.update(new)
            _, missing = walk(roots)
        print('from', WALK, *sorted(added))
        report('with-walk', *roots)
        report('with-security', *roots, SECURITY)
        if missing - excluded.keys():
            print('still unresolved:', *sorted(missing - excluded.keys()))
        if len(sys.argv) == 2:
            measurements(walk(roots)[0], files, Path(sys.argv[1]))
        reader.stdin.close()


if __name__ == '__main__':
    inventory()
