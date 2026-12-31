"""Partial signer CPU sample from completed shared-service builds only."""
from collections import Counter, defaultdict
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import os
import re
import time
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from SignerTerminal2752 import read_blobs

manifest, windows, logs = map(Path, sys.argv[1:4])
assert sha256(manifest.read_bytes()).hexdigest() == (
    'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce')
assert sha256(windows.read_bytes()).hexdigest() == (
    'de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315')
skip = set((HERE / 'SignerBypass2752.txt').read_text().split())
rows = {oid: m for line in manifest.read_text().splitlines() for r, m, oid, n in [line.split()]
        if r != 'extra' and m not in skip}
sources = {rows[oid]: text.encode() for oid, text in read_blobs(rows)}
group = {m: g for line in windows.read_text().splitlines() for g, *ms in [line.split()]
         for m in ms if m not in skip}
assert group.keys() == sources.keys()
jobs = ['P-20261229T232229-primary-capsplit2', 'P-20261230T032701-primary-capsplit3',
        'P-20261230T150400-primary-a5lower2', 'P-20261231T005946-primary-a5follow2']
if '--wide' in sys.argv:
    jobs = []
    for f in sorted((logs.parent/'done').glob('*.json')):
        if f.stem.removeprefix('P-')[:15] > '20261231T005946':
            continue
        if (logs/f.stem).is_dir():
            jobs.append(f.stem)
    if '--jobs' in sys.argv:
        pinned = Path(sys.argv[sys.argv.index('--jobs') + 1]).read_text().splitlines()
        if sha256('\n'.join(pinned).encode()).hexdigest() != (
                'cb3f3d84efb747e524e6aba2847b4b4c6a03a794f56d9e9ccdf018ed02e469c9'):
            raise ValueError('expected sorted 734-job inventory')
        if not set(pinned) <= set(jobs):
            raise ValueError('missing completed builds')
        jobs = pinned
    print('wide jobs', len(jobs))
costs = defaultdict(list)
for job in jobs:
    folder = logs / job
    assert folder.is_dir()
    if '--wide' in sys.argv:
        time.sleep(0.015)
    for name in sorted(os.listdir(folder)):
        if not name.endswith('.log') or name[:-4] not in sources:
            continue
        log = folder / name
        m = log.stem
        if m not in sources or not log.with_suffix('.olean').exists():
            continue
        if log.with_suffix('.lean').read_bytes() != sources[m]:
            continue
        data = log.read_text(errors='replace')
        if re.search(r'sorryAx|error[:(]', data):
            continue
        t = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys', data)
        rss = re.findall(r'(\d+)\s+maximum resident set size', data)
        if len(t) != 1 or len(rss) != 1:
            continue
        real, user, system = map(Decimal, t[0])
        costs[m].append((user+system, user, system, real, int(rss[0]), job))

sample = {m: min(ts) for m, ts in costs.items()}
order = sorted(sample)
digest = sha256()
for m in order:
    entry = '\t'.join(map(str, (m, group[m], *sample[m])))
    digest.update((entry+'\n').encode())
    if '--paths' in sys.argv:
        print(entry)
print('sample', len(order), len(sources)-len(order), len({group[m] for m in order}), digest.hexdigest())
print('bytes', sum(len(sources[m]) for m in order), sum(map(len, sources.values())))
print('jobs', Counter(sample[m][-1] for m in order).most_common(8))
print('sums', [sum(sample[m][i] for m in order) for i in range(4)])
print('peak', max((v[4], m) for m, vs in costs.items() for v in vs))
fixed = Decimal('5.76')
launches = len(set(group.values()))*fixed
print('launches', launches)
for multiplier in [Decimal('0.5'), Decimal('1'), Decimal('1.5')]:
    residual = sum(max(0, sample[m][0]-multiplier*fixed) for m in order)
    print('sensitivity', multiplier, residual, launches+residual)
print('complete groups', len(set(group.values()) - {group[m] for m in sources.keys()-sample.keys()}))
print('largest', sorted(((sample[m][1], m) for m in order), reverse=True)[:6])
if '--wide' in sys.argv:
    for m in sorted(costs):
        if m in ['TopAllowanceRows','TopAllowanceCheck']:
            print('allowance', m, len(costs[m]), min(costs[m]), max((v[4],v[-1]) for v in costs[m]))
    highs = {g: max((v[4], m) for m in costs if group[m] == g for v in costs[m])
             for g in {group[m] for m in costs}}
    print('highs', sorted(((x,g,m) for g,(x,m) in highs.items()), reverse=True)[:6])
    print('w055', len([m for m in costs if group[m]=='W055']),
          sum(max(0, v[0]-fixed) for m, v in sample.items() if group[m]=='W055'))
