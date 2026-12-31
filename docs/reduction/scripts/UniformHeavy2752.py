"""Audit how much support belongs only to the exceptional heavy cell."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
census = Path(__file__).resolve().parents[1] / 'StepCensus2752.md'


def read(name, digest):
    data = (root / name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return [line.split() for line in data.decode().splitlines()]


rows = read('new', '07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c')
edges = read('edges', '3aacc37dd5712f2ef4ab8221c16061c3607d1845510e8aa195a4a38aef17a2f6')
mapping = read('mapping', 'bd991904c67fbcca1894b86eca7dec0dddae6c7d23941996ab423631cf0dca79')
cuts = read('cuts', '095f2f2861e65ee1691c1627fe6db1e7b5f71e68ae9b2c683d1321d3b38f1f09')
sizes = {r[1]: int(r[6]) for r in rows}
direct = {r[1] for r in rows if r[-1] == '1'}
deps = {n: ds for n, *ds in edges}
guarded = {n: int(z[-1]) for n, *z in cuts}
stage = {}
for line in census.read_text().splitlines():
    v = [s.strip() for s in re.split(r'(?<!\\)\|', line)[1:-1]]
    if len(v) >= 14 and v[-6] == 'proof':
        stage[v[0]] = v[3]
groups = {k: direct.intersection(ms) for k, *ms in mapping if stage[k] == '5'}
cited = set.union(*groups.values())
amount = {n: guarded.get(n, z if n in cited else z * Fraction(341, 467))
          for n, z in sizes.items()}


def closure(seeds):
    todo = list(seeds)
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(deps[n])
    return seen


assert closure(direct) == sizes.keys()
for prefix in ['3', '3.2', '3.2.3']:
    keep = direct - cited
    for k, names in groups.items():
        if k != prefix and not k.startswith(prefix + '.'):
            keep.update(names)
    gone = sizes.keys() - closure(keep)
    total = sum(amount[n] for n in gone)
    print(prefix, len(gone), sum(sizes[n] for n in gone), round(total))

assert (len(gone), round(total)) == (654, 25390847)
clients = {n: closure([n]) for n in sorted(direct - keep)}
buckets = Counter()
for n in gone:
    users = tuple(i.removeprefix('Uniform2752Retained') for i, reach in clients.items() if n in reach)
    assert users
    buckets[users] += amount[n]
for users, subtotal in buckets.most_common():
    print(*users, round(subtotal))
print('remaining gap without ranked cuts', round(41110111 - total))
for new, old in [(390492639, 388974387), (9286386 + 21242, 9278169)]:
    print('change', new - old)
ticks = 5801368 + 390492639 + 9286386 + 21242 + 3 + 236771465 + 1320238
margin = Fraction(71358, 100) - Fraction(109 * 4002, 4379) - Fraction(ticks, 2**20)
assert ticks == 643693341 and margin > 0
print('H221 margin', margin, float(margin))
