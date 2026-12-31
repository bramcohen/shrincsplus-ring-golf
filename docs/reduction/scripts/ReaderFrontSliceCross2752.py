"""Recheck FrontSlice's constant with the earlier direct short-set evaluator."""
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys

scripts = Path(__file__).resolve().parent
for module in ('Uniform2754WorkerThreeEarlySieve', 'Uniform2754WorkerThreeEarlyWave'):
    path = f'docs/reduction/scripts/{module}.py'
    saved = subprocess.check_output(['git', 'show', f'3ebc95883:{path}'])
    assert (scripts / f'{module}.py').read_bytes() == saved
sys.path.insert(0, str(scripts))
import Uniform2754WorkerThreeEarlySieve as sieve

q, r = 29, 66
caps = (289, 405, 637, 1101, 2029)
falling = [1]
for j in range(q):
    falling.append(falling[-1] * max(0, r-j))

bins = defaultdict(list)
prefix_count = 0
for path, gap in sieve.short_sets():
    if not path or path[0] != 23 or (len(path) == 3 and gap == 0):
        continue
    first_age, last_age, least_age, gaps = sieve.classify(path)
    column = 7*least_age + last_age + 1
    if column != 1:
        continue
    prefix_count += 1
    image = sieve.images(gaps)
    demand = max(sieve.ceildiv(x-cap, 1 << h)
                 for h, (x, cap) in enumerate(zip(image, caps, strict=True), 2))
    demand -= 4*((first_age < 0) + (last_age < 0))
    tail = sieve.small(q, r, len(path), demand, gap, falling)
    value = 0 if tail is None else sieve.levels(2, tail)[0]
    for rest, ages, multiplicity in sieve.delete(path):
        key = rest, ages, multiplicity, column, sieve.fee(first_age, last_age)
        bins[key].append(value)

def code(rest, ages):
    value = 0
    for digit in (*rest, 69, *ages):
        value = 71*value + digit + 1
    return value

total = 0
buckets = defaultdict(int)
for (rest, ages, multiplicity, column, fee), values in bins.items():
    if len(ages) == 2:
        charge = multiplicity * fee * max(values)
        total += charge
        buckets[code(rest, ages) % 2**14] += charge

source = subprocess.check_output([
    'git', 'show',
    '29a5e9dabb3cc6c9f9857998b91ebd13d08d18a6:src/Uniform2752FrontSlice.lean',
], text=True)
expected = int(re.search(r'14 slice =\s+(\d+)', source)[1])
assert total == sum(buckets.values()) == expected
print('prefixes', prefix_count, 'keys', len(bins), 'records', sum(map(len, bins.values())),
      'nonzero buckets', sum(bool(x) for x in buckets.values()))
print('slice value', total)
