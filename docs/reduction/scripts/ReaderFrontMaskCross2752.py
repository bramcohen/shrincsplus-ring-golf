"""Compare complete Front menus with masks merged across first-arc chunks."""
from ast import literal_eval
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

revision = '3ebc9588313a461fe839d02c28a575bafeb3e74a'
scripts = Path(__file__).resolve().parent
for module in ('Uniform2754WorkerThreeEarlySieve', 'Uniform2754WorkerThreeEarlyWave'):
    path = f'docs/reduction/scripts/{module}.py'
    pinned = subprocess.check_output(['git', 'show', f'{revision}:{path}'])
    assert (scripts / f'{module}.py').read_bytes() == pinned
sys.path.insert(0, str(scripts))
import Uniform2754WorkerThreeEarlySieve as sieve

q, r = 29, 66
caps = (289, 405, 637, 1101, 2029)
codes = {}
menus = defaultdict(set)
partial_masks = defaultdict(int)
records = 0
for path, gap in sieve.short_sets():
    if len(path) == 3 and gap == 0:
        continue
    first_age, last_age, least_age, gaps = sieve.classify(path)
    demand = max(sieve.ceildiv(x-cap, 1 << h)
                 for h, (x, cap) in enumerate(zip(sieve.images(gaps), caps, strict=True), 2))
    demand -= 4*((first_age < 0) + (last_age < 0))
    term = len(path), gap, demand
    bit = 1 << codes.setdefault(term, len(codes))
    column = 7*least_age + last_age + 1
    fee = sieve.fee(first_age, last_age)
    for rest, ages, multiplicity in sieve.delete(path):
        key = rest, ages, multiplicity, column, fee
        menus[key].add(term)
        partial_masks[path[0], key] |= bit
        records += 1

merged = defaultdict(int)
chunk_counts = Counter()
for (_, key), bits in partial_masks.items():
    merged[key] |= bits
    chunk_counts[key] += 1

decode = tuple(codes)


def unpack(bits):
    while bits:
        lowest = bits & -bits
        yield decode[lowest.bit_length()-1]
        bits -= lowest


assert merged.keys() == menus.keys()
for key, menu in menus.items():
    assert set(unpack(merged[key])) == menu

falling = [1]
for j in range(q):
    falling.append(falling[-1] * max(0, r-j))


@cache
def weight(term, i):
    path_length, gap, demand = term
    tail = sieve.small(q, r, path_length, demand, gap, falling)
    return 0 if tail is None else sieve.levels(i, tail)[2-i]


direct = [0]*3
decoded = [0]*3
partial = [0]*3
for key, menu in menus.items():
    _, ages, multiplicity, column, fee = key
    i = len(ages)
    if i <= 2 and column == 1:
        direct[i] += multiplicity*fee*max(weight(term, i) for term in menu)
        decoded[i] += multiplicity*fee*max(weight(term, i) for term in unpack(merged[key]))
for (_, key), bits in partial_masks.items():
    _, ages, multiplicity, column, fee = key
    i = len(ages)
    if i <= 2 and column == 1:
        partial[i] += multiplicity*fee*max(weight(term, i) for term in unpack(bits))


def rounded(values):
    return sum(sieve.ceildiv(value, 91*26**i) for i, value in enumerate(values))


source = subprocess.check_output([
    'git', 'show', f'{revision}:src/Uniform2752RetainedFrontExtraR66.lean',
], text=True)
literal = dict(literal_eval(re.search(r'(?m)^  \| 1 => (\[.*\])$', source)[1]))[2]
assert direct == decoded
assert all(a <= b for a, b in zip(direct, partial, strict=True))
assert rounded(direct) == literal < rounded(partial)
print('records', records, 'keys', len(menus), 'partial menus', len(partial_masks), 'terms', len(codes),
      'shared keys', sum(count > 1 for count in chunk_counts.values()))
print('coordinate', literal, 'sum of partial maxima would give', rounded(partial))
