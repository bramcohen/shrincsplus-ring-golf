"""Exact opening coefficients for q=4, j=3, k=2, shape 2.

The reply is indexed by (centers, a, b, c, d). Multiply by rolled
suffix prices, the ordered triple multiplicity, load weight and unitCap.
This is a numerical cross-check, not a Lean certificate.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import re

src = Path(__file__).resolve().parents[1] / 'src'
bits = int(re.search(r'def top : Nat := (0x[0-9a-fA-F]+)',
                     (src / 'Alias29Alphabet.lean').read_text())[1], 16)
words = [tuple(bits >> (16*i + 4*t) & 15 for t in range(4)) for i in range(255)]


def path(y):
    return [y >> (4-i) for i in range(5)]


def trace(y, x):
    # Four slots, no wrap of actual sites through depth four.
    out = []
    for i in range(1, 5):
        sib, here = y[i] ^ 1, x[i]
        cover = sum(1 << b for b in (0, 1)
                    if (2*sib+b) % 2049 in ((2*here) % 2049, (2*here+1) % 2049))
        out.append((here == sib, here ^ 1 == sib, cover))
    return tuple(out)


def tests(traces):
    slots = []
    for t, row in enumerate(zip(*traces)):
        immediate = any(z[0] for z in row) or all(
            any(z[2] & b for z in row) for b in (1, 2))
        sends = tuple(i for i, z in enumerate(row) if z[1])
        if t < 3 and not immediate and not sends or t == 3 and immediate:
            return None
        slots.append(None if immediate else sends)
    return tuple(slots)


@cache
def below(w, mask):
    return sum(all(x[t] < w[t] for t in range(4) if mask >> t & 1) for x in words)


@cache
def ranks(slots):
    # Each of the three pass rows can be subtracted as a failed test.
    total = 0
    for take in product(*[(0,) if s is None else (0, 1) for s in slots[:3]]):
        masks = [0]*4
        for t, flag in enumerate(take + (1,)):
            if flag:
                for i in slots[t]:
                    masks[i] |= 1 << t
        for w in words:
            term = (-1)**sum(take)
            for mask in masks:
                term *= below(w, mask)
            total += term
    assert 0 <= total <= 255**5
    return Q(total, 255**5)


def pins(z):
    # s=2 has both far and near at generation one.
    rev = not (z & 1)
    start = 2*(z ^ 1)
    markers = [(start + (1-1024-v if rev else 1024+v)) % 2049 for v in range(3)]
    if 2048 in markers:
        return None
    assert all(m//2 != z for m in markers)
    return [path(m//2) for m in markers]


def groups():
    # Group equal digit tests and equal lane prices before charging.
    costs = Counter()
    paths = [path(z) for z in range(1024)]
    for z, y in enumerate(paths):
        marked = pins(z)
        if marked is None:
            continue
        old = [trace(y, x) for x in marked]
        free = Counter((x == y, trace(y, x)) for x in paths)
        for (hot, v), multiplicity in free.items():
            row = tests(old+[v])
            if row is not None:
                costs[hot, multiplicity, row] += 1
    return costs


def channels(hot, multiplicity):
    # Both stored markers are grade one, mass 1/32. Reuse is
    # 6/1024 times mass, discounted by three at date 16 in lane d.
    # The near marker spends a bit at date 5, leaving idle mass 1/64.
    # Active fees use the peak at cut 4, one history per site and suffix.
    # Divide helper seed counts by 2^46. The unit weight per owner
    # is applied once at the end. Lane indices are 0=center, 5=idle.
    marker = (0, Q(6, 32768), Q(6, 32768), Q(6, 32768), Q(2, 32768), Q(1, 32))
    edge = (0, Q(1, 16), Q(1, 16), Q(1, 16), Q(1, 16), Q(1, 64))
    center = (Q(1, 16), 0, 0, 0, 0, 0)
    ordinary = center if hot else (0, *([Q(1, 16)]*4), Q(multiplicity, 16))
    return center, marker, marker, edge, ordinary


def fold(costs):
    from math import factorial, prod
    result = defaultdict(Q)
    for (hot, multiplicity, slots), reps in costs.items():
        price = ranks(slots) * Q(reps*64*2**5*2, 1024*64**5)
        if not price:
            continue
        rows = channels(hot, multiplicity)
        for lanes in product(*[[i for i, x in enumerate(row) if x] for row in rows]):
            fee = prod(row[i] for row, i in zip(rows, lanes))
            census = tuple(lanes.count(i) for i in range(5))
            result[census] += price * fee * prod(map(factorial, census[1:]))
    return result


def check(data):
    # Independently count the two possible rank conditions by direct
    # comparison of the remaining helper's complete word with the target.
    hot = ((3,), (3,), (3,), (3,))
    cold = ((3,), (3,), None, ())
    assert data == Counter({(True, 1, hot): 1022, (False, 2, cold): 1022})
    assert all(sum(w) == 8 and max(w) <= 7 for w in words)
    wins = sum(x[0] >= w[0] and x[1] >= w[1] for x in words for w in words)
    stays = sum(x[0] >= w[0] and x[1] >= w[1] and x[2] >= w[2] and x[3] < w[3]
                for x in words for w in words)
    assert Q(stays, 255**2) == ranks(hot) == Q(774, 7225)
    assert Q(wins, 255**2) == ranks(cold) == Q(20039, 65025)


if __name__ == '__main__':
    data = groups()
    check(data)
    result = fold(data)
    assert len(result) == 105
    print('rows', sum(data.values()), 'groups', len(data), 'rank tests', ranks.cache_info())
    print('nonzero', len(result))
    for census, v in sorted(result.items()):
        print(*census, v)
