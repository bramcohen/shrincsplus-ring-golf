"""Count reuse by equality of slot arguments, without evaluating any prices."""
from functools import cache
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from InteriorInputCount2752 import rows, ticks

F = ticks.F
P = F.P.P


@cache
def basic(u, q):
    return P.basic(u, q)


@cache
def descriptors(q):
    return tuple(F.tariff(q, c) for c in P.F.coverage(q)[:36])


def offsets(u, q, e, j, tr):
    base = basic(u, q)
    direct = P.allowances(tr)
    v = []
    for s in range(45):
        if not base[s]:
            v.append(0)
            continue
        a = base[s] + (e if s >= 11 else 0)
        if 11 <= s <= 14 and u == 16:
            a += 2
        if 10 <= s-j < 20:
            a += direct[s-j]
        v.append(ceil(a * 2**25) + 2**20 - 1)
    return tuple(v)


def main():
    tariffs = {}
    all_desc = {}
    for q in range(4, 29):
        all_desc[q] = [tariffs.setdefault(x, len(tariffs)) for x in descriptors(q)]
    assert len(tariffs) == 48
    early, tables, raw, complete = set(), {}, set(), set()
    flags = set()
    ordinary = pre = 0
    masks = {}
    for t in range(2, 36):
        for f in range(8):
            masks[t, f] = [not 1 <= lag <= 3 or (f >> (lag-1)) & 1
                           for i in range(max(0,t-19),t)
                           for lag in [t//4-i//4]]
    for u, q, e, j, tr in rows():
        v = offsets(u, q, e, j, tr)
        seq = all_desc[q]
        sel = []
        for t in range(j):
            pre += 1
            early.add((t, v[:t+2]))
            sel.append(int(v[t] != 0) + int(v[t+1] != 0))
        sel.append(0)
        for t in range(j+1, 36):
            ordinary += 1
            key = t, seq[t], v[t:t+10]
            raw.add(key)
            full = key, tuple(sel[-19:])
            for f in range(8):
                masked = tuple(a if keep else 0
                               for a, keep in zip(full[1], masks[t, f], strict=True))
                flags.add((key, masked))
            sel.append(tables.setdefault(full, len(tables)+3))
        complete.add(tuple(sel))
    print('Flag inputs', ordinary*8, 'after masking', len(flags))
    print('Early slots', pre, 'prefixes', len(early))
    print('Ordinary slots', ordinary, 'offset keys', len(raw),
          'with incoming rows', len(tables), 'selection sequences', len(complete))


if __name__ == '__main__':
    main()
