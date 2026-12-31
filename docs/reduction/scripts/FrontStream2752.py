"""Replay the 20 retained rates on full-key leaves, preserving all profile repeats."""
import sys
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as s
from RetainedFrontSieve2752 import RS, extra_tab


def stream(q, bits):
    leaves = defaultdict(lambda: defaultdict(list))
    paths = records = 0
    for path, g in s.short_sets():
        if len(path) == 3 and g == 0:
            continue
        paths += 1
        a, z, first, intervals = s.classify(path)
        col = 7 * first + z + 1
        fee = s.fee(a, z)
        img = s.images(intervals)
        eta = (a < 0) + (z < 0)
        triple = (len(path), g, s.mandatory(q, img, eta))
        for rest, ages, mult in s.delete(path):
            code = 0
            for digit in (*rest, 69, *ages):
                code = 71 * code + digit + 1
            leaf = leaves[col, code % (1 << bits)]
            leaf[rest, ages, mult, col, fee].append(triple)
            records += 1
    print('paths records keys leaves', paths, records, sum(map(len, leaves.values())), len(leaves))
    groups = defaultdict(Counter)
    work = peak = width = 0
    for leaf in leaves.values():
        count = sum(map(len, leaf.values()))
        work += count * len(leaf)
        peak = max(peak, count)
        width = max(width, len(leaf))
        for (_, ages, mult, col, fee), menu in leaf.items():
            groups[len(ages), tuple(menu)][col] += mult * fee
    print('max keys, max records, key scans', width, peak, work)
    return tuple(groups.items())


def raw(q, r, rows):
    base = [1]
    for j in range(q):
        base.append(base[-1] * max(0, r-j))

    @cache
    def terms(i, m, g, c):
        tail = s.small(q, r, m, c, g, base)
        return s.levels(i, tail) if tail else ()

    out = [[[0]*21 for _ in range(8)] for _ in range(6)]
    for (i, menu), cols in rows:
        best = [0]*8
        for item in menu:
            for h, x in enumerate(terms(i, *item), i):
                if x > best[h]:
                    best[h] = x
        for col, weight in cols.items():
            for h, x in enumerate(best):
                out[i][h][col] += weight*x
    return out


def main():
    q = 29
    rows = stream(q, 14)
    ref = s.menus(q)
    digest = sha256()
    for r in RS:
        got = raw(q, r, rows)
        assert got == raw(q, r, ref), r
        rounded = extra_tab(r)
        for col in range(21):
            for h in range(8):
                x = sum(s.ceildiv(got[i][h][col], s.FAR*s.NEAR*s.T**i) for i in range(6))
                assert x == rounded.get(col, [0]*8)[h], (r, col, h)
        digest.update(f'{r} {got}\n'.encode())
    print('rates coordinates', len(RS), len(RS)*6*8*21)
    print('sha256', digest.hexdigest())


if __name__ == '__main__':
    main()
