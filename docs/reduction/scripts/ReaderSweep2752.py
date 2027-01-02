"""Reprice an eight-endpoint sweep with 4 replacing 20."""
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early

grid = (1, 2, 3, 4, 5, 8, 13, 29)
s = early.sweep


def prices(u, q, weight):
    paths = {(0, 0): (0, 0)}
    for i, e in enumerate(grid):
        high = s.valued(u, q, e, e, 1)
        for p in (0,) + grid[:i]:
            add = high - (s.valued(u, q, e, p, -1) if p else 0)
            assert add >= 0
            for n in range(i + 1):
                if (p, n) in paths:
                    v, mask = paths[p, n]
                    offer = v + add, mask | (1 << i)
                    key = e, n + 1
                    paths[key] = min(offer, paths.get(key, offer))
    s.layers.cache_clear()
    for n in range(1, 9):
        v, mask = paths[29, n]
        assert mask.bit_count() == n and mask & 128
        yield n, ceil(weight * (s.spill(u, q) + v)), mask


def optimize():
    digest = sha256()
    best = {0: (0, b'')}
    for (u, q), weight in sorted(early.weights().items()):
        if q < 46:
            continue
        nxt = {}
        for n, ticks, mask in prices(u, q, weight):
            digest.update(f'{u} {q} {n} {ticks} {mask}\n'.encode())
            for k, (v, prefix) in best.items():
                offer = v + ticks, prefix + bytes([mask])
                nxt[k + n] = min(offer, nxt.get(k + n, offer))
        best = nxt
    assert set(best) == set(range(78, 625))
    print(digest.hexdigest())
    assert digest.hexdigest() == 'cdbb3a9041bb9fe12857651157424567b441a0dedd3cee39b01b634fae8bd4f0'
    for n in (624, 435, 345, 287, 265, 221, 194):
        print(n, best[n][0])
    for cap in (5284316, 5335126, 5386398, 5801368):
        n = min(k for k, (t, _) in best.items() if t <= cap)
        t, masks = best[n]
        print(cap, n, t, masks.hex())
        if cap == 5335126:
            replay(masks, n, t)


def replay(masks, n, ticks):
    original = s.EXITS
    totals = {16: 0, 32: 0, 64: 0}
    rows = sorted((x, w) for x, w in early.weights().items() if x[1] >= 46)
    assert len(masks) == 78 and sum(m.bit_count() for m in masks) == n
    try:
        for ((u, q), w), mask in zip(rows, masks, strict=True):
            s.EXITS = tuple(v for i, v in enumerate(grid) if mask >> i & 1)
            totals[u] += ceil(w * s.bound(u, q, False))
    finally:
        s.EXITS = original
    assert sum(totals.values()) == ticks
    print(sha256(masks).hexdigest(), totals)


if __name__ == '__main__':
    optimize()
