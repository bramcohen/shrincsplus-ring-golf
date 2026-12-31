"""Search eight optional cuts with a mandatory terminal bracket."""
from fractions import Fraction
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early

s = early.sweep
cuts = (1, 2, 3, 4, 5, 6, 8, 13)


def row(u, q, w):
    best = {(0, 0): (Fraction(0), 0)}
    for bit, e in enumerate((*cuts, 29)):
        upper = s.valued(u, q, e, e, 1)
        for p in (0, *cuts[:bit]):
            step = upper - (s.valued(u, q, e, p, -1) if p else 0)
            assert step >= 0
            for k in range(bit + 1):
                if (p, k) not in best:
                    continue
                value, mask = best[p, k]
                offer = (value + step, mask + ((1 << bit) if e != 29 else 0))
                key = (e, k + 1)
                best[key] = min(offer, best.get(key, offer))
    s.layers.cache_clear()
    for k in range(1, 10):
        cost, mask = best[29, k]
        assert mask.bit_count() + 1 == k
        yield k, ceil(w * (s.spill(u, q) + cost)), mask


def main():
    assert s.EXITS[-1] == 29
    paths = {0: (0, b'')}
    digest = sha256()
    for (u, q), w in sorted(early.weights().items()):
        if q < 46:
            continue
        nxt = {}
        for j, price, mask in row(u, q, w):
            digest.update(f'{u} {q} {j} {price} {mask}\n'.encode())
            for n, (ticks, data) in paths.items():
                plan = (ticks + price, data + bytes([mask]))
                nxt[n + j] = min(plan, nxt.get(n + j, plan))
        paths = nxt
    print(digest.hexdigest())
    for cap in (5284316 - 3, 5335126, 5335126 - 3):
        n = min(k for k in paths if paths[k][0] <= cap)
        t, data = paths[n]
        assert len(data) == 78 and sum(b.bit_count() + 1 for b in data) == n
        seconds = -(-(2 * (2*n - 78) * 9900) // 19000)
        print(cap, n, t, seconds, data.hex(), flush=True)
    for n in (239, 244, 287):
        print(n, paths[n][0])




def replay(data):
    """Re-evaluate a supplied byte vector without the optimizer."""
    rows = sorted((k, w) for k, w in early.weights().items() if k[1] >= 46)
    by_width = {16: 0, 32: 0, 64: 0}
    old = s.EXITS
    try:
        for ((u, q), w), mask in zip(rows, data, strict=True):
            s.EXITS = tuple(e for i, e in enumerate(cuts) if mask >> i & 1) + (29,)
            by_width[u] += ceil(w * s.bound(u, q, False))
    finally:
        s.EXITS = old
    return by_width


if __name__ == '__main__':
    if len(sys.argv) == 1:
        main()
    else:
        for raw in sys.argv[1:]:
            data = bytes.fromhex(raw)
            parts = replay(data)
            print(78 + sum(x.bit_count() for x in data), parts, sum(parts.values()), flush=True)
