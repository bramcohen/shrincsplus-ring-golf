"""Price subsequences of the eight sweep endpoints on the original grid."""

from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early

sweep = early.sweep


def row_costs(u, q, weight):
    @cache
    def value(e, p):
        return sweep.valued(u, q, e, p, 1 if e == p else -1)

    dp = {(0, 0): (0, ())}
    for i, e in enumerate(sweep.EXITS, 1):
        for j in range(1, i + 1):
            dp[e, j] = min(
                (v + value(e, e) - (value(e, p) if p else 0), seq + (e,))
                for (p, k), (v, seq) in dp.items() if k == j - 1 and p < e
            )
    sweep.layers.cache_clear()
    for j in range(1, 9):
        v, seq = dp[29, j]
        yield u, q, j, ceil(weight * (sweep.spill(u, q) + v)), *seq


def rows():
    for (u, q), weight in sorted(early.weights().items()):
        if q >= 46:
            yield from row_costs(u, q, weight)


def price(records):
    data = {}
    digest = sha256()
    for u, q, j, t, *seq in records:
        assert len(seq) == j and seq[-1] == 29 and all(a < b for a, b in zip(seq, seq[1:]))
        digest.update((' '.join(map(str, [u, q, j, t, *seq])) + '\n').encode())
        data.setdefault((u, q), {})[j] = (t, seq)
    print('row digest', digest.hexdigest())
    assert digest.hexdigest() == '8a9aac0624520c3779180530d675cb70879845cc5f7a664b12cc1328ce3b93c3'
    assert len(data) == 78 and all(len(v) == 8 for v in data.values())
    dp = {0: (0, ())}
    for row in data.values():
        new = {}
        for k, (t, xs) in dp.items():
            for j, (y, _) in row.items():
                v = t + y, xs + (j,)
                if k + j not in new or v < new[k + j]:
                    new[k + j] = v
        dp = new
    assert dp[624][0] == 5284316
    for n in (624, 565, 515, 435, 345, 319, 287, 265, 239, 221, 206, 194):
        ticks, plan = dp[n]
        seconds = ceil(2 * (2*n - 78) * 9900 / 19000)
        masks = [
            sum(1 << sweep.EXITS.index(e) for e in row[j][1])
            for row, j in zip(data.values(), plan, strict=True)
        ]
        print(n, ticks, seconds, len(set(masks)), bytes(masks).hex())


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    price(rows())
