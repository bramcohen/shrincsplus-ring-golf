"""Count terminal tariff keys before low-degree pruning at load six."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import walk, streams, digits, refined
from Uniform2754WorkerThreeWalkFees import selected, hot
from Uniform2754WorkerThreeMenuRows import front


def keys(u):
    states = list(walk(u))[-1][-1]
    direct = list(streams(u, 6))[6]
    return {key for key, _ in states} | {(*key, 2) for key in direct}


def panels(states):
    for k, x, y, z, tx, ty, tz, off in states:
        n = 6-k-x
        word = refined(16, 7, n, y, z, ty, tz, 6)
        for e, late, _ in digits(word, n, 6, 96):
            yield k, e, late, off, x, tx


def selections(rows):
    for k, e, late, off, x, tx in rows:
        for r, d, m, s in selected(k, e, late, off):
            yield r, d, m, k+e+late, s, x, tx


def fees(rows):
    for r, d, m, k, s, x, tx in rows:
        n = 6-k-x
        for t, h, quiet in hot(x, tx):
            for u in range(n+1):
                for late in range(n-u+1):
                    yield d, m, r, 6-k, s, u+t, t if quiet else max(0, t-1), k+x+u-h, late+h


if __name__ == "__main__":
    states = keys(16) | keys(32) | keys(64)
    rows = set(panels(states))
    groups = set(selections(rows))
    charges = set(fees(groups))
    counts = Counter(key[-1] for key in charges)
    print(len(states), len(rows), len(groups), len(charges), sorted(counts.items()))
    assert (len(states), len(rows), len(groups), len(charges)) == (5001, 1170, 4797, 15851)
    assert [counts[d] for d in range(7)] == [8627, 4373, 1911, 705, 200, 34, 1]
    starts = {key[:4] for key in charges if key[-1] < 2}
    assert len(starts) == 183
    assert all(key[:4] in starts for key in charges)
    for big in (False, True):
        degrees = {}
        for d, m, r, b in sorted(starts):
            assert 2*r <= 6-b
            rows = front(6, d, 6-b, r, m, big)
            degrees[d, m, r, b] = min(n for n, _, _ in rows)
        assert Counter(degrees.values()) == {2: 52, 3: 75, 4: 46, 5: 10}
        retained = sum(key[-1] >= degrees[key[:4]] for key in charges)
        print("big", big, "retained", retained)
