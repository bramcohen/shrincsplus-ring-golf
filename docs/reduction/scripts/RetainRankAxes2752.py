"""Compare four one-axis reductions with the literal signed projection."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixRank import X, profile, raw


def direct(points, d):
    return sum((1 if (a ^ d).bit_count() % 2 == 0 else -1) * z
               for a, z in points if a & d == d)


def split(points):
    rows = [0] * 16
    for a, z in points:
        rows[a] += z
    for bit in (8, 4, 2, 1):
        for j in range(16):
            if not j & bit:
                rows[j] -= rows[j | bit]
    return rows


def check(kind):
    _, data = raw(kind)
    # First- and middle-block configurations, including empty center powers.
    def at_one(z):
        return z % X + z // X

    book = 1 if kind < 4 else 2
    n = 7 if book == 1 else 9

    def possible(w):
        for x in w:
            if x == n:
                return True
            if x == 0:
                return False
        return False

    rows = profile(book)
    assert all(possible(w) or not (x or y) for _, _, w, x, y in rows)
    count = sum(possible(w) for w in product(range(n + 1), repeat=4))
    assert count == sum((n - 1)**j * (n + 1)**(3 - j) for j in range(4))
    included = [possible(w) for _, _, w, _, _ in rows]
    assert [(m, r) for m, r, *_ in rows] == [(m, r) for m, r, *_ in data]
    for k, e, l, ver in product((0, 1, 9, 23), range(6), range(6), range(2)):
        if e + l > 5:
            continue
        points = [(mask, mass * at_one(c)**k * at_one(v[ver][0])**e * at_one(v[ver][1])**l)
                  for mask, mass, c, v in data]
        assert split(points) == [direct(points, d) for d in range(16)]
        if k:
            assert split(points) == split(t for t, keep in zip(points, included, strict=True) if keep)
    print("box", count, "positive masses", sum(possible(w) for _, _, w, _, _ in rows))
    print(kind, len(data), sum(2**mask.bit_count() for mask, *_ in data),
          sum(c != 0 for _, _, c, _ in data), flush=True)


if __name__ == "__main__":
    for a in (1, 2, 3, 4):
        check(a)
