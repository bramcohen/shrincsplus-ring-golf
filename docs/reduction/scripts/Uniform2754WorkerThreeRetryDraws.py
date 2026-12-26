"""Exhaustive example of a prefix with an answer-dependent retained set."""

from fractions import Fraction as Q
from functools import cache
from itertools import product

ALPHABET = range(3)
TABLES = tuple(product(ALPHABET, repeat=3))
TAPES = TABLES
SLOTS = 2


def swap(g, u, b, fs):
    if b == 0 or any(p == b for p, _ in fs):
        return g, u
    return update(g, b, u[b]), update(u, b, g[b])


def update(w, i, b):
    return w[:i] + (b,) + w[i + 1 :]


def step(g, b, fs):
    if b == 0 or any(p == b for p, _ in fs):
        return fs, 1
    if g[b] < b:
        return ((b, g[b]),) + fs, b + 1
    return None, b + 1


def locked_equal(g, h, fs):
    return g[0] == h[0] and all(g[p] == h[p] for p, _ in fs)


def run(g, w):
    fs, amount = (), 1
    for b in w:
        if fs is None or len(fs) == SLOTS:
            break
        fs, cost = step(g, b, fs)
        amount *= 2**cost
    return fs, amount


def prefix(g, old, fs):
    seen, amount = run(g, old)
    return amount if g[0] != 2 and seen == fs else 0


def histories():
    for i in ALPHABET:
        for old in product(ALPHABET, repeat=i):
            reachable = {run(g, old)[0] for g in TABLES}
            for fs in reachable:
                if fs is not None and len(fs) < SLOTS:
                    yield old, fs


def moves():
    weighted = continued = 0
    for old, fs in histories():
        for g in TABLES:
            weight = prefix(g, old, fs)
            for h in TABLES:
                if locked_equal(g, h, fs):
                    assert weight == prefix(h, old, fs)
            for b in ALPHABET:
                nxt, cost = step(g, b, fs)
                for u in TABLES:
                    y, v = swap(g, u, b, fs)
                    assert swap(y, v, b, fs) == (g, u)
                    assert prefix(y, old, fs) == weight
                    full = tuple(
                        g[j] if j == 0 or any(p == j for p, _ in fs) else u[j]
                        for j in ALPHABET
                    )
                    assert step(y, b, fs) == step(full, b, fs)
                    weighted += 1
                    if weight and nxt is not None and locked_equal(g, u, nxt):
                        assert locked_equal(g, u, fs)
                        assert step(u, b, fs) == (nxt, cost)
                        assert prefix(u, old + (b,), nxt) == weight * 2**cost
                        continued += 1
    return weighted, continued


def exchange():
    count = 0
    for i, fs in {(len(old), fs) for old, fs in histories()}:
        for g, w, b, u in product(TABLES, TAPES, ALPHABET, TABLES):
            y, v = swap(g, u, b, fs)
            t, a = update(w, i, b), w[i]
            assert t[:i] == w[:i] and locked_equal(g, y, fs)
            assert swap(y, v, t[i], fs) == (g, u)
            assert (update(t, i, a), t[i]) == (w, b)
            count += 1
    return count


@cache
def fresh(n, fs):
    if fs is None:
        return Q(0), Q(1)
    if n == 0 or len(fs) == SLOTS:
        return Q(1), Q(1)
    failure = moment = 0
    for b, u in product(ALPHABET, TABLES):
        # A used coordinate is skipped, so the step only sees a fresh digit.
        nxt, cost = step(u, b, fs)
        f, v = fresh(n - 1, nxt)
        failure += f
        moment += 2**cost * v
    size = len(ALPHABET) * len(TABLES)
    return failure / size, moment / size


def direct():
    failure = moment = 0
    for g, w in product(TABLES, TAPES):
        fs, amount = run(g, w)
        if g[0] != 2:
            failure += fs is not None
            moment += amount
    size = len(TABLES) * len(TAPES)
    return Q(failure, size), Q(moment, size)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    tested = exchange()
    weighted, continued = moves()
    f, v = direct()
    h, m = fresh(3, ())
    assert (f, v) == (Q(2, 3) * h, Q(2, 3) * m)
    assert (tested, weighted, continued) == (531441, 32805, 1112)
    assert (f, v) == (Q(64, 243), Q(1168, 81))
    print("Exchanges", tested, "draws", weighted, "continuations", continued)
    print("Weighted exhaustion", f, "weighted moment", v)
