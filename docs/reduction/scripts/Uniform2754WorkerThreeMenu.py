"""Check the menu hypotheses for the load-six ceiling."""
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, factorial, perm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import policy_bytes
from Uniform2754WorkerThreeMenuRank import rank, Q
from Uniform2754WorkerThreeMenuRows import first, front, rear
from Uniform2754WorkerThreeMoments import DEN, terminal
from Uniform2754WorkerThreeSixEntry import ceilings, G

q = 6


def divisor(load):
    return Q * (1 << 42) ** (2 * load) * DEN * 2048 ** (4 * load)


SCALE = divisor(q)


@cache
def table(load):
    return terminal(max(load, 4))


@cache
def sleep(load, c, length, a, j):
    if length == 0:
        if c >= 6:
            return DEN * (j == 0)
        assert c + j <= load
        return table(load)[c, j]
    next_a = max(a - 1, 0)
    return 2048 * sleep(load, c, length - 1, next_a, j) + (8 if a else 1) * sleep(
        load, c, length - 1, next_a, j + 1
    )


@cache
def lane(n, b, c, quiet):
    result = Counter({(0, 0): 1})
    for x in [2] * (n - b - c) + [4] * b + [8] * c:
        row = Counter(result)
        for (i, j), v in result.items():
            if not quiet or x != 8:
                row[i + 1, j] += x * v
            row[i, j + 1] += x * v
        result = row
    assert sum(result.values()) <= 17**n < 1 << 128
    return result


@cache
def cold(n):
    w = Counter()
    for a, b in product(range(3), repeat=2):
        if a + b <= n:
            w |= lane(n, a, b, False)
    return w


@cache
def hot(n, quiet):
    w = Counter()
    for a, b in product(range(2), repeat=2):
        if a + b <= n:
            v = lane(n, a, b, True)
            full = lane(n, a, b, False)
            assert v <= full
            w |= v if quiet else full - v
    return w


def lefts(r, f):
    for d in range(4):
        for m in range(16):
            if min(2, m.bit_count()) == f and m >> d & 1 and (r or m % (1 << d) == 0):
                yield d, m


@cache
def fronts(r, f, k):
    result = Counter()
    for d, m in lefts(r, f):
        result |= front(q, d, k, r, m, False)
    return result


@cache
def rears(r, g, limit):
    result = Counter()
    for v in range(16):
        if v.bit_count() == g:
            result |= rear(q, v, limit, 4 if r else 2)
    return result


@cache
def quote(r, f, k, g, limit):
    return sparse(q, k, fronts(r, f, k), rears(r, g, limit), 2)


def sparse(q, k, left, right, minimum, high=False):
    """Group either the short region or both high regions."""
    values = Counter()
    eligible = [
        (e, a, j, y) for (e, a, j), y in right.items() if a <= k and e - a <= q - k
    ]
    for (n, fresh, h), x in left.items():
        assert fresh == 0 and minimum <= n <= q
        if n > q - k:
            continue
        for e, a, j, y in eligible:
            if (n > 12 or e > 12) != high:
                continue
            for b in range(max(0, n + e - a - (q - k)), min(h, e - a) + 1):
                D = n + e - a - b
                flags = h - b + j
                assert D <= q - k and flags <= q
                assert D >= minimum and flags <= D + a
                values[D, a, flags] += x * y * comb(h, b) * perm(e - a, b) << (
                    42 * (2 * q - n - e)
                )
    by_degree = defaultdict(list)
    for (D, a, j), value in values.items():
        by_degree[D].append((a, j, value))
    return by_degree


@cache
def rank_by_size(s, p, t):
    out = Counter()
    for (v, j), x in rank(s, p, t).items():
        out[v.bit_count(), j] += x
    return out


@cache
def dot(r, f, k, s, p, recent, D, g, j):
    return dot_product(q, k - s, recent, D, j, quote(r, f, k, g, s + p)[D])


def dot_product(q, extra, recent, D, j, rows):
    ans = 0
    for a, y, x in rows:
        if a > extra:
            continue
        early = max(0, recent - j - a)
        length = q - j - D - a
        assert early <= length
        assert j + y + length <= q
        ans += x * perm(extra, a) * sleep(q, j, length, early, y)
    return (ans * factorial(D)) << (11 * (3 * q + j))


@cache
def tariff(r, f, k, s, p, y, recent, D):
    acc = sum(
        fee * dot(r, f, k, s, p, recent, D, g, j)
        for (g, j), fee in rank_by_size(s, p, y).items()
    )
    return (acc * G + SCALE - 1) // SCALE


def total(r, f, k, s, A):
    b = q - k
    cost = 0
    for (u, l), unit in cold(b - A).items():
        for quiet in (False, True):
            for (t, h), unit2 in hot(A, quiet).items():
                p = u + t
                D = l + h
                if D < 2:
                    continue
                assert D + p <= b
                cost += (
                    unit
                    * unit2
                    * tariff(
                        r,
                        f,
                        k,
                        s,
                        p,
                        t if quiet else max(0, t - 1),
                        k + p + A - t - h,
                        D,
                    )
                )
    return cost


def check_front():
    cases = 0
    for d, big, k in product(range(4), range(2), range(q + 1)):
        for mu in range(k + 1):
            row = first(q, d, k, mu, big)
            assert all(n >= 2 and fresh == 0 for n, fresh, h in row)
            cases += 1
    assert cases == 224
    print("first rows", cases)


def check_ceiling():
    costs = ceilings()
    expected = {
        (r, f, k, s)
        for r in range(3)
        for f in (1, 2)
        for k in range(2 * r, q - 1)
        for s in range(k - r + 1)
    }
    assert len(expected) == 54 and expected == costs.keys()
    cases = []
    digest = sha256()
    for key in sorted(expected):
        r, f, k, s = key
        ceiling = costs[key]
        for x in range(q - k + 1):
            price = total(r, f, k, s, x)
            assert 0 <= price <= ceiling and ceiling > 0, (key, x, price, ceiling)
            cases.append((Fraction(price, ceiling), (*key, x)))
            digest.update(f"{r} {f} {k} {s} {x} {price} {ceiling}\n".encode("ascii"))
    positive = sum(ratio > 0 for ratio, _ in cases)
    assert len(cases) == 216 and positive == 198
    ratio, where = max(cases)
    assert ratio <= Fraction(999998, 10**6)
    print("entries", len(costs), "cases", len(cases), "positive", positive)
    print("largest ratio", where, ratio)
    print("prices", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    guide = policy_bytes(q)
    print("actions", *[guide.count(i) for i in range(3)])
    digest = sha256(guide).hexdigest()
    assert digest == "91cdd4178a7d479b3e23f82e001cf4a7427d63ba2a8b875510c070f4d041d232"
    print("policy", digest)
    check_front()
    table(q)
    check_ceiling()
