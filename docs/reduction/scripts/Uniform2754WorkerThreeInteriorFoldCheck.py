"""Cross-check the reduced interior recurrence and grouped price inequalities."""

import sys
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorFold as F

J, P, W, X = F.J, F.P, F.W, F.X


def amount(row, mon):
    return sum(mon[i] * a for i, a in row)


def check_prices():
    n = lines = 0
    for q in range(4, 29):
        for coverage in sorted(set(X.F.coverage(q)[:36])):
            terms, constant, prescribed = X.expansion(q, coverage)
            n += 1
            cases = (
                (F.U,) * 10,
                (F.UNIT - 1,) * 10,
                tuple(F.U if i % 2 else F.UNIT - 1 for i in range(10)),
                tuple(F.UNIT - 1 if i % 2 else F.U for i in range(10)),
                tuple((q + (i * 13 + coverage) % 39) * F.U for i in range(10)),
            )
            for y in cases:
                donors, price = F.price(q, coverage, y)
                mon = [prod(y[t + 2] for t in key) for key in terms]
                limit = price * F.WEIGHT * F.UNIT**4

                direct = F.WEIGHT * F.UNIT**3
                assert (
                    amount(constant, mon) + (y[0] + y[1]) * direct
                ) * F.COST <= limit
                for i in range(2):
                    assert y[i] * direct * F.COST * F.ALPHA <= limit * donors[i]
                for key, row in prescribed:
                    a = amount(row, mon) * F.COST * F.ALPHA ** len(key)
                    assert a <= limit * prod(donors[t + 2] for t in key)
                lines += 3 + len(prescribed)
    print("Ordinary price forms", n, "inequalities", lines)


def cases():
    for book, support in ((0, 0), (1, 8), (1, 12), (1, 14), (2, 15), (3, 15)):
        yield book, support, -1
        for d in range(4):
            if support >> d & 1:
                yield book, support, d


def check_masks():
    count = 0
    for book, support, force in cases():
        original = W.law(book, support, force)
        k, _ = F.limits(book)
        _, _, after = W.sizes(book)
        compact = F.masks(book, support, force)
        for c in range(k):
            for m in range(F.SMALL if support else 1):
                for h in range(min(c + m + (force >= 0), after) + 1):
                    v, total = compact[c, h, m]
                    exact = original[c][h][m]
                    entries = [(exact >> (W.FIELD * i)) & W.MASK for i in range(16)]
                    assert total == sum(entries)
                    for i, x in enumerate(entries):
                        assert x == (v >> (F.R.FIELD * i)) & F.R.MASK
                        count += 1
        W.law.cache_clear()
    print("Mask fields", count)


def survive(c, m, force, support):
    days = [d for d in range(4) if support >> d & 1]
    out = Counter()
    z = sum(1 << (d + 1) for d in days)
    x = 16 * len(days) - z
    forced = ((0, 1),) if force < 0 else ((0, 16 - (2 << force)), (1, 2 << force))
    for j in range(c + 1):
        for r in range(m + 1):
            w = comb(c, j) * 15 ** (c - j) * comb(m, r) * z**r * x ** (m - r)
            for s, weight in forced:
                out[j + r + s] += weight * w
    assert sum(out.values()) == 16 ** (c + m + (force >= 0)) * len(days) ** m
    return out


def check_tail():
    cuts = set()
    for q in range(4, 29):
        previous = 0
        for e in F.limits_for(q):
            cuts.add((e, previous))
            previous = e
    cuts.update(((33, 33), (33, 0)))
    count = 0
    for book, support, force in cases():
        k, l = F.limits(book)
        _, before, after = W.sizes(book)
        cells = Counter()
        for c in range(min(28, before) + 1):
            for m in range(15 - (force >= 0) if support else 1):
                if c < k and m < F.SMALL:
                    continue
                total = c + m + (force >= 0)
                den = 16**total * (2 * F.B * F.U) ** m * factorial(m)
                den *= F.RATIO ** max(c - k, 0)
                for h, n in survive(c, m, force, support).items():
                    if n and h <= after:
                        v = Fraction(n * F.MASS * F.RATIO ** max(h - l, 0), den)
                        assert v.denominator == 1
                        cells[min(c, k), min(h, l), total - h, m] += v.numerator
        for hi, lo in sorted(cuts):
            regular = Counter()
            for (c, h, exits, m), v in cells.items():
                if exits <= hi:
                    regular[c, h, int(not lo or exits > lo), m] += v
            reduced = Counter()
            for c, h, tag, terms in F.tail(book, support, force, hi, lo):
                for m, n in terms:
                    reduced[c, h, tag, m] += n
            assert regular == reduced
            count += len(regular)
    print("Tail coefficients", count)


def check_paths():
    import Uniform2754WorkerThreeInteriorCheck as original

    examples = (
        (16, 4, 1, False, 2, 1),
        (16, 14, 3, False, 1, 0),
        (32, 13, 4, True, 3, 2),
        (16, 21, 7, True, 2, 1),
        (16, 21, 7, False, 6, 3),
        (64, 24, 23, False, 2, 1),
        (64, 28, 24, True, 12, 6),
        (32, 28, 26, False, 6, 3),
        (16, 28, 27, True, 1, 0),
        (16, 28, 27, False, 28, 12),
    )
    digest = sha256()
    nonzero = 0
    for u, q, j, triple, e, prev in examples:
        rates = P.rates(u, q, e, j, triple, cover_price=F.price)
        high = original.forward(u, q, j, triple, e, e, rates)
        low = original.forward(u, q, j, triple, e, prev, rates) if prev else 0
        forward = high - low
        upper = F.value(u, q, j, triple, e, prev, rates)
        assert 0 <= forward <= upper, (u, q, j, triple, e, prev)
        nonzero += int(forward > 0)
        digest.update(f"{int(forward)} {upper}\n".encode())
    print(
        "Forward comparisons",
        len(examples),
        "positive",
        nonzero,
        "digest",
        digest.hexdigest(),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_prices()
    check_masks()
    check_tail()
    check_paths()
