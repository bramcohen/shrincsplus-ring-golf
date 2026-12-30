"""Exact examples for ReaderInputLaws2752. Run with python3 -I -B."""
from collections import Counter
from fractions import Fraction
from itertools import product


def projection_rates():
    for modulus in (131, 135):
        maximum = (2**64 + modulus - 1) // modulus
        rate = Fraction(maximum, 2**185)
        assert rate <= Fraction(1, modulus * 2**121) + Fraction(1, 2**185)
        assert maximum * 2**64 * 128 == 2**256 * rate
    assert 2**128 == Fraction(2**256, 2**128)


def middle(labels, raw):
    counts = Counter(x % labels for x in range(raw))
    m = Fraction(max(counts.values()), raw)
    excluded = (set(), {0}, {1, 2})
    for left, right in product(excluded, repeat=2):
        allowed = [set(counts) - block for block in (left, right)]
        hist = Counter()
        for x, y in product(range(raw), repeat=2):
            a, b = x % labels, y % labels
            if a in allowed[0] and b in allowed[1]:
                hist[a, b] += 1
        total = sum(hist.values())
        for j, side in enumerate(allowed):
            denom = sum(counts[t] for t in side)
            for u in side:
                hits = sum(n for pair, n in hist.items() if pair[j] == u)
                assert Fraction(hits, total) == Fraction(counts[u], denom)
                assert Fraction(hits, total) <= m / (1 - 2 * m)
        for a, b in product(*allowed):
            assert hist[a, b] == counts[a] * counts[b]


def field(size):
    # Affine maps as a small example of one fixed and one fresh evaluation.
    for old in range(size):
        group = [(a, b) for a, b in product(range(size), repeat=2)
                 if (a + b) % size == old]
        values = Counter((2*a + b) % size for a, b in group)
        assert all(values[y] == 1 for y in range(size))
        for a, b in group:
            x = (2*a + b) % size
            for y in range(size):
                c, d = (a + y - x) % size, (b + x - y) % size
                assert (c, d) in group and (2*c + d) % size == y
                assert ((c + x - y) % size, (d + y - x) % size) == (a, b)


if __name__ == "__main__":
    projection_rates()
    for n in (5, 7, 11):
        field(n)
        for width in range(2*n, 3*n):
            middle(n, width)
    print("Projection rates, 207 exclusion pairs and 23 evaluation groups passed")
