"""Check the menu counts, concentration constants and an unequal-mass example."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod


def profile(depth, limit):
    def rank(i):
        a = isqrt(i)
        b = i - a * a
        return (a, b) if b < a else (b - a, a)

    def columns(t):
        pairs = [rank(i) for i in range(t)]
        assert len(set(pairs)) == t
        result = []
        for side in zip(*pairs):
            k = len(set(side))
            assert set(side) == set(range(k))
            result.append(k)
        return result

    h = columns(limit)
    counts = h + sum((columns(x) for x in h), [])
    n = 2**depth
    total = 8 * n * sum(comb(k, 2) for k in counts)
    print("owners", n, "cap", limit, "indices", *counts, "pairs by degree", total)
    return total


def constants():
    f = F(1, 2**128)
    N = 131 * 2**121
    m = F((2**64 + 130) // 131, 2**185)
    assert N < 2**129 and N * m <= 1 + F(1, 2**56) and m <= F(63, 64) * f
    B = 2**20
    a = F(1, 256)
    c = F(65, 64)
    assert (1 + F(1, 2**56)) * F(128, 127) <= c
    assert a * c**15 < F(1, 128)
    assert a * B - F(1, 128) > 4095
    k = 2**11
    cap = k * B * f
    assert 4 * N * m < 6 and k - 6 == 2042
    assert 16 * cap**2 * B * f == 2**86 * f**3
    assert 2 * (f / 64) ** 2 / (2**86 * f**3) == 2**31
    tests = 2**37 * (256 + 128) * comb(25, 2) * 8 * N**2
    assert tests < 2**320
    # Replace the much smaller term by 2^-4095.
    assert 2**31 > 4095
    bound = F(2**320 * (2 * N + 1), 2**4095) + F(2**320 * N, 2**2042)
    assert bound < F(1, 2**1500)
    print("comparison count below 2^", tests.bit_length(), "union below 2^-1500")


def example():
    # Denominators of u,w are 8. Use integer units of 1/64 for D.
    u = (1, 2, 1, 0, 2, 2)
    w = (0, 1, 2, 3, 1, 1)
    weights = (3, 2, 1)
    assert sum(u) == sum(w) == 8
    diagonal = sum(a * b for a, b in zip(u, w, strict=True))
    cap = 2 * max(*u, *w)
    exact = 0
    values = {}
    equal = clipped = 0
    for z in product(range(3), repeat=len(u)):
        left = [sum(a for a, r in zip(u, z, strict=True) if r == b) for b in range(3)]
        right = [sum(a for a, r in zip(w, z, strict=True) if r == b) for b in range(3)]
        d = sum(
            a * b
            for i, a in enumerate(u)
            for j, b in enumerate(w)
            if i != j and z[i] == z[j]
        )
        assert d == sum(a * b for a, b in zip(left, right, strict=True)) - diagonal
        val = (
            sum(min(a, cap) * min(b, cap) for a, b in zip(left, right, strict=True))
            - diagonal
        )
        assert val <= d
        if max(z.count(i) for i in range(3)) <= 2:
            assert val == d
            equal += 1
        clipped += val < d
        values[z] = val
        exact += d * prod(weights[b] for b in z)
    assert equal and clipped
    assert exact == (64 - diagonal) * sum(b * b for b in weights) * sum(weights) ** (
        len(u) - 2
    )
    edits = 0
    for z, v in values.items():
        for i in range(len(u)):
            for b in range(3):
                if z[i] != b:
                    assert abs(values[z[:i] + (b,) + z[i + 1 :]] - v) <= 2 * cap * (
                        u[i] + w[i]
                    )
                    edits += 1
    print(
        "example", len(values), "maps", edits, "directed edits", clipped, "strict caps"
    )


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    constants()
    counts = [profile(d, t) for d, t in enumerate((616, 274, 211), 4)]
    assert counts == [81920, 77824, 119808]
    assert 26 * max(counts) == 3115008
    example()


if __name__ == "__main__":
    main()
