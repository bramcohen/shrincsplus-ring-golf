"""Exact small checks for ReaderTwoBases2752. Run with python3 -I -B."""
from collections import Counter
from fractions import Fraction
from itertools import product

# The first bit is overwritten at installation. The second is exchanged
# with the spare bit. The third is retained. Four and twelve completions
# at the two exteriors give each exterior total probability one half.
def draw(change, weight):
    src, pre, final, physical = (Counter() for _ in range(4))
    for i, n in enumerate((1, 3)):
        for u, v, k, d in product(range(2), range(2), range(n), range(2)):
            w = weight(n)
            src[(u, v, i)] += w
            b = v ^ change[i][k]
            physical[(0, b, i)] += w
            pre[(1, b, i)] += w
            final[(1, d, i)] += w
    return src, pre, final, physical


def install(src):
    out = Counter()
    for (_, v, i), w in src.items():
        out[(1, v, i)] += w
    return out


def main():
    count = 0
    for flips in product(range(2), repeat=4):
        change = flips[:1], flips[1:]
        src, pre, final, physical = draw(change, lambda n: Fraction(1, 16*n))
        assert set(src.values()) == {Fraction(1, 8)} and len(src) == 8
        assert physical != src
        assert install(src) == pre == install(physical) == final
        assert sum(final.values()) == 1
        # Uniformly flattening the exterior and its dependent fibre is wrong.
        assert draw(change, lambda n: Fraction(1, 32))[2] != final
        count += 1
    print(count, "relabelings passed, including the unequal-fibre check")


if __name__ == "__main__":
    main()
