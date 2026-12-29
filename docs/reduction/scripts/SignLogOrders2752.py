"""Check alternating order and two-prefix arithmetic on finite examples."""
from itertools import product
from math import comb


def pairs(m, test):
    for j in range(m):
        for b in range(j):
            if test(j, b):
                yield j, b
        for a in range(j + 1):
            if test(a, j):
                yield a, j


def repeats(counts):
    return sum((2 << d) * mult * comb(n, 2)
               for d, (n, mult) in enumerate(counts))


def main():
    for mask in product((False, True), repeat=9):
        def test(a, b):
            return mask[3 * a + b]

        full = list(pairs(3, test))
        assert len(full) == len(set(full)) == sum(mask)
        for m in range(4):
            part = list(pairs(m, test))
            assert full[:len(part)] == part
            for o in range(len(part) + 1):
                for n in range(o, 10):
                    assert full[:n][:o] == part[:o]
    assert list(pairs(3, lambda a, b: a == b < 2)) == [(0, 0), (1, 1)]
    for tail, half in (([616], 25), ([162, 274], 17), ([162, 77, 211], 15)):
        rows = [(n, 1) for n in [12250, 2640, 1250] + tail]
        assert repeats(rows + [(half, 8), (5, 8)]) < 2**30
    for widths in ((11800, 2540, 1214, 448, 293, 129, 74, 64, 8),
                   (10988, 2482, 1237, 458, 293, 135, 105, 64, 8)):
        assert repeats([(n, 1) for n in widths]) < 2**30
    ht1 = repeats([(n, 1) for n in (9270, 2283, 1185, 627, 344, 140, 81)])
    ht1 += 240 * comb(69, 2) + 496 * comb(9, 2) + 992 * comb(3, 2)
    assert ht1 == 108604602
    print("512 match matrices checked, repeat budgets below 2^30")


if __name__ == "__main__":
    main()
