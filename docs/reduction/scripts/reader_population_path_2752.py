"""Exact grid and slot checks for ReaderPopulationPath2752."""
from fractions import Fraction
from itertools import product
from collections import Counter


def check_links(h, n):
    # A single exterior carries every link, for all h^2 secret pairs there.
    f = Fraction(1, h)
    exteriors = h**2
    width = h**2
    allowance = width * (6 * n * f**2)
    assert allowance == 6 * n
    assert allowance < width <= exteriors * allowance


def check_orderings():
    f = Fraction(1, 2**128)
    m = Fraction((2**64 + 130) // 131, 2**185)
    factor = 4*m + 3*(5*f + 6*f*f)
    assert factor <= 20*f
    for n in (0, 1, 2, 3115008, 2**127 - 1, 2**127):
        pairs = n * (n - 1) // 2
        assert n*f*f + pairs*f*f*factor <= 6*n*f*f


def check_first_read():
    for width in (2, 3, 5):
        words = range(width)
        tapes = list(product(words, repeat=4))
        for i in range(4):
            swaps = {(t[:i] + (a,) + t[i+1:], t[i]) for t in tapes for a in words}
            assert len(swaps) == width * len(tapes)
        # The later read follows an address chosen at the first read.
        for first_size, last_size in ((1, 2), (2, 1)):
            gates = hits = 0
            for t in tapes:
                if t[0] >= first_size:
                    continue
                address = (t[0] + t[1]) % width
                i = 2 + (t[1] % 2)
                gates += 1
                hits += (t[i] - address) % width < last_size
            assert hits * width == gates * last_size
            assert hits * width**2 == len(tapes) * first_size * last_size


def check_slots():
    assert 26 * 119808 == 3115008
    for markers, middle, slack in product(range(8), range(8), range(4)):
        places = 26 * markers + middle
        star = markers * 3115008 + slack
        assert star + 119808 * middle - 119808 * places == slack
    assert 119808 * (26 * 2**40) == 3115008 * 2**40


def check_issue():
    # Smaller conditional risk with two different projections and one exception.
    grid = list(product(range(5), range(7)))
    projections = [lambda x, y: y, lambda x, y: x]
    present = [lambda y: y % 2 == 0, lambda x: x < 3]
    hits = [lambda x, y: x == 1 and present[0](y),
            lambda x, y: y == 3 and present[1](x)]
    bad = {(4, 6)}
    risk = Fraction(1, 5)
    places = 0
    for proj, witness, hit in zip(projections, present, hits):
        counts = Counter(proj(*z) for z in grid)
        by_class = Counter(proj(*z) for z in grid if hit(*z))
        for key, size in counts.items():
            assert by_class[key] <= size * risk * witness(key)
            places += size * witness(key)
    issues = bad | {z for z in grid if any(hit(*z) for hit in hits)}
    assert len(issues) <= len(bad) + risk * places


if __name__ == "__main__":
    check_links(2**128, 1)
    check_links(2**128, 2**127)
    check_orderings()
    check_first_read()
    check_slots()
    check_issue()
    print("Two link bounds, six ordering checks, six first-read checks, 256 slot cases and two issue projections passed")
