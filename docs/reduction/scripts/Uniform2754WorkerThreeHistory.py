"""Exact integer checks for the off-center history bounds and four-day alias rule."""
from fractions import Fraction as Q
from itertools import product

P = 2049


def step(x, b):
    return (2 * x + b) % P


def distance(x):
    return min(x % P, -x % P)


def upper(i):
    return ((1 << i) + P - 1) // P


def lower(i):
    return (1 << i) // P


def bounds(h, b, lag):
    """Last observation if b=0, otherwise b start bits. A lag of 0 means no pin."""
    first = 11 if b else 10
    if h + 1 < first:
        return Q(0), Q(0)
    if lag:
        good = lower(h + lag) - (upper(h + lag - b) if b else 0)
        good -= sum(2 * upper(i) * upper(h + lag - i) for i in range(first, h))
        send = upper(h) * upper(lag) if h >= first else 0
        child = upper(h + 1) * upper(lag - 1)
    else:
        good = 2**h - (2**(h - b) if b else 0)
        good -= sum(2 * upper(i) * 2**(h - i) for i in range(first, h))
        send = upper(h) if h >= first else 0
        child = Q(upper(h + 1), 2)
    assert good > 0
    return Q(send, good), Q(child, good)


def sweep():
    for label, lags, expected in (
        ("ten", [10], (Q(1, 511), Q(1, 255))),
        ("later", range(11, 46), (Q(1, 1023), Q(1, 511))),
        ("free", [0], (Q(1, 1024), Q(1, 1024))),
    ):
        rows = [bounds(h, b, lag) for b in (0, 4, 5, 6)
                for lag in lags for h in range(b, 46 + b - lag)]
        maxima = tuple(map(max, zip(*rows)))
        assert maxima == expected
        print(label, len(rows), *maxima)


def pin(i, x, prefix):
    """The target starts at 0 at t. Prefix includes its turn at j."""
    origin = (prefix ^ 1) << i
    return (origin + (1024 + x if prefix & 1 else (1 << i) - 1 - 1024 - x)) % P


def boundary():
    cases = 0
    for i in range(9):
        for prefix in range(1 << (10 - i)):
            missing = 1 - (prefix >> (9 - i))
            for x in range(1 + (1 << i)):
                site = pin(i, x, prefix)
                assert site >= 1024
                assert (site - 512 * missing) % P >= 512
                turns = (site - 1024 * (1024 + missing)) % P
                if turns < 1024:
                    assert step(1024 + missing, 1 - (turns >> 9)) == missing
                # The child with beta != missing cannot use this marker.
                assert (site - 512 * (missing + 1024 + (1 - missing))) % P >= 512
                cases += 1
    print("lag-ten geometries", cases)


def aliases():
    # Coordinates are relative to the continuing target.
    for m, beta in product(range(2), repeat=2):
        sibling = 2 * m - 1
        z = (sibling + 1024 + beta) % P
        parents = {v for v in range(P) if step(sibling, beta) in (step(v, 0), step(v, 1))}
        assert parents == {sibling % P, z}
        assert distance(z) == (1023 if m == beta else 1024)
        for nxt in (0, 1):
            after = {(step(z, turn) - (1 - nxt)) % P for turn in (0, 1)}
            assert all(distance(a) <= 4 for a in after)
            assert ((2 * nxt - 1) % P in after) == (m != beta and nxt == m)
            assert (0 in after) == (m != beta and nxt != m)
            for _ in range(3):
                assert all(distance(a) < 1023 for a in after)
                after = {(step(a, bit) - target) % P for a in after
                         for bit, target in product(range(2), repeat=2)}
    print("four-day alias separation checked")


def fiber(end, site, departure):
    lo = 1 << (end - departure - 1)
    return range(lo + (site - lo) % P, 2 * lo, P)


def events(word, end, d):
    z = word >> (end - d)
    bit = (word >> (end - d - 1)) & 1
    return z % P == 0, step(z, bit) == 1, step(z, 1 - bit) == 1


def check_log(words, end, departure):
    # All-zero target. Check more than sameLog by testing visit and send separately.
    for z in words:
        assert events(z, end, departure) == (True, True, False)
        assert all(not any(events(z, end, d)) for d in range(departure + 1, 13))


def examples():
    for departure, size, sender, child in ((1, 511, [1050115], [1574659]), (2, 256, [], [525571])):
        words = fiber(22, pin(1, 1, 0), departure)
        assert len(words) == size
        for z in words:
            assert events(z, 22, departure) == (True, True, False)
            assert all(not any(events(z, 22, d)) for d in range(departure + 1, 12))
            assert not any(events(z, 22, 12)[:2])
        assert [z for z in words if events(z, 22, 12)[2]] == sender
        assert [z for z in words if (z >> 9) % P == 1026] == child
        print("departure", departure, size, sender, child)

    for x in range(3):
        words = fiber(23, pin(1, x, 0), 2)
        assert len(words) == 511
        check_log(words, 23, 2)
        hot = [z for z in words if (z >> 10) % P == 1025]
        assert hot == [1050116 - x]
        assert not any((z >> 10) % P == 1026 for z in words)
        assert [z for z in words if events(z, 23, 13)[2]] == hot
    free = range(1024, 2048)
    check_log(free, 13, 2)
    assert [z for z in free if z % P == 1026] == [1026]
    marked = 1 - Q(510, 511)**3
    joint = marked / len(free)
    assert joint > marked * joint
    print("adjacent", joint, "given a marked hit", joint / marked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the history checks")
    sweep()
    boundary()
    aliases()
    examples()
