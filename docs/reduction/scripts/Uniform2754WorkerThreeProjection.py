"""Exact finite checks for WorkerThreeProjection.md.

All examples are abstract finite laws or tagged logs.  No program, oracle
instance, numerical row file or floating-point approximation is used.
"""

from fractions import Fraction as F
from itertools import product


def measures(units):
    """Check all event subsets and totals against an integral packing."""
    count = 0
    values = range(units + 1)
    for raw in product(values, repeat=3):
        if sum(raw) > units:
            continue
        rho = tuple(F(x, units) for x in raw)
        for mask in product((False, True), repeat=len(raw)):
            cap = tuple(x if ok else 0 for x, ok in zip(raw, mask, strict=True))
            awards = sum(cap)
            feasible = {sum(v) for v in product(*(range(x + 1) for x in cap))}
            for wins in values:
                count += 1
                left, right = F(wins, units), F(awards, units)
                m = min(left, right)
                sample = [F(0)] * len(raw)
                if m:
                    sample = [
                        m / left * p * ok / right
                        for p, ok in zip(rho, mask, strict=True)
                    ]
                drop = 1 - sum(sample)
                assert 0 <= drop <= 1
                for q, p, ok in zip(sample, rho, mask, strict=True):
                    assert 0 <= left * q <= p
                    assert not q or ok
                optimum = max(i for i in feasible if i <= wins)
                assert left * drop == F(wins - optimum, units)
    return count


def slices(limit):
    """At each table compare the proposed image with its physical capacity."""
    count = 0
    for n in range(1, limit + 1):
        for size in range(1, n + 1):
            for h in product((F(0), F(1, 3), F(1, 2), F(1)), repeat=size):
                count += 1
                mass = sum(h) / size
                admitted = sum(min(x / size, F(1, n)) for x in h)
                overflow = sum(max(F(0), x - F(size, n)) for x in h) / size
                assert mass - admitted == overflow
                assert (overflow == 0) == all(x * n <= size for x in h)
                if all(x == 1 for x in h):
                    assert overflow == 1 - F(size, n)
    return count


def diagonal():
    left = {(i, j): F(i == j, 2) for i in range(2) for j in range(2)}
    right = {key: F(1, 4) for key in left}
    for coord, bit in product(range(2), repeat=2):
        for law in (left, right):
            assert sum(v for k, v in law.items() if k[coord] == bit) == F(1, 2)
    same = {ij for ij in left if ij[0] == ij[1]}
    assert sum(left[k] for k in same) == 1
    assert sum(right[k] for k in same) == F(1, 2)
    # A test on both labels detects what the coordinate tests cannot.
    return sum(max(F(0), left[k] - right[k]) for k in left)


def witnesses(length):
    """Two-symbol paths with arbitrary eligibility sets tested by singleton.

    Types A and S fix exterior answers. R is recognized. V assigns a
    previously unused position of the final table. F is free. The honest
    answer is zero by relabelling at each step. An auxiliary earlier table
    may differ only on V slots. Its contents cannot change the path.
    Return the actual sets of violating logs, avoiding an average over them.
    """
    count = 0
    words = tuple(product(range(2), repeat=length))
    raw = (0,) * length
    for kinds in product("ASRVF", repeat=length):
        assigned = [i for i, t in enumerate(kinds) if t == "V"]
        fixed = [i for i, t in enumerate(kinds) if t in "AS"]
        for values in product(range(2), repeat=len(fixed)):
            ext = dict(zip(fixed, values, strict=True))
            mismatches = set()
            matches = set()
            for tape in words:
                if any(tape[i] for i in assigned):
                    continue
                out = ()
                outside = True
                for i, kind in enumerate(kinds):
                    if i in ext:
                        reply = ext[i]
                        if out == raw[:i] and reply:
                            outside = False
                    elif kind == "R":
                        reply = 0
                    else:
                        reply = tape[i]
                    out += (reply,)
                if not outside:
                    mismatches.add(out)
                if out == raw:
                    matches.add(out)
            # Direct first-disagreement test, independent of tape enumeration.
            j = next((i for i in fixed if ext[i]), None)
            for recognized in (False, True):
                actual = mismatches | (matches if recognized else set())
                if j is None:
                    expected = {raw} if recognized else set()
                else:
                    choices = [
                        (0, 1) if kinds[i] == "F" else (ext.get(i, 0),)
                        for i in range(j + 1, length)
                    ]
                    expected = {raw[:j] + (1,) + tail for tail in product(*choices)}
                assert actual == expected
                count += 1
    return count


def budget():
    step, atom = F(1, 2**272), F(1, 2**256)
    used, ceiling = (17 * atom + i * step for i in (1, 4))
    assert ceiling - used == 3 * step
    assert (used / step).denominator == (ceiling / step).denominator == 1
    unit = F(1, 2**132)
    fixed = [2 * F(1, 2**127) / unit - i for i in (2, 1)]
    return (used / step, ceiling / step, *fixed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    print("first difference and recognition", sum(witnesses(n) for n in range(5)))
    print("auxiliary laws", measures(8))
    print("table slices", slices(6))
    print("diagonal deletion", diagonal())
    print("variable used, cap, fixed margins", *budget())
