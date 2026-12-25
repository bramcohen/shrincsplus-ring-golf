"""Check which turns a lag-ten marker allows and bound simultaneous entry."""
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import P, bounds, pin, step, upper


def reaches(site, target, steps):
    return (target - (site << steps)) % P < (1 << steps)


def geometry():
    cases = entries = 0
    feasible = [0] * 9
    for lag in range(2, 13):
        for i in range(lag - 1):
            n = lag - i
            for prefix in range(1 << n):
                first_two = prefix >> (n - 2)
                missing = 1 - (first_two >> 1)
                changes = first_two in (1, 2)
                for x in range((1 << i) + 1):
                    cases += 1
                    target = pin(i, x, prefix)
                    hot = 1025
                    cold = 1024 + 2 * missing
                    if lag <= 10:
                        assert not reaches(hot, target, lag - 1)
                    if lag == 10 and reaches(cold, target, 9):
                        assert changes == (i == 8)
                        feasible[i] += 1
                    if changes and reaches(first_two, target, lag - 2):
                        assert (lag, i) == (12, 10)
                        entries += 1
    assert entries == 2048
    assert feasible == [1022, 766, 638, 574, 542, 526, 518, 514, 512]
    print("short pins", cases, "entry cases", entries)
    print("lag-ten cold", *feasible)


def rates():
    for label, lags, expected in (("free", [0], 2048), ("twelve", [12], 1023),
                                  ("later", range(13, 46), 2047)):
        rows = []
        for b in (0, 4, 5, 6):
            for lag in lags:
                factor = Q(upper(lag - 2), upper(lag - 1)) if lag else Q(1, 2)
                for h in range(b, 46 + b - lag):
                    rows.append(bounds(h, b, lag)[1] * factor)
        assert max(rows) == Q(1, expected)
        print(label, len(rows), max(rows))


def example():
    target = pin(8, 0, 1)
    assert target == 1024
    usable = [s for s in range(1024, 2048) if reaches(s, target, 9)]
    assert len(usable) == 256 and 1026 in usable
    assert step(1025, 0) == 1
    prob = Q(1, len(usable) * 1024 * 2)
    assert Q(1, 255 * 2048 * 4) < prob <= Q(1, 255 * 511 * 4)
    print("ordered pair", prob)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the turn checks")
    geometry()
    rates()
    example()
