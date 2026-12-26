"""Exact setup, width allowances and cutoff budgets for the charged loop."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetryNumbers as R


def setup():
    tree, final = 395260, 3
    assert (tree + final) + 1 + R.ROOM == R.B
    assert 4 + R.ROOM == R.B - tree == 3349736
    print("Good setup over tree", final + 1, "bad total over tree", R.B - tree)


def damage():
    copies = Q(197 * 64 * 2**46 * 255**15 * 16773, 2**256)
    accept = 512**2 * 29 * 4992 * 2160 * copies
    reuse = 512 * 828 * copies
    share = Q(313625551, 171798691840000)
    intercept = (Q(1320465, 10**11) - accept) * share
    slope = Q(683, 10**16) - reuse
    assert intercept * 10**21 // 1 == 4578
    assert slope * 10**21 // 1 == 9410
    for j in range(26):
        reserve = Q(4578 + j * 9410, 10**21)
        official = Q(1320465, 10**11) * share + j * Q(683, 10**16)
        assert accept * share + j * reuse + reserve <= official
    print("Reserve in 10^-21 units", 4578, "+", 9410, "per failure")


def widths():
    z = Q(R.bracket()[0], R.D)
    rows = R.rates()
    for f, c in rows:
        assert 0 < c < f and f <= (f - c) * z
    # The smallest class can have no issues. The one-block comparison
    # works globally even in this case.
    for f, c in set(rows):
        selected, issues = (c, f - c), (0, f - c)
        assert selected[0] > z * issues[0]
        assert sum(selected) <= z * sum(issues)
    extras = 570411 + 917683 + 570411 + 2976 + 4096
    assert extras == 2065577
    shared = extras + 236675
    assert shared == 2302252
    for u, price, budget in [
        (16, 55834, 662918),
        (32, 58922, 659830),
        (64, 71338, 647414),
    ]:
        assert price + shared + budget + 1 == R.ISSUE
        print("Width", u, "traversal", price + shared, "other blocks", budget)


def failure():
    messages, unit = 2**256, Q(1, 2**142)
    bound = Q(1, 2**128)
    key = 717 * unit
    retry = Q(1, 2**395)
    cutoff = R.B * 101 // 4
    assert cutoff == 94561149 and 16 * cutoff == 404 * R.B
    crossed = Q(2**16, 2**404)
    early = Q(1, 2**389)
    assert key <= Q(28, 2**133)
    assert bound == 16384 * unit and crossed == Q(1, 2**388)
    assert retry < early and early - retry == 63 * retry
    assert (bound - messages * retry) == Q(2047, 2**139)
    for name, per_message, wanted in [
        ("direct", retry, 725),
        ("split", retry + crossed, 1749),
        ("split cap", early + crossed, 2253),
    ]:
        total = key + messages * per_message
        assert total == wanted * unit < bound
        print(name, "used", wanted, "left", (bound - total) / unit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    setup()
    damage()
    widths()
    failure()
