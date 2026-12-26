"""Integer bounds for the exhaustion and paid-history tests at 26 slots."""

from fractions import Fraction as Q
from math import ceil, prod

D = 1 << 768
B = 3744996
ROOM = B - 395263 - 1
ISSUE = 3021005
RETRY = 2500000
EXTRA = 7060
OFFERS = Q(prod([11921100467, 11974504509, 11976707271, 11963683173]), 10**40)


def power(x, n, upper):
    """Bound D times (x/D)^n, rounding after every multiplication."""
    assert n >= 0 and x >= 0
    add = D - 1 if upper else 0
    y = D
    while n:
        if n & 1:
            y = (y * x + add) // D
        n >>= 1
        if n:
            x = (x * x + add) // D
    return y


def bracket():
    """Keep endpoints enclosing the signing rate, using powers of integers."""
    lo, hi = D, 2 * D
    target = D * 2**16
    for _ in range(112):
        mid = (lo + hi) // 2
        if power(mid, B, True) <= target:
            lo = mid
        else:
            assert power(mid, B, False) >= target
            hi = mid
    assert power(lo, B, True) <= target <= power(hi, B, False)
    return lo, hi


def rates():
    copies = 197 * 64 * 2**46 * 255**15 * 16773

    def chance(m):
        return Q(m * copies, 2**256)

    acceptance = chance(512**2 * 29 * 4992 * 2160)
    last = chance(512**2 * 813696)
    reuse = chance(512 * 828)
    assert acceptance <= Q(1320465, 10**11)
    assert reuse <= Q(683, 10**16)
    shares = (9039, 8241, 8614, 6735)
    bits = (19, 23, 28, 34)
    total = sum(Q(x, 10000 * 2**b) for x, b in zip(shares, bits, strict=True))
    assert 0 < total < Q(1825541, 10**12)
    out = []
    for j in range(26):
        floor = acceptance - j * last
        cap = Q(1320465, 10**11) * total + j * Q(683, 10**16)
        f = Q(13204647, 10**12) if j == 0 else Q(123456, 10**10)
        c = Q(24106 if j == 0 else 25814, 10**15)
        assert Q(1, 120000) <= Q(1, 81920) <= f <= floor <= 1
        assert 0 <= cap <= c <= Q(1, 10**10) <= f
        out.append((f, c))
    print("Share", total, "histories", len(out))
    return out


def tail():
    s = 1 - Q(1, 120000)
    r = Q(1, 10**10)
    # A supersolution of H, including both boundary values.
    a = s + r
    b = r / (1 - s)
    assert s * b + r == b
    x = power(ceil(a * D), 2**25, True)
    y = power(ceil(b * D), 26, True)
    units = ceil(Q((x + y) * 2**420, D))
    assert units <= 99086 < 2 ** (420 - 403) < 2 ** (420 - 395)
    print("Tail bound at 26 slots", units, "units of 2^-420")


def prices(rows):
    lo, hi = bracket()
    for j, (f, c) in enumerate(rows):
        before = ROOM if j == 0 else ROOM + EXTRA
        after = ROOM + EXTRA
        # Divide the test by the positive price before the step.
        issue = OFFERS * Q(D, power(lo, before - ISSUE, False))
        repeat = Q(power(hi, RETRY + after - before, True), D)
        assert issue <= 1 and RETRY + after >= before > ISSUE
        test = (1 - f) * Q(hi, D) + (f - c) * issue + c * repeat
        margin = (1 - test) * 10**18 // 1
        assert margin >= (10214987 if j == 0 else 125493977)
        if j in (0, 1):
            print("Failures", j, "margin units of 10^-18", margin)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    rates_by_history = rates()
    tail()
    prices(rates_by_history)
