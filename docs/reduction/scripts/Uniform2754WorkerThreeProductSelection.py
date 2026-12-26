"""Integer Product weights at a fixed prefix, before reading any next page."""

from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductPairs as P
import Uniform2754WorkerThreeProductScalar as S

quota = cache(P.mixture)


@cache
def selection(n, w, rate):
    a, b = rate.as_integer_ratio()
    poly = S.convolve(S.choose(n - w, a, b), S.choose(w, 2, 1))
    assert len(poly) == n + 1
    return poly, b ** (n - w)


def offers(q, u, j, k, blocked, h, w, radii):
    n = q - k - blocked - h
    assert 0 <= w <= n and q - n + w <= 9
    _, R = S.shape_rate(u, j)
    arr, den = selection(n, w, R)
    failed = 0
    items = []
    for t, z in enumerate(arr):
        if not z:
            continue
        for l in range(h + 1):
            m = t + l
            old = h - l
            mult = z * comb(h, l)
            if k + m > 8 or m > 4 or q - n + t > 9:
                failed += mult * 400**l * 111**old * radii[j, k, m]
                continue
            if (t, l) == (1, 0):
                a, b = R.as_integer_ratio()
                counts = ((0, (n - w) * a, b), (1, w * a, b))
            else:
                counts = ((2 if l == 1 else 0, mult * (4**l if l > 1 else 1), den),)
            bound = min(q, 9) - k - blocked - m
            assert 0 <= old <= bound
            interp = [(old, 1, 1)]
            if 3 <= j <= 9 and 0 < old < bound:
                interp = [(0, bound - old, bound), (bound, old, bound)]
            parts = quota(q, u, min(q, q - n + w + t)) if j == 3 else [Q(1)]
            for role, num, div in counts:
                if num:
                    for rem, a, b in interp:
                        for shift, prob in enumerate(parts):
                            if prob:
                                numer = (num * a * prob.numerator * 40**m) << 20
                                denom = div * b * prob.denominator * 39**m
                                items.append((m, role, rem, shift, -(-numer // denom)))
    z = failed * 40**n * 111 ** (2 * blocked)
    d = den * 39**n * 100 ** (h + 2 * blocked) << (4 + 12 * j)
    return -(-z // d), items
