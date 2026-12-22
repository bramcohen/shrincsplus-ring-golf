"""Opening at j=3, k=2, s=2 for any q from 4 through 28.

The output is a polynomial in H (additional centers) and X (a+b+c+d
for active ordinary labels). Multiply by the three marker and imposed
center polynomials before applying the factorials and rolling prices.
All terms are rational. No rolling prices or load weights are included.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, prod

from ThreeOpeningFour import below, channels, fold, groups, words


@cache
def terms():
    # At the cut, each target z has four direction bits and an owner.
    # 1022 out of 1024 targets support all three required markers.
    # Markers have no observed contact through the cut. An ordinary
    # helper is silent (a different owner), diverges first at t, or
    # remains central. Divergence at slot t visits that slot, after
    # sending on 0..t-1. Each cold class has peak multiplicity one.
    out = Counter()
    for w in words:
        for mask in range(8, 16):
            # Miss at 3 and inclusion-exclusion on the earlier slots.
            # All three coefficients have denominator 255*16.
            idle, active = 1008*255, 255
            for t in range(3):
                if not (mask >> t & 1):
                    count = below(w, mask & ((1 << t)-1))
                    idle += (8 >> t)*count
                    active += count
            hot = below(w, mask)
            out[hot, active, idle] += (-1)**((mask-8).bit_count())
    return {k: v for k, v in out.items() if v}


def opening(q):
    """Coefficients indexed by (center count, active cold count) among q-3."""
    if not 4 <= q <= 28:
        raise ValueError(q)
    n = q-3
    total = Counter()
    for (h, a, i), copies in terms().items():
        hp = [h**b for b in range(n+1)]
        ap = [a**b for b in range(n+1)]
        ip = [i**b for b in range(n+1)]
        for k in range(n+1):
            t = copies*hp[k]
            for f in range(n-k+1):
                total[k, f] += t*ap[f]*ip[n-k-f]
    scale = Q(1022*64*32*2, 1024*64**(q+1)*255*(255*16)**n)
    assert min(total.values()) >= 0
    return {(k, f): scale*v*comb(n, k)*comb(n-k, f)
            for (k, f), v in total.items() if v}


def markers():
    table = defaultdict(Q)
    rows = channels(True, 1)[:4]
    for ls in product(*[[j for j, v in enumerate(row) if v] for row in rows]):
        table[tuple(ls.count(j) for j in range(5))] += prod(
            row[j] for row, j in zip(rows, ls))
    return table


def split(f):
    for a in range(f+1):
        for b in range(f-a+1):
            for c in range(f-a-b+1):
                yield a, b, c, f-a-b-c


def expand(q):
    """Expand for cross-checks on small q only."""
    out = defaultdict(Q)
    for (k, f), v in opening(q).items():
        for r in split(f):
            m = factorial(f) // prod(map(factorial, r))
            for z, x in markers().items():
                counts = (k+z[0], *(a+b for a, b in zip(r, z[1:])))
                out[counts] += v*m*x*prod(map(factorial, counts[1:]))
    return out


if __name__ == '__main__':
    assert expand(4) == fold(groups())
    print("q center active numerator denominator")
    for q in range(4, 29):
        for (k, f), v in sorted(opening(q).items()):
            print(q, k, f, v.numerator, v.denominator)
