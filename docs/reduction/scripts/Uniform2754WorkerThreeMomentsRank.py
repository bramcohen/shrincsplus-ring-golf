"""RimArithmetic.DefRank with a base-2^width polynomial evaluation."""

from functools import cache
from collections import Counter
from itertools import product
from Uniform2754WorkerThreeEarlyWords import losses, words


@cache
def rank_profiles():
    ranks = [v for v in product(range(8), repeat=4) if sum(v) == 12]
    assert len(ranks) == 315
    w = {t: (i + 1) * 2025 // 315 - i * 2025 // 315 for i, t in enumerate(ranks)}
    assert w == words(3)
    return [(v, losses(t, w)) for t, v in w.items()]


@cache
def factors(mask):
    # At slot j, only earlier selected slots must have cleared.
    table = Counter()
    for w, low in rank_profiles():

        def exits(i):
            return sum(
                (8 >> j) * low[mask & ((1 << j) - (1 << i))]
                for j in range(i, 4)
                if not mask >> j & 1
            )

        a, b = exits(0), low[mask]
        side = tuple(
            8 * low[mask & (1 << j)] + (0 if mask >> j & 1 else 16200) for j in range(4)
        )
        start = tuple(16200 + (1 << j) * exits(j + 1) for j in range(4))
        cont = tuple((1 << j) * low[mask >> (j + 1) << (j + 1)] for j in range(4))
        table[a, b, side, start, cont] += w
    return table


def rank_terms(pat):
    mask = sum(1 << j for j, s in enumerate(pat) if s[0])
    terms = Counter()
    for (a, b, side, start, cont), w in factors(mask).items():
        x = sum(side[j] * s[1] + start[j] * s[2] for j, s in enumerate(pat))
        y = sum(cont[j] * s[2] for j, s in enumerate(pat))
        assert max(a + b, x + y) < 2**19
        terms[a, b, x, y] += w
    return terms


def kernel(pat, degree):
    """Return the unscaled rank coefficients for all c+f up to degree."""
    # Bound coefficients by evaluating the nonnegative polynomial at 1.
    width = 11 + degree * 19
    mask = (1 << width) - 1
    packed = {(c, f): 0 for c in range(degree + 1) for f in range(degree + 1 - c)}
    for (a, b, x, y), w in rank_terms(pat).items():
        left = w
        for c in range(degree + 1):
            cell = left
            for f in range(degree + 1 - c):
                packed[c, f] += cell
                cell = cell * x + ((cell * y) << width)
            left = left * a + ((left * b) << width)
    return {
        (c, f): tuple((v >> (i * width)) & mask for i in range(c + f + 1))
        for (c, f), v in packed.items()
    }
