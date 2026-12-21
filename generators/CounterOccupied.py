"""Counter recurrence with an occupied-count bound S = k+x+y+z.

The seed and each of the six subsequent fee rows use one readCount word
per S. Columns with k>S are zero. A transition with n arrivals reads the
next word at min(q,S+n). All prices are candidate bounds for Lean checks.
"""

from fractions import Fraction
from collections import defaultdict
from functools import cache
from math import comb
from CounterDaily import GRID, arrivals, first_row
from CounterFees import coefficients, denominator, encode, load, row, ru
from CounterPanel import weights


def empty(q):
    return [[[0] * (q + 1) for _ in range(2)] for _ in range(q + 1)]


def incoming(u, b, q, S, k, y):
    """Arrival polynomial on y yellow, S-k-y blue and q-S ordinary slots."""
    terms = coefficients(u, b, S, k, y)
    num = u if b <= 2 else 2 * u - 1 if b == 3 else 32 * u - 31 if b == 4 else 1
    for _ in range(q - S):
        out = terms.copy()
        for (e, l), v in terms.items():
            out[e + 1, l] = out.get((e + 1, l), 0) + num * v
            out[e, l + 1] = out.get((e, l + 1), 0) + num * v
        terms = out
    return terms


def reduced(q, u, b, cost):
    """Maximize over the valid reduced windows and enforce monotonicity in S."""
    out = empty(q)
    for S in range(q + 1):
        for k in range(S + 1):
            totals = [0, 0]
            for y in range(min(2, S - k) + 1):
                acc = [0, 0]
                for (e, l), v in incoming(u, b, q, S, k, y).items():
                    if not v:
                        continue
                    a, c = cost(min(q, S + e + l), k, e, l)
                    acc[0] += a * v
                    acc[1] += c * v
                for h in (0, 1):
                    totals[h] = max(totals[h], acc[h])
            for h in (0, 1):
                prev = out[S - 1][h][k] if k < S else 0
                out[S][h][k] = max(prev, ru(totals[h], 34))
    return out


def seed(q, panel):
    """Panel key (S,r,f,c,s) with S the occupied bound after arrivals."""

    @cache
    def cost(S, k, e, l):
        c = k + e + l
        live = due = 0
        for r, s, one, many in weights(k, e, l):
            val = one * panel[S, r, 1, c, s] + many * panel[S, r, 2, c, s]
            if r:
                due += val
            else:
                live += val
        scale = 4096 ** (q - e - l) * 23120 ** (q - c)
        return (live + due) * scale, due * scale

    try:
        return [encode(f) for f in reduced(q, 16, 7, cost)]
    finally:
        cost.cache_clear()


def dot(mat, fees):
    return sum(sum(v * w for v, w in zip(line, vals)) for line, vals in zip(mat, fees))


def step(q, u, b, F, exact=False):
    a, c = (u, b) if b == 1 else (16, 2)
    den = denominator(u, b)
    base = 16 * (255 if b == 1 else 1445)

    @cache
    def cost(S, k, e, l):
        scale = den ** (q - e - l) * base ** (q - k - e - l)
        return tuple(scale * dot(row(a, c, k, e, l, h, exact), F[S]) for h in (0, 1))

    try:
        return reduced(q, u, b, cost)
    finally:
        cost.cache_clear()


def stages(q, u, initial, exact=False):
    if len(initial) != q + 1:
        raise ValueError("one initial word per S required")
    F = [load(w, q) for w in initial]
    yield F
    for b in range(6, 0, -1):
        F = step(q, u, b, F, exact)
        yield F


def by_occupied(q, states):
    bins = defaultdict(dict)
    for key, v in states.items():
        bins[q - key[2]][key] = v
    return bins


def daily(q, u, initial, data, weight, exact=False):
    """Scaled daily prices for CounterDaily.staged data. The root starts at S=k."""
    scale = 4096**q * 8 * 23120 ** (q + 1) * GRID
    for m, F in enumerate(stages(q, u, initial, exact)):
        if m == 0:
            value = sum(
                sum(rows.values()) * F[S][1][k]
                for k in range(q + 1)
                for S, rows in by_occupied(q, data[u, 7, k]).items()
            )
            yield weight * Fraction(value, scale << 192)
        b = 6 - m
        a, c = (u, b) if b <= 1 else (16, 2)
        den = denominator(u, b)
        base = 16 * (255 if b <= 1 else 1445)
        scale *= den**q * 8 * base ** (q + 1)
        total = 0
        for k in range(q + 1):
            bins = by_occupied(q, data[u, b, k]) if b else {k: None}
            for S, rows in bins.items():
                terms = (
                    arrivals(u, b, q, k, rows)
                    if b
                    else [(0, 0, comb(q, k) * (u - 1) ** (q - k))]
                )
                for e, l, v in terms:
                    n = e + l
                    total += (
                        v
                        * den ** (q - n)
                        * base ** (q - k - n)
                        * dot(first_row(a, c, k, e, l), F[min(q, S + n)])
                    )
        yield weight * Fraction(total, scale * (2**192 if b else u**q))


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("load", type=int, choices=range(6, 29))
    parser.add_argument("width", type=int, choices=(16, 32, 64))
    parser.add_argument(
        "panel", type=Path, help="JSON rows [S,r,f,c,s,price] in gridUnit units"
    )
    parser.add_argument("--exact", action="store_true")
    args = parser.parse_args()
    panel = {}
    for S, r, f, c, s, v in json.loads(args.panel.read_text()):
        key = S, r, f, c, s
        if key in panel or type(v) is not int or v < 0:
            raise ValueError(f"invalid panel record at {key}")
        panel[key] = v
    initial = seed(args.load, panel)
    print(
        json.dumps(
            [
                [hex(encode(f)) for f in stage]
                for stage in stages(args.load, args.width, initial, args.exact)
            ]
        )
    )
