"""Replay the eight scaled daily prices from TracePrefix states and weights."""

from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb
from CounterFees import R, broad, catalogue, center, denominator, load, row, words

GRID = 10**6 * 2**320


@cache
def blank(u, b, e, l):
    """Unseen first step excludes the empty missing mask with no due bits."""
    start = 4 if b == 0 else {16: 3, 32: 2, 64: 1}[u] if b == 1 else 0
    vals = [0] * (29 - e - l)
    for flags, mass, c, offers in catalogue(b)[1]:
        z = (
            64
            * mass
            * (-1) ** sum(flags)
            * sum(
                sum(p[start:2]) ** e * sum(p[max(start, 2) :]) ** l
                for p in zip(*offers)
            )
        )
        for k in range(len(vals)):
            vals[k] += z
            z *= c
    return vals


@cache
def first_row(u, b, k, e, l):
    if e + l > 5:
        t = broad(u, b, e, l, 0, True) * center(b, k)
        closed = tuple((t >> (768 * s)) % (1 << 768) for s in range(k + e + l + 1))
        return closed, row(u, b, k, e, l, 0, True)[1]
    a, open_row = row(u, b, k, e, l, 0, True)
    packed = blank(u, b, e, l)[k]
    closed = tuple(v - ((packed >> (512 * s)) & (R - 1)) for s, v in enumerate(a))
    assert min(closed) >= 0
    return closed, open_row


def staged(q, states, prefix):
    """Group rows by width, stage and population, expanding wild counts."""
    data = defaultdict(lambda: defaultdict(int))
    for line in states:
        u, b, k, x, y, z, _, t, r, v = map(int, line.split())
        data[u, b, k][y, z, q - k - x - y - z, t, r] += v
    assert len(prefix) == 45
    for i in range(3):
        u = 16 << i
        assert int(prefix[i * 15].split()[0]) == u
        for b in range(1, 8):
            wild = list(map(int, prefix[i * 15 + 2 * b].split()))
            assert len(wild) == q + 1
            for k, v in enumerate(wild):
                if not v:
                    continue
                for y in range(q - k + 1):
                    for z in range(q - k - y + 1):
                        for a in range(q - k - y - z + 1):
                            x = q - k - y - z - a
                            for t in range(1 + int(y > 0)):
                                for r in range(1 + int(z > 0)):
                                    data[u, b, k][y, z, a, t, r] += v * (1 + int(x > 0))
    return data


def arrivals(u, b, q, k, states):
    """Evaluate aggregate incoming coefficients by nested Horner steps."""
    den = denominator(u, b)
    num = u if b <= 2 else 2 * u - 1 if b == 3 else 32 * u - 31 if b == 4 else 1
    # Coefficient bound from the input mass times the sum of all slot weights.
    bits = (sum(states.values()) * (1 + 6 * (den // 4096)) ** (q - k)).bit_length() + 1
    stride = bits * (q - k + 1)

    def times(z, a, c):
        return z + ((z * a) << bits) + ((z * c) << stride)

    def fold(items, a, c, mark=False):
        if not items:
            return 0
        v = 0
        for i in range(max(items), -1, -1):
            v = times(v, a, c) + items.get(i, 0)
        return times(v, 2 * a, c if a else 2 * c) if mark else v

    outer = defaultdict(dict)
    for (y, z, a, t, r), v in states.items():
        outer[y, t, z, r][a] = v
    middle = defaultdict(dict)
    for (y, t, z, r), terms in outer.items():
        middle[y, t, r][z - r] = fold(terms, num, num)
    end = defaultdict(lambda: defaultdict(int))
    d = den // 2048
    for (y, t, r), terms in middle.items():
        end[t][y - t] += fold(terms, d, d, r)
    packed = sum(fold(terms, 0, d, t) for t, terms in end.items())
    for n in range(q - k + 1):
        for e in range(n + 1):
            v = (packed >> (bits * e + stride * (n - e))) & ((1 << bits) - 1)
            if v:
                yield e, n - e, v


def daily(q, u, packed, data, weight):
    scale = 4096**q * 8 * 23120 ** (q + 1) * GRID
    total = sum(
        sum(data[u, 7, k].values()) * v for k, v in enumerate(load(packed[0], q)[1])
    )
    yield weight * Fraction(total, scale << 192)
    for b in range(6, -1, -1):
        f = load(packed[6 - b], q)
        a, c = (u, b) if b <= 1 else (16, 2)
        den = denominator(u, b)
        rx = 16 * (255 if b <= 1 else 1445)
        scale *= den**q * 8 * rx ** (q + 1)
        total = 0
        for k in range(q + 1):
            terms = (
                arrivals(u, b, q, k, data[u, b, k])
                if b
                else [(0, 0, comb(q, k) * (u - 1) ** (q - k))]
            )
            for e, l, v in terms:
                matrix = first_row(a, c, k, e, l)
                dot = sum(
                    sum(t * w for t, w in zip(line, fees))
                    for line, fees in zip(matrix, f)
                )
                total += v * dot * den ** (q - e - l) * rx ** (q - k - e - l)
        yield weight * Fraction(total, scale * (2**192 if b else u**q))


def replay(q, seed, states, prefix, weights):
    """Return exact scaled prices before and after widening the recurrence."""
    data = staged(q, states, prefix)
    result = []
    for exact in (True, False):
        total = Fraction(0)
        for u in (16, 32, 64):
            packed = words(u, q, seed, exact)
            total += sum(daily(q, u, packed, data, weights[u]))
        result.append(total)
    return tuple(result)


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("load", type=int)
    parser.add_argument("seed", type=lambda x: int(x, 0))
    parser.add_argument("states", type=Path, help="TracePrefix WARM_STATES output")
    parser.add_argument("prefix", type=Path, help="TracePrefix standard output")
    parser.add_argument("weights", type=Path, help="TracePrefix width weight input")
    args = parser.parse_args()
    scales = {
        16 << int(i): Fraction(x)
        for q, i, x in (s.split() for s in args.weights.read_text().splitlines())
        if int(q) == args.load
    }
    with args.states.open() as rows:
        before, after = replay(
            args.load, args.seed, rows, args.prefix.read_text().splitlines(), scales
        )
    print("load,before_uG,change_uG,now_uG")
    print(args.load, float(before), float(after - before), float(after), sep=",")
