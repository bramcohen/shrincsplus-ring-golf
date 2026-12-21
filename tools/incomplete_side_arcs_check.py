"""Compare directed integer arc prices with exact forward trail prices."""
from collections import defaultdict
from fractions import Fraction
from random import Random


def forward(tiles, gap, stop):
    states = {(-1, 0): Fraction(1)}
    total = 0
    while states:
        following = defaultdict(Fraction)
        for (lower, end), weight in states.items():
            if end == stop:
                total += weight
            for left, right, price in tiles:
                if lower < left <= end+gap and end < right <= stop:
                    following[end+gap, right] += weight*price
        states = following
    return total


def quote(tiles, gap, stop, scale):
    arcs = defaultdict(list)

    def value(r, a):
        return scale if r == stop else sum(cost for x, cost in arcs[r] if a <= x)

    for r in reversed(range(stop)):
        for left, right, price in tiles:
            if price and left <= r+gap and r < right <= stop:
                num = price.numerator * value(right, r+gap+1)
                cost = -(-num // price.denominator)
                if cost:
                    arcs[r].append((left, cost))
    return Fraction(value(0, 0), scale)


rng = Random(2754)
strict = 0
for _ in range(500):
    stop = rng.randrange(25)
    gap = rng.randrange(9)
    tiles = [(rng.randrange(r), r, Fraction(rng.randrange(9), rng.randrange(2, 30)))
             for r in rng.choices(range(1, 26), k=rng.randrange(55))]
    amount = forward(tiles, gap, stop)
    fine = quote(tiles, gap, stop, 1 << 48)
    coarse = quote(tiles, gap, stop, 1 << 24)
    assert amount <= fine <= coarse
    strict += amount < fine
assert strict > 100
print(f"500 directed comparisons passed, {strict} strict")
