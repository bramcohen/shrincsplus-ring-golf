"""Test table reuse at smaller counts and heights with the quoted threshold."""
from fractions import Fraction
from random import Random


def charge(m, j, h, c, threshold, p, basic, layers):
    if j < m:
        return 0
    excess = sum(n*max(rate-threshold, 0) for n, rate in layers[:h])
    return basic*(1+(c*threshold+excess)/p)


rng = Random(2754)
for _ in range(4000):
    m = rng.randrange(6)
    j = rng.randrange(11)
    h = rng.randrange(11)
    c = rng.randrange(2, 29)
    layers = [(rng.randrange(513), Fraction(1, 1 << min(11, 11+i-j))) for i in range(h)]
    threshold = rng.choice([0]+[v for _, v in layers])
    p = Fraction(rng.randrange(1, 13), 1000)
    args = threshold, p, p+rng.choice([0, Fraction(1, 24)]), layers
    quote = charge(m, j, h, c, *args)
    assert charge(rng.randint(m, 5), j, rng.randint(0, h), rng.randint(2, c), *args) <= quote
print("4000 side table restrictions passed")
