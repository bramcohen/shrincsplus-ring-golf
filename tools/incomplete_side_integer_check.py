"""Check the integer return price and cross-multiplied transition test."""
from fractions import Fraction
from random import Random

rng = Random(2754)
for _ in range(5000):
    h = rng.randrange(11)
    j = rng.randrange(11)
    c = rng.randrange(2, 29)
    hits = [rng.randrange(20) for _ in range(h)]
    rates = [1 << max(0, j-i) for i in range(h)]
    a = rng.randint(0, h)
    threshold = rates[a] if a < h else 0
    total = c*threshold + sum(n*max(0, r-threshold) for n, r in zip(hits, rates))
    units = sum(n*r for n, r in zip(hits[:a], rates[:a])) + max(0, c-sum(hits[:a]))*threshold
    assert units >= total
    if sum(hits[:a]) <= c or a == h:
        assert units == total
    p = Fraction(rng.randint(1, 12), 1000)
    base = p*rng.choice([1, Fraction(3, 2), 6, 12])+rng.choice([0, Fraction(1, 24)])
    value = rng.getrandbits(180)
    num = base.numerator*(2048*p.numerator + units*p.denominator)
    den = base.denominator*2048*p.numerator
    charge = -(-num*value//den)
    assert num*value <= den*charge
    assert base*(1+Fraction(total, 2048)/p)*value <= charge
print("5000 integer transition comparisons passed")
