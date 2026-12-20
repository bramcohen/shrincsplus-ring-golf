"""Test free suffix mass and the fixed two-bit guard charge."""
from fractions import Fraction
from itertools import product

count = 0
for used in range(11):
    for n in range(11-used):
        for price in (0, 1, Fraction(5,3)):
            mass = sum(Fraction(price, 2**(used+n)) for _ in product(range(2), repeat=n))
            assert mass == Fraction(price, 2**used)
            for tail in product(range(2), repeat=2):
                assert Fraction(price, 2**(used+len(tail))) == Fraction(price, 2**used)/4
                count += 1
print(count, "suffix charges")
