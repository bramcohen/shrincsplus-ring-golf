"""Check prices for one or two distinct return directions."""
from fractions import Fraction as F
from itertools import product
from math import prod
count = 0
def estimates(i):
    distance = 2**(9-i)-1
    fee = min(F(1,24),F(1,2**(1+distance.bit_length())))
    charge = F(1,2**(10-i))
    return charge, max(1,24*charge), fee

for n in range(3):
    for levels in product(range(10),repeat=n):
        cases = [estimates(i) for i in levels]
        assert prod(a for a,b,c in cases) <= prod(b for a,b,c in cases)*prod(c for a,b,c in cases)
        count += 1
print(count, "paired return charges checked")
