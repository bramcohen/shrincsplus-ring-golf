"""Apply two conditional bounds without counting an intermediate role twice."""
from fractions import Fraction
from itertools import product

count = 0
for rows in product(range(8), repeat=4):
    price = Fraction(3, 512)
    tails = [Fraction(1, 2**(10-i)) for i in range(3)]
    charge = [min([tails[i]*price/4 for i in range(3) if row >> i & 1], default=0)
              for row in rows]
    assert sum(charge) <= price*sum(tails)
    count += 1
print(count, "two-step covers checked")
