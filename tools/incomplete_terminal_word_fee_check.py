"""Compare word fees by labeled state including empty sets and zero prices."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(5):
    for xs in product(range(6), repeat=n):
        for k in range(n+1):
            for base in (0, 4):
                fee = Fraction(2, 3)
                weight = fee
                for i, x in enumerate(xs):
                    weight *= Fraction(x, 8) * Fraction(1, 2)**(x%4)
                    if i >= k:
                        weight *= base+x+2*(i%2)
                direct = fee * prod(Fraction(x, 8) for x in xs)
                direct *= Fraction(1, 2)**sum(x%4 for x in xs)
                direct *= prod(base+xs[i]+2*(i%2) for i in range(k,n))
                assert weight == direct
                count += 1
print(count, "word fee cases")
