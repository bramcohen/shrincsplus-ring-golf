"""Check combining weights within one outline before applying a cost ceiling."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(1, 6):
    for first in product(range(3), repeat=n):
        for bits in range(4):
            mass = [F(i+1, 128) for i in range(n)]
            price = 2*F(1, 2)**bits
            for level in range(4):
                costs = [F(i+level, 32) for i in range(n)]
                direct = sum(mass[i]*price*costs[i] for i in range(n))
                per_frame = [sum(mass[i] for i in range(n) if first[i] == f)
                             for f in range(3)]
                assert direct <= price * max(costs) * sum(per_frame)
                count += 1
print(count, "outline charge comparisons checked")
