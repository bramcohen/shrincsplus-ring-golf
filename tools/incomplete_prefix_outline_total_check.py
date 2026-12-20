"""Compare grouped layout costs with the sum of per-outline ceilings."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(1, 7):
    for outlines in product(range(3), repeat=n):
        for power in range(3):
            costs = [F(i+1, 16)**power for i in range(n)]
            weights = [F(1+i, 64) for i in range(n)]
            def price(o):
                return 2*F(1, 2)**o
            def bound(o):
                group = [i for i in range(n) if outlines[i] == o]
                return price(o)*max(costs[i] for i in group)*sum(weights[i] for i in group)
            direct = sum(weights[i]*price(o)*costs[i] for i, o in enumerate(outlines))
            assert direct <= sum(bound(o) for o in set(outlines))
            count += 1
print(count, "outline total comparisons checked")
