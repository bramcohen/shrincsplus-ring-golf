"""Group stopped terms with equal raw rates before multiplying by the common scale."""
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial,prod
from collections import defaultdict
count = 0
for q in range(1,6):
    mass = defaultdict(F)
    for r in product((1,2,4,8),repeat=q):
        mass[tuple(sorted(r))] += F(1,prod(1+x for x in r))
    for d in range(q+1):
        def bill(r):
            return factorial(d)*sum(prod(s) for s in combinations(r,d))
        direct = sum(F(bill(r),prod(1+x for x in r)) for r in product((1,2,4,8),repeat=q))
        assert direct == sum(w*bill(r) for r,w in mass.items())
        count += 1
print(count, "weighted fee profiles checked")
