"""Scale separate products for each gap start, including zero scale."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for c in (F(0), F(3,2), F(1,15)):
    for n in range(6):
        def price(y,z):
            return F((y+1)*(z+2),128)
        def trails(y,k):
            return [prod(price(y,z) for z in u) for u in product(range(2),repeat=k)]
        def cost(y):
            return sum(trails(y,y))*sum(trails(y,n-y))
        exact = sum(c*a*b for y in range(n+1) for a in trails(y,y) for b in trails(y,n-y))
        assert exact == c*sum(cost(y) for y in range(n+1))
        count += 1
print(count, "scaled side sums checked")
