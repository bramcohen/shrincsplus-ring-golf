"""Check age cutoffs, last-use bonuses, and independent return expansions."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(9):
    route = list(range(n))
    for m in range(3):
        for p in (F(), F(1,25), F(1,5)):
            def bonus(z):
                return 1+F(z,12)
            def tile(z):
                return (p+F(1,24))*bonus(z) if z >= m else 0
            bill = F()
            if all(z >= m for z in route):
                for k in range(min(2,n//2)+1):
                    for s in combinations(route[n//2:],k):
                        bill += F(1,24)**k*p**(n-k)*prod(map(bonus,route[k:]))
            for cut in range(n+1):
                assert bill <= prod(map(tile,route[:cut]))*prod(map(tile,route[cut:]))
                count += 1
print(count, "independent return price bounds checked")
