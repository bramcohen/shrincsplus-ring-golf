"""Compare four release counts with direct subset enumeration for every degree."""
from itertools import combinations,product
from math import factorial,prod
count = 0
for n in range(7):
    for fees in product((1,2,4,8),repeat=n):
        values = [1]+[0]*n
        for r in (1,2,4,8):
            for _ in range(fees.count(r)):
                for d in range(n,0,-1):
                    values[d] += d*r*values[d-1]
        for d in range(n+1):
            assert values[d]==factorial(d)*sum(prod(t) for t in combinations(fees,d))
            count += 1
print(count, "histogram coefficients checked")
