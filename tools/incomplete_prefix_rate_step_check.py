"""Compare ordered elementary coefficients with one-step fee insertion."""
from itertools import combinations, product
from math import factorial, prod

count = 0
def bill(l,d):
    return factorial(d)*sum(prod(t) for t in combinations(l,d))
for n in range(5):
    for l in product((1,2,4,8),repeat=n):
        for r in (1,2,4,8):
            for d in range(n+2):
                assert bill((r,)+l,d)==bill(l,d)+(d*r*bill(l,d-1) if d else 0)
                count += 1
print(count, "ordered fee insertion checks")
