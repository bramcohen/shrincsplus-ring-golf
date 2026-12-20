"""Sum nonnegative single-use terms grouped by the gap start."""
from fractions import Fraction as F
from itertools import product
from math import prod
count = 0
for q in range(1,6):
    for m in range(3):
        for e in range(q+1):
            def cost(y,u):
                if any(z<m for z in u):
                    return F()
                return sum(prod(F(z+y,128) for z,b in zip(u,bits) if not b)
                           for bits in product(range(2),repeat=len(u)) if sum(bits)==e)
            pairs = [(y,u[:i],u[i:]) for y in range(3) for n in range(q+1)
                     for u in product(range(2),repeat=n) for i in range(n+1)]
            actual = sum(cost(y,u+v) for y,u,v in pairs if len(set(u+v))==len(u+v))
            assert actual <= sum(cost(y,u+v) for y,u,v in pairs)
            count += 1
print(count, "single-use gap sums checked")
