"""Compare layout-first and subset-first summation including an extraction power."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(6):
    subsets = [b for k in range(n+1) for b in combinations(range(n), k)]
    for layouts in range(6):
        for r in range(4):
            def marks(b):
                return sum(prod(z+1 for z in v) for v in combinations(b, r))
            def cost(i, b):
                return prod(F(z+i+1, 1024) for z in b)
            def mass(i):
                return F(i+1, 32)
            def weight(b):
                return F(1, 2)**len(b)
            x = F(1, 5)
            a = x**r*sum(weight(b)*sum(mass(i)*cost(i,b) for i in range(layouts))*marks(b)
                         for b in subsets)
            c = sum(mass(i)*x**r*sum(weight(b)*cost(i,b)*marks(b) for b in subsets)
                    for i in range(layouts))
            assert a == c
            count += 1
print(count, "area summation comparisons checked")
