"""Check total stopped moments without a frame filter."""
from fractions import Fraction as F
from itertools import permutations
from math import prod

count = 0
for n in range(1, 6):
    for q in range(1, 6):
        for degree in range(q+2):
            def cost(x, z):
                return sum(prod(F(1+x+z+a, 2048) for a in xs)
                           for xs in permutations(range(q), degree))
            def weight(x, z):
                return F(x+z+1, 128)
            rows = [(x, z) for x in range(n) for z in range(x%3)]
            ledger = sum(weight(x, z)/n*cost(x, z) for x, z in rows)
            stopped = [sum((weight(x, z)*cost(x, z) for z in range(x%3)), F())
                       for x in range(n)]
            assert ledger == sum(stopped)/n
            count += 1
print(count, "unfiltered moment comparisons checked")
