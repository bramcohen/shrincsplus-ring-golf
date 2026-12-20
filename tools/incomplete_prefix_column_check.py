"""Check injection columns for arbitrary spot families and nonconstant prices."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod

count = 0
for q in range(5):
    for c in range(5):
        for r in range(q+1):
            left = right = 0
            for s in combinations(range(5), c):
                label = sum(prod(b) for b in combinations(s, r))
                rates = [prod(F(i+z+1, 9) for i, z in zip(a, s))
                         for a in permutations(range(q), c)]
                left += sum(x*label for x in rates)
                right += sum(rates)*label
            assert left == right
            count += 1
print(count, "unweighted column sums checked")
