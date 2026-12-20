"""Compare a weighted forest bill with enumeration by primary and helper labels."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod

count = 0
for q in range(2, 6):
    for c in range(2, q+1):
        for r in range(q+1):
            fee = grouped = 0
            for i, weight in enumerate((F(1, 2), F(2, 3), 1)):
                mass = F(i+1, 7)
                for s in combinations(range(5), c):
                    col = 0
                    for a in permutations(range(q), c):
                        x = prod(F(i+j+z, 12) for j, z in zip(a, s))
                        col += x
                        fee += weight*mass*x*sum(prod(b) for b in combinations(s, r))
                    grouped += weight*mass*col*sum(prod(b) for b in combinations(s, r))
            assert fee == grouped
            count += 1
print(count, "forest family comparisons checked")
