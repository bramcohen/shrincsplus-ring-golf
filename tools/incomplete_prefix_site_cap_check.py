"""Check threshold pricing over all subsets with nonnegative spot prices."""
from fractions import Fraction as F
from itertools import combinations

count = 0
for n in range(9):
    rates = [F(1, 2**(1+i%4)) for i in range(n)]
    for c in range(n+1):
        for indices in combinations(range(n), c):
            for t in (F(), F(1, 10), F(1, 2)):
                ceiling = c*t+sum(max(v-t, 0) for v in rates)
                assert sum(rates[i] for i in indices) <= ceiling
                count += 1
print(count, "secondary site threshold comparisons checked")
