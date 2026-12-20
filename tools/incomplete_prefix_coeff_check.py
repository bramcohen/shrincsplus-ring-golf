"""Compare the marker recurrence with elementary symmetric coefficients."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

count = 0
for n in range(7):
    for xs in product((0, F(1, 3), 2), repeat=n):
        row = [1]+[0]*(n+1)
        for x in xs:
            row = [1]+[a+b*x for a, b in zip(row[1:], row)]
        for k, a in enumerate(row):
            assert a == sum(prod(s) for s in combinations(xs, k))
            count += 1
print(count, "marker coefficients checked")
