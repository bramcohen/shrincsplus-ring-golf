"""Check exact without-replacement padding for stopped moments."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod

count = 0
for q in range(9):
    row = [F(i+1, 2048) for i in range(q)]
    moments = [factorial(d)*sum(prod(b) for b in combinations(row, d)) for d in range(q+1)]
    for d, m in enumerate(moments):
        for k in range(q+2):
            new = prod(F(max(0, q-d-i), 2048) for i in range(k))
            target = moments[d+k] if d+k <= q else 0
            assert m*new <= target
            count += 1
print(count, "padded moment comparisons checked")
