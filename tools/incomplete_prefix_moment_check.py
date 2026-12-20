"""Check the stopped moment extension before applying any rounded ceiling."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod

count = 0
for q in range(1, 12):
    rows = [[F(1+i*j, 2048) for i in range(q)] for j in range(3)]
    def moment(d):
        return sum(F(j+1, 8)*factorial(d)*sum(prod(s) for s in combinations(row, d))
                   for j, row in enumerate(rows))
    for d in range(q+1):
        assert F(q-d, 2048)*moment(d) <= moment(d+1)
        count += 1
print(count, "stopped moment increments checked")
