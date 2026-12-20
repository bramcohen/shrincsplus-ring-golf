"""Interchange the finite ledger sum and the three averages."""
from itertools import product
from fractions import Fraction
count = 0
for n in range(8):
    draws = list(product(range(3),repeat=3))
    def charge(i,d):
        return (i+d[0])*int(d[1] == i%3)*d[2]
    left = Fraction(sum(sum(charge(i,d) for i in range(n)) for d in draws),len(draws))
    right = sum(Fraction(sum(charge(i,d) for d in draws),len(draws)) for i in range(n))
    assert left == right
    count += len(draws)
print(count, "averaged sums")
