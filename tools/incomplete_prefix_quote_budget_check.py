"""Average rank tests first and compare with the full digit sample."""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, prod
for n in range(1, 5):
    for d in range(n+1):
        samples = list(product(range(3), repeat=n+1))
        draws = list(product((1, 2, 4, 8), repeat=n))
        cost = [sum(factorial(d)*prod(s) for s in combinations(r,d)) for r in draws]
        ok = [int(any(a >= x[0] for a in x[1:])) for x in samples]
        full = F(sum(a*b for a in cost for b in ok),len(cost)*len(ok))
        assert full == F(sum(cost),len(cost))*F(sum(ok),len(ok)) >= 0
print("14 route and rank averages checked")
