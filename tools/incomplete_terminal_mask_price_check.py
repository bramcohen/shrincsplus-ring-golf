"""Average the active-label comparisons over a nonuniform target word."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(5):
    for active in product(range(2), repeat=n):
        direct = local = 0
        for j in range(3):
            fee = Fraction(j+1,6)
            p = [Fraction(1+(j+i)%3,6) for i in range(3)]
            local += fee * prod(p[i%3] for i in range(n) if active[i])
            direct += fee * sum(prod(p[v] for v in xs) for xs in product(range(3),repeat=n)
                                if all(not active[i] or xs[i] == i%3 for i in range(n)))
        assert local == direct
        count += 1
print(count, "target averages")
