"""Factor per-site prices out of the full helper history."""
from fractions import Fraction
from itertools import permutations
from math import prod

count = 0
for q in range(1, 7):
    history = [Fraction(i+1, q) for i in range(q)]
    for k in range(q+1):
        for labels in permutations(range(q), k):
            rates = [Fraction(i+j+1, 2*q) for i, j in enumerate(labels)]
            local = history.copy()
            for j, p in zip(labels, rates):
                local[j] *= p
            assert prod(local) == prod(history)*prod(rates)
            count += 1
print(count, "price factorizations checked")
