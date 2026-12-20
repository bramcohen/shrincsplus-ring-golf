"""Bound the sum over labeled choices by the corresponding tagged sequences."""
from itertools import permutations, product
from math import factorial

count = 0
for n in range(7):
    for r in range(n+1):
        masses = {}
        total = 0
        for labels in product(range(2), repeat=n):
            for order in permutations(range(n)):
                key = tuple((i < r, labels[i]) for i in order)
                mass = sum(2*t + x for t, x in key) + 1
                masses[key] = mass
                total += mass
                count += 1
        assert total == factorial(r) * factorial(n-r) * sum(masses.values())
print(count, "weighted histories")
