"""Sum unused helper masks independently given a shared target."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(5):
    for active in product(range(2), repeat=n):
        for target in range(3):
            probs = [Fraction(1+(i+target)%3, 6) for i in range(3)]
            mass = sum(prod(probs[v] for v in values) for values in product(range(3), repeat=n)
                       if all(not flag or values[i] == i%3 for i,flag in enumerate(active)))
            assert mass == prod(probs[i%3] for i,flag in enumerate(active) if flag)
            count += 1
print(count, "conditional mask marginals")
