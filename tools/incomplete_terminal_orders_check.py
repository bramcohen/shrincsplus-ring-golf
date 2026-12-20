"""Group all label orders by the sequence of marked positions."""
from collections import Counter
from itertools import permutations
from math import comb, factorial

count = 0
for n in range(9):
    for r in range(n+1):
        groups = Counter(tuple(i < r for i in order) for order in permutations(range(n)))
        assert len(groups) == comb(n, r)
        assert set(groups.values()) == {factorial(r) * factorial(n-r)}
        count += sum(groups.values())
print(count, "label orders")
