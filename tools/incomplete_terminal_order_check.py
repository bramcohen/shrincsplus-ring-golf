"""Splitting a bijection by marked positions leaves two independent permutations."""
from collections import Counter
from itertools import permutations
from math import factorial
for n in range(8):
    for marked in range(n+1):
        counts=Counter(tuple(i for i,y in enumerate(order) if y<marked)
                       for order in permutations(range(n)))
        assert set(counts.values())=={factorial(marked)*factorial(n-marked)}
print("36 marked permutation counts")
