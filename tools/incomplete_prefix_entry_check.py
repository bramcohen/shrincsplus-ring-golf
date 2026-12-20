"""Check existential licenses against the sum of hits for explicit families."""
from itertools import combinations, permutations, product

count = 0
for q in range(4):
    for occupied in product(range(4), repeat=q):
        for c in range(4):
            hits = sum(all(occupied[i] == z for i, z in zip(a, s))
                       for s in combinations(range(3), c) for a in permutations(range(q), c))
            assert (hits >= 1) == (len(set(occupied)-{3}) >= c)
            count += 1
print(count, "license families checked")
