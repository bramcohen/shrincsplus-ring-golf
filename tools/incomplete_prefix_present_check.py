"""Check the sum of injection indicators over every occupied subset."""
from itertools import permutations, product

cases = 0
for n in range(1, 6):
    for chosen in product(range(4), repeat=n):
        for mask in range(8):
            spots = [i+1 for i in range(3) if mask >> i & 1]
            count = sum(all(chosen[j] == s for j, s in zip(js, spots))
                        for js in permutations(range(n), len(spots)))
            assert (count > 0) == set(spots).issubset(chosen)
            cases += 1
print(cases, "partial assignments checked")
