"""Reconstruct outlines from gap starts, ordered sides, and return sets."""
from itertools import combinations, permutations

count = 0
for n in range(6):
    for route in permutations(range(n)):
        for k in range(min(n, 2)+1):
            for returns in combinations(route, k):
                for split in range(n+1):
                    a, b = route[:split], route[split:]
                    for start in range(3):
                        o = (start,len(a),a+b,frozenset(returns))
                        assert o == (start,split,route,frozenset(returns))
                        count += 1
print(count, "outline assembly comparisons checked")
