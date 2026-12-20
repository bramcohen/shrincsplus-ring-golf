"""Count subsets paired with injections, including the empty choice."""
from itertools import combinations, permutations
from math import comb, perm

count = 0
for n in range(6):
    for size in range(8):
        pairs = [(s, a) for k in range(size+1) for s in combinations(range(size), k)
                 for a in permutations(range(n), k)]
        assert len(pairs) == sum(comb(size, k)*perm(n, k) for k in range(size+1))
        assert ((), ()) in pairs
        count += 1
print(count, "families of injections checked")
