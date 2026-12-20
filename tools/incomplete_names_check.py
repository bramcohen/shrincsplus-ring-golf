"""Count ordered injections with a fixed marked image and fixed marked slots."""
from itertools import permutations, combinations
from math import comb, factorial, perm

cases = 0
for q in range(1, 8):
    for h in range(q+1):
        for r in range(h+1):
            for slots in combinations(range(h), r):
                count = sum(all((i in slots) == (owner < r) for i, owner in enumerate(f))
                            for f in permutations(range(q), h))
                assert count == factorial(r)*perm(q-r, h-r)
                cases += 1
print(cases, "marked injection counts")

for q in range(4, 29):
    for r in range(q+1):
        for h in range(r, q+1):
            assert comb(q-r, h-r)*factorial(r)*factorial(h-r) == factorial(r)*perm(q-r, h-r)
