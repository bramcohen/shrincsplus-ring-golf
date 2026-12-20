"""Verify label ownership of the canonical ledger at each terminal cut."""
from itertools import product

count = 0
for cut in (36,40):
    for n in range(6):
        for xs in product(range(5),repeat=n):
            groups = [{i for i,x in enumerate(xs) if x==j} for j in range(5)]
            first, repair, last, final_repair, fresh = groups
            if cut == 40:
                final_repair |= repair
                repair = set()
            left = set(range(n))-first-repair
            assert left-last-final_repair == fresh
            assert len(first|last|fresh|repair|final_repair) == n
            count += 1
print(count, "canonical ledgers")
