"""Check return matching has at most one matched spot per side."""
from itertools import combinations, product

count = 0
for left in range(4):
    for right in range(4):
        heads = [(0,i) for i in range(left)] + [(1,i) for i in range(right)]
        for n in range(6):
            for sides in product(range(2), repeat=n):
                for r in range(n+1):
                    for chosen in combinations(range(n), r):
                        sources = [[t for t in heads if t[0] == sides[k]] for k in chosen]
                        if all(len(s) == 1 for s in sources):
                            if len(set(s[0] for s in sources)) == len(chosen):
                                assert len(chosen) <= 2
                                count += 1
print(count, "two-return comparisons checked")
