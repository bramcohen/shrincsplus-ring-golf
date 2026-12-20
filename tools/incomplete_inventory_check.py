"""Exhaustively check minimal probe claimants and earliest role tie-breaking."""
from itertools import product, combinations

count = 0
for n in range(1, 5):
    for masks in product(range(8), repeat=n):
        if any(not any(m & (1 << bit) for m in masks) for bit in range(3)):
            continue
        def covers(s):
            return all(any(masks[i] & (1 << bit) for i in s) for bit in range(3))

        s = next(set(t) for k in range(n+1) for t in combinations(range(n), k) if covers(t))
        assert s and all(not covers(s-{i}) for i in s)
        for i in s:
            assert any(masks[i] & (1 << bit) and all(not masks[j] & (1 << bit) for j in s-{i})
                       for bit in range(3))
        count += 1
print(count, "minimal subsets for covering populations")
