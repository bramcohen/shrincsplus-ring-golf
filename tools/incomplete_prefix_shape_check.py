"""Test restricting an assignment to a trail and grouping it by last level."""
from itertools import combinations, permutations

count = 0
spots = [(i, x) for i in range(3) for x in range(1+(1 << i))]
for n in range(1, 5):
    for taken in combinations(spots, n):
        stage = max(i+1 for i, _ in taken)
        assert 1 <= stage <= 3
        assert sum(all(i < h for i, _ in taken) and any(i+1 == h for i, _ in taken)
                   for h in range(1, 4)) == 1
        for labels in permutations(range(4), n):
            owned = dict(zip(taken, labels))
            assert len(set(owned.values())) == n
            count += 1
print(count, "restricted assignments checked")
