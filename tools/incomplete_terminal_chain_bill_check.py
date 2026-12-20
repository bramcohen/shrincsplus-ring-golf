"""Check both stage orders and the disjointness of each live handoff."""
from itertools import product
count = 0
for n in range(7):
    for xs in product(range(6),repeat=n):
        stages = [{i for i,x in enumerate(xs) if x == j} for j in range(6)]
        first = stages[0] | stages[1]
        live = stages[1]
        left = set(range(n))-first-stages[2]
        assert live.isdisjoint(left)
        assert left-stages[3]-stages[4] == stages[5]
        assert (set(range(n))-live)-(stages[0]|stages[3])-(stages[2]|stages[4]) == stages[5]
        count += 1
print(count, "stage chains")
