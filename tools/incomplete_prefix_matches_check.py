"""Check enumeration by return count against the full subset filter."""
from itertools import combinations, product

count = 0
for n in range(8):
    for sides in product(range(2), repeat=n):
        eligible = [j for j in range(n) if j%3 != 1]
        def legal(s):
            return len(set(sides[j] for j in s)) == len(s) and set(s) <= set(eligible)
        full = {s for c in range(n+1) for s in combinations(range(n), c) if legal(s)}
        short = {s for c in range(3) for s in combinations(eligible, c) if legal(s)}
        assert full == short
        count += 1
print(count, "return subset enumerations checked")
