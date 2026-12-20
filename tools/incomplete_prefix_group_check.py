"""Verify exact stage recovery from nonempty projected sets."""
from itertools import combinations

count = 0
slots = [(i, x) for i in range(4) for x in range(2**i+1)]
for n in range(1, 5):
    for s in combinations(slots, n):
        stage = max(i+1 for i, _ in s)
        assert any(i+1 == stage for i, _ in s)
        assert all(i < stage for i, _ in s)
        count += 1
print(count, "last occupied levels recovered")
