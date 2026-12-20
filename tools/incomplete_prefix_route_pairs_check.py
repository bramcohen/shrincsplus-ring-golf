"""Check length and distinctness filters for combining the two gap sides."""
from itertools import permutations

count = 0
for q in range(1, 6):
    for n in range(q+3):
        for route in permutations(range(7), n):
            for split in range(n+1):
                left, right = route[:split], route[split:]
                assert len(left) <= q+2 and len(right) <= q+2-len(left)
                assert len(set(left+right)) == n
                count += 1
print(count, "side pairing comparisons checked")
