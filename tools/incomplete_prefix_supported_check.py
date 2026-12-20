"""Check filtering the outline enumeration at a supported generation."""
from itertools import combinations

count = 0
for k in range(3):
    for t in range(2, 29):
        width = 16*2**k
        first = min(5, max(0,11-4-k-t))
        for n in range(4):
            for route in combinations(range(11), n):
                if all(width*2**(t+i) >= 2048 for i in route):
                    assert all(i >= first for i in route)
                    count += 1
print(count, "supported route comparisons checked")
