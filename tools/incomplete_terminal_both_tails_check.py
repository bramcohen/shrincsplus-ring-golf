"""Check prefix and tail accounting at every terminal exit position."""
from itertools import product

count = 0
for start in range(8):
    for end in range(start+1, 9):
        for xs in product(range(2), repeat=10-start):
            first = xs[:max(0,min(4,end)-start)]
            last = xs[max(0,4-start):end-start]
            free = xs[end-start:]
            assert first + last + free == xs
            if end == 8:
                assert free == xs[-2:]
            count += 1
print(count, "cross-word extensions")
