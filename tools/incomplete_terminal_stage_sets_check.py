"""Check marked and total counts after each payment and repair stage."""
from itertools import product

count = 0
for stages in (4, 5):
    for n in range(6):
        for xs in product(range(stages*2), repeat=n):
            remaining = set(range(n))
            h = n
            r = sum(x%2 for x in xs)
            for j in range(stages-1):
                used = {i for i, x in enumerate(xs) if x//2 == j}
                assert used <= remaining
                remaining -= used
                h -= len(used)
                r -= sum(xs[i]%2 for i in used)
                assert len(remaining) == h and sum(xs[i]%2 for i in remaining) == r
            count += 1
print(count, "marked stage partitions")
