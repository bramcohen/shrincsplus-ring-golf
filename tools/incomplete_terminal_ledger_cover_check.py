"""Bound compatible shapes by the sum over all allowed guard choices."""
from itertools import product
count = 0
for n in range(5):
    for flags in product(range(1,8),repeat=n):
        for active in range(8):
            total = sum(i+1 for i,f in enumerate(flags) if f & active)
            upper = sum(sum(i+1 for i,f in enumerate(flags) if f & (1 << j))
                        for j in range(3) if active & (1 << j))
            assert total <= upper
            count += 1
print(count, "guard group sums")
