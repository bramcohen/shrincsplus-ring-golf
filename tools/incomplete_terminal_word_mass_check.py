"""Compare word mass by count and mask before and after normalizing orders."""
from collections import defaultdict
from itertools import product
from math import factorial

count = 0
for n in range(6):
    for r in range(n+1):
        fixed, all_tags = defaultdict(int), defaultdict(int)
        for tags in product(range(2), repeat=n):
            if sum(tags) != r:
                continue
            for xs in product(range(3), repeat=n):
                mask, live, weight = 15, 0, 1
                for tag, x in zip(tags, xs):
                    mask &= (14, 7, 15)[x]
                    live += int(x == 2)
                    weight *= 1 + x + tag
                all_tags[mask, live] += weight
                if tags == (1,)*r + (0,)*(n-r):
                    fixed[mask, live] += weight
                count += 1
        for key in all_tags:
            assert factorial(n)*fixed[key] == factorial(r)*factorial(n-r)*all_tags[key]
print(count, "word mass cases")
