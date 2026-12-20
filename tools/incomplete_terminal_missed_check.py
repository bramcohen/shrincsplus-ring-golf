"""A repair slot is a common failure across all selected helpers."""
from itertools import product
from functools import reduce
from operator import and_

for n in range(5):
    for failures in product(range(16), repeat=n):
        common = reduce(and_, failures, 15)
        for i in range(4):
            assert bool(common & (1<<i)) == all(m & (1<<i) for m in failures)
print("69905 mask intersections")
