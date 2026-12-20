"""Count nonempty disjoint allocations to all failure masks by two methods."""
from itertools import product
from math import comb

def recurrence(n, k):
    if not k:
        return int(n == 0)
    return sum(comb(n, a) * recurrence(n-a, k-1) for a in range(1, n+1))

for mask in range(16):
    slots = [i for i in range(4) if mask & (1 << i)]
    for n in range(8):
        assert recurrence(n, len(slots)) == sum(
            len(set(xs)) == len(slots) for xs in product(slots, repeat=n))
print("128 failure-mask allocation counts")
