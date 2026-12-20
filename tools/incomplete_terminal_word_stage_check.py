"""Check stage metadata for all small incoming, arrival and repair allocations."""
from itertools import product
count = 0
for n in range(6):
    for xs in product(range(6), repeat=n):
        k = {i for i,x in enumerate(xs) if x < 2}
        v = {i for i,x in enumerate(xs) if 2 <= x < 4}
        h = {i for i,x in enumerate(xs) if x == 4}
        s = set(range(n)) - k
        live = {i for i,x in enumerate(xs) if x in (1,3)}
        rest = s-v-h
        assert h <= s-v and v <= s
        assert len(live) <= len(k)+len(v)
        assert live.isdisjoint(rest)
        assert len(rest)+len(k)+len(v) <= n
        count += 1
print(count, "word stage allocations")
