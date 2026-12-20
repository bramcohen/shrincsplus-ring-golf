"""Check the selected witness cannot change an old helper's spot rate."""
from collections import defaultdict
from fractions import Fraction as F

count = 0
for start in (0, 1, 1024, 2048):
    for n in range(1, 15):
        hits = defaultdict(list)
        for b in range(1 << n):
            hits[((start << n)+b) % 2049].append(b)
        for y, bs in hits.items():
            first = ((start << n)+bs[0]) % 2049
            last = ((start << n)+bs[-1]) % 2049
            assert first == y == last
            assert F(len(bs), 1 << n) <= F(1, 1 << min(11, n))
            count += 1
print(count, "selected endpoint witnesses checked")
