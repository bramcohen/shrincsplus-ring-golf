"""Check exact point probabilities from each fixed window start."""
from collections import Counter
from fractions import Fraction as F

count = 0
for start in (0, 1, 1024, 2048):
    for n in range(15):
        hits = Counter((start*(1 << n)+i) % 2049 for i in range(1 << n))
        assert sum(hits.values()) == 1 << n
        for target in range(2049):
            offset = (target-start*(1 << n)) % 2049
            wraps, rest = divmod(1 << n, 2049)
            assert F(hits[target], 1 << n) == F(wraps+(offset < rest), 1 << n)
            count += 1
print(count, "window endpoint rates checked")
