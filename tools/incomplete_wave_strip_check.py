"""Count concatenated trajectories from consecutive earlier positions."""
from collections import Counter

count = 0
for m in range(13):
    for n in (0, 1, 2, 3, 5, 9, 17, 33, 65, 127):
        for base in (1, 2048):
            hist = Counter((t+(base << m)) % 2049 for t in range(n << m))
            assert max(hist.values(), default=0) <= ((n << m)+2048)//2049
            count += 1
print(count, "trajectory intervals checked")
