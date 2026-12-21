"""Count reachable secondary slots by generation, including wrapped intervals."""
from random import Random

rng = Random(2754)
for _ in range(4000):
    y = rng.randrange(2049)
    j, i = rng.randrange(11), rng.randrange(10)
    k = rng.randrange((1 << j)+1)
    length = rng.randrange(1, 9)
    n = 11+i-j
    span = 1 << n
    width = (length << i)+1
    start = ((2*k-1)*(1 << (10-j+i)) - (y << i) - 1024) % 2049
    count = sum(((y << i) + 1024 + x - span*(1024+k)) % 2049 < span
                for x in range(width))
    if width <= 2049 and span < 2049:
        got = min(max(0, width-start), span) + min(width, max(0, start+span-2049))
        assert got == count
    if span >= 2049:
        assert count == width
    price = 2048 >> min(11, n)
    cut = rng.randrange(32)
    direct = sum(max(0, (price if (x-start) % 2049 < span else 0)-cut)
                 for x in range(width))
    assert direct == count*max(0, price-cut)
print("4000 layer counts and excess payments checked")

for _ in range(5000):
    generation, height = rng.randrange(11), rng.randrange(1, 11)
    counts = [rng.randrange(50) for _ in range(height)]
    cap = rng.randrange(1, 29)
    rates = [2048 >> min(11, 11+i-generation) for i in range(height)]
    stop = next((i for i in range(height)
                 if sum(counts[:i+1]) >= cap or i >= generation), height)
    threshold = rates[stop] if stop < height else 0
    used = sum(counts[:stop])
    prefix = sum(counts[i]*rates[i] for i in range(stop))
    charge = prefix + (cap-used)*threshold
    assert charge == cap*threshold + sum(n*max(0, r-threshold) for n, r in zip(counts, rates))
print("5000 threshold cutoffs checked")
