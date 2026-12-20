"""Enumerate target prefix and guard suffix witnesses for both cuts."""
from itertools import product
count = 0
for b in (36,40):
    for target in product(range(2),repeat=46-b):
        prefix,guard = target[:44-b],target[44-b:]
        assert len(guard)==2 and prefix+guard==target
        for m in range(16):
            assert all((m >> i)&1 for i in range(4) if m & (1 << i))
            count += 1
print(count, "target and mask witnesses")
