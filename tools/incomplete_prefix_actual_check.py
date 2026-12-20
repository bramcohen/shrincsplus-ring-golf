"""Test combining observations with layouts at unit weight."""
from itertools import product

count = 0
for a, b, c in product(range(1, 6), repeat=3):
    runs = list(product(range(a), range(b), range(c)))
    keys = {(x, y) for x, y, _ in runs}
    layouts = {z for _, _, z in runs}
    assert len(keys)*len(layouts) == len(runs)
    for x, y, z in runs:
        assert sum((key == (x, y) and d == z) for key in keys for d in layouts) == 1
        count += 1
print(count, "unit-weight covers checked")
