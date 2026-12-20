"""Classify helpers with at most one contact across all selected parts."""
from itertools import product

count = 0
for b in (28, 32):
    for first, last, terminal in product(range(3), range(3), range(2)):
        if b == 32 and first != last:
            continue
        steps = ([first] if b == 28 else []) + [last, terminal]
        if sum(bool(x) for x in steps) != 1:
            continue
        active = next(i for i, x in enumerate(steps) if x)
        assert (1, 3, 5)[steps[active]] == (1, 3, 5)[last or terminal or first]
        count += 1
print(count, "single-contact cases checked")
