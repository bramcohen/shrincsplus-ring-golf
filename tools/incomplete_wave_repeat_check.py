"""Check the remaining cases against all nonempty support patterns."""
from itertools import product

counts = {}
for cut in (28, 32):
    for f, l, e in product(range(3), range(3), range(2)):
        if cut == 32 and f or not (f or l or e):
            continue
        repair = 2 in (f, l)
        repeat = bool((f and (l or e)) or (l and e))
        if not (repair or repeat):
            assert (f, l, e) in ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        key = 'repair' if repair else 'repeat' if repeat else 'single'
        counts[key] = counts.get(key, 0) + 1
print(counts)
