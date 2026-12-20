"""Check normalization, overlapping covers and the explicit-size restriction."""
from fractions import Fraction
from itertools import product

for n in range(4, 29):
    atoms = list(product(range(n), range(3)))
    values = {x: Fraction(1, len(atoms)) for x in atoms}
    mass = lambda event: sum((values[x] for x in event), Fraction())
    events = {l: {x for x in atoms if sum(x) % l == 0} for l in (2, 3, 4)}
    for explicit in (set(), {2}, {2, 4}, set(events)):
        row = {}
        for l, event in events.items():
            if l in explicit:
                sizes = [{x for x in event if 2 + sum(x) % (n-1) == k} for k in range(n+1)]
                assert not sizes[0] and not sizes[1]
                row[l] = sum(mass(s)/2 for s in sizes)
            else:
                row[l] = mass(event)/2
            assert 2*row[l] == mass(event)
        unit = Fraction(1, n+1)
        assert unit*mass(set.union(*events.values())) <= unit*2*sum(row.values())
print("100 mixed explicit/area covers")
