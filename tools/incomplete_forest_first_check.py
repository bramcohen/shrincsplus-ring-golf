"""At level one and zero gap, every arc is required and has zero marker weight."""
from incomplete_forest_levels_check import keys

first = sorted(k for k in keys if k[1] == 1)
assert first == [(length, 1, 0) for length in range(1, 9)]
for length, _, gap in first:
    arcs = [(max(0, 2*x-1), min(length*2, 2*x+1)) for x in range(length+1)]
    l, y = -1, 0
    for i, (a, b) in enumerate(arcs):
        possible = [j for j, (u, v) in enumerate(arcs) if l < u <= y+gap and y < v]
        assert possible == [i] and y == a
        l, y = y+gap, b
    assert y == 2*length
print(len(first), "first-level keys checked")
