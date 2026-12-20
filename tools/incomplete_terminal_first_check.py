"""Check the first contact on the 2049-site ring for all reachable states."""
from itertools import product

for cut in (36, 40):
    states = {(d, d == 0, None, False) for d in range(2049)}
    for j in range(cut, 44):
        after = set()
        for d, center, first, active in states:
            for x, y in product(range(2), repeat=2):
                dest = (2*d+x-y) % 2049
                hit = d != 0 and (dest in (0, (1-2*y) % 2049)
                                  or (2*d+1-x-y) % 2049 == (1-2*y) % 2049)
                if hit:
                    assert not center and first is None
                seen = active or d == 0 or hit
                arrival = j if hit else first
                assert seen == (center or arrival is not None)
                after.add((dest, center, arrival, seen))
        states = after
    print(cut, len(states), "reachable terminal states")
