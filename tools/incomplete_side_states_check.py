"""Compare two-side degree and flag prices by forward and backward scans."""
from collections import defaultdict
from random import Random


def transitions(tile, state, flags):
    _, _, base, marked, bit = tile
    if flags:
        yield state, base
        if bit & state == 0:
            yield state | bit, marked
    else:
        yield state, base
        yield state+1, 1


def forward(tiles, gap, stop, flags, initial):
    active = {(-1, 0, s): v for s, v in initial.items()}
    out = defaultdict(int)
    while active:
        following = defaultdict(int)
        for (a, r, state), cost in active.items():
            if r == stop:
                out[state] += cost
            for tile in tiles:
                x, end = tile[:2]
                if a < x <= r+gap and r < end <= stop:
                    for s, v in transitions(tile, state, flags):
                        following[r+gap, end, s] += cost*v
        active = following
    return out


def backward(tiles, gap, stop, flags, last):
    arcs = defaultdict(list)

    def value(r, a, state):
        if r == stop:
            return last.get(state, 0)
        return sum(w for x, w in arcs[r, state] if x >= a)

    for r in reversed(range(stop)):
        for tile in tiles:
            x, end = tile[:2]
            if x <= r+gap and r < end <= stop:
                for state in last:
                    weight = sum(v*value(end, r+gap+1, s)
                                 for s, v in transitions(tile, state, flags))
                    if weight:
                        arcs[r, state].append((x, weight))
    return {s: value(0, 0, s) for s in last}


rng = Random(2754)
for flags in [True, False]:
    positive = 0
    for _ in range(300):
        limit = 16
        gap = rng.randrange(1, 6)
        y = rng.randrange(limit-gap+1)
        stop = limit-y-gap
        tiles = [(rng.randrange(r), r, rng.randrange(4), rng.randrange(4), 1 << rng.randrange(4))
                 for r in rng.choices(range(1, limit+1), k=50)]
        other = [(limit-r, limit-l, *rest) for l, r, *rest in tiles]
        end = forward(other, gap, stop, flags, forward(tiles, gap-1, y, flags, {0: 1}))
        degree = rng.randrange(7)
        last = {i: int(i in (5, 10, 15) if flags else i == degree)
                for i in range(16 if flags else degree+1)}
        exact = sum(last.get(s, 0)*v for s, v in end.items())
        right = backward(other, gap, stop, flags, last)
        assert exact == backward(tiles, gap-1, y, flags, right)[0]
        positive += exact > 0
    assert positive > 40
    print(f"300 {'flag' if flags else 'degree'} comparisons passed, {positive} positive")
