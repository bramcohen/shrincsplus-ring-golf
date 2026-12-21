"""Check backward cumulative prices against forward trail enumeration."""
from collections import defaultdict
from random import Random


def forward(tiles, gap, stop):
    states = {(-1, 0): 1}
    total = 0
    while states:
        following = defaultdict(int)
        for (lower, end), weight in states.items():
            if end == stop:
                total += weight
            for left, right, price in tiles:
                if lower < left <= end+gap and end < right <= stop:
                    following[end+gap, right] += weight*price
        states = following
    return total


def backward(tiles, gap, stop):
    table = defaultdict(int)
    incoming = defaultdict(list)
    for left, right, price in tiles:
        if right <= stop:
            for end in range(max(left-gap, 0), right):
                incoming[end, left].append((right, price))
    for end in range(stop-1, -1, -1):
        subtotal = 0
        for left in range(end+gap, -1, -1):
            for right, price in incoming[end, left]:
                tail = 1 if right == stop else table[right, end+gap+1]
                subtotal += price*tail
            table[end, left] = subtotal
    return 1 if stop == 0 else table[0, 0]


rng = Random(2754)
positive = 0
for _ in range(1500):
    stop = rng.randrange(33)
    gap = rng.randrange(9)
    tiles = [(rng.randrange(r), r, rng.randrange(10))
             for r in rng.choices(range(1, 36), k=rng.randrange(80))]
    value = forward(tiles, gap, stop)
    assert value == backward(tiles, gap, stop)
    positive += value > 0
assert positive > 300
print(f"1500 suffix tables passed, {positive} positive")
