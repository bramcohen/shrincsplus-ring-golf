"""Project clipped trails to spot sets and check cardinality and uniqueness."""
from itertools import product

count = 0
for length, height, gap in product((1, 2), range(1, 4), range(3)):
    width = length << height
    stop = width-gap
    arcs = {}
    for j in range(height):
        u = 1 << (height-j-1)
        for x in range((length << j)+1):
            arcs[j, x] = max(0, (2*x-1)*u), min(stop, (2*x+1)*u)
    seen = set()

    def visit(prev, r, xs):
        if r == stop:
            spots = frozenset(xs)
            assert len(spots) == len(xs)
            assert spots not in seen
            seen.add(spots)
            return
        for z, (a, b) in arcs.items():
            if prev < a <= r+gap and r < b:
                visit(r+gap, b, xs+[z])

    visit(-1, 0, [])
    count += len(seen)
print(count, "clipped trail projections checked")
