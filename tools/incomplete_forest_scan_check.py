"""Check the reverse endpoint scan against direct summation of the allowed moves."""
from collections import defaultdict

# A child reads the difference between successive right endpoints.
from functools import cache

def verify(width, gap, h, arcs, buckets):
    @cache
    def direct(c, l, y, need):
        if c == 0:
            return int(y + gap >= width and not need)
        if y + gap >= width:
            return 0
        return sum((1 + i*17)*direct(c-1, y+gap, b, need and i+1 != h)
                   for a, b, i in arcs if l < a <= y+gap and y < b)

    @cache
    def scan(c, y, need, k):
        if c == 0:
            return int(y + gap >= width and not need)
        if y + gap >= width or not k:
            return 0
        a = y + gap + 1 - k
        return scan(c, y, need, k-1) + sum(
            (1+i*17)*scan(c-1, b, need and i+1 != h, b-y)
            for b, i in buckets.get(a, []) if y < b)

    for c in range(9):
        assert direct(c, -1, 0, True) == scan(c, 0, True, gap+1)


cases = 0
for length in range(1, 5):
    for h in range(1, 6):
        width = length << h
        buckets = defaultdict(list)
        arcs = []
        for i in range(h):
            u = 1 << (h-i-1)
            for x in range((length << i)+1):
                a, b = max(0, (2*x-1)*u), min(width, (2*x+1)*u)
                arcs.append((a, b, i))
                buckets[a].append((b, i))
        assert all(len(v) == 1 for a, v in buckets.items() if a)
        assert len(buckets[0]) == h
        for gap in range(min(4, width)):
            verify(width, gap, h, arcs, buckets)
            for y in range(width+1):
                subtotal = 0
                for a in range(y+gap, -1, -1):
                    if y+gap < width:
                        subtotal += sum(b*(i+1) for b, i in buckets.get(a, []) if y < b)
                    direct = sum(b*(i+1) for l, b, i in arcs if
                                 y+gap < width and a-1 < l <= y+gap and y < b)
                    assert subtotal == direct
                    cases += 1
print(cases, "left endpoint thresholds checked")
