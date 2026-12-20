"""Replay clipped trails on the latest occupied grid with floor-rounded gap."""
from itertools import product

count = 0
for length, height, gap in product((1, 2), range(1, 4), range(5)):
    width = length << height
    stop = width-gap

    def bounds(z, h):
        j, x = z
        u = 1 << (h-j-1)
        return max(0, (2*x-1)*u), min(length << h, (2*x+1)*u)

    def visit(prev, r, xs):
        global count
        if r == stop and xs:
            h = max(j+1 for j, _ in xs)
            d = gap >> (height-h)
            l, y = -1, 0
            for z in xs:
                a, b = bounds(z, h)
                assert y+d < length << h
                assert l < a <= y+d and y < b
                l, y = y+d, b
            assert length << h <= y+d
            count += 1
            return
        for j in range(height):
            for x in range((length << j)+1):
                a, b = bounds((j, x), height)
                if prev < a <= r+gap and r < min(stop, b):
                    visit(r+gap, min(stop, b), xs+[(j, x)])

    visit(-1, 0, [])
print(count, "rescaled forest trails checked")
