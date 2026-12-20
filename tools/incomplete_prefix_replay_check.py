"""Check marked backward recursion against direct minimal-trail enumeration."""
from functools import cache
from itertools import combinations, product
from math import prod

count = 0
for length, h, d in product((1, 2), range(1, 4), range(3)):
    n = length << h
    arcs = {}
    for j in range(h):
        u = 1 << (h-1-j)
        for x in range((length << j)+1):
            arcs[j, x] = max(0, (2*x-1)*u), min(n, (2*x+1)*u)

    @cache
    def cost(c, r, l, y, need):
        if not c:
            return int(y+d >= n and not need and not r)
        if y+d >= n:
            return 0
        ans = 0
        for (j, x), (a, b) in arcs.items():
            if l < a <= y+d and y < b:
                late = need and j+1 != h
                ans += cost(c-1, r, y+d, b, late)
                if r:
                    ans += (2**j-1)*cost(c-1, r-1, y+d, b, late)
        return ans

    def walk(l, y, xs):
        if y+d >= n:
            if any(j+1 == h for j, x in xs):
                yield tuple(xs)
            return
        for z, (a, b) in arcs.items():
            if l < a <= y+d and y < b:
                yield from walk(y+d, b, xs+[z])

    paths = list(walk(-1, 0, []))
    for c in range(n+1):
        for r in range(c+2):
            assert cost(c, r, -1, 0, True) == sum(
                prod(2**j-1 for j, x in s) for xs in paths if len(xs) == c
                for s in combinations(xs, r))
            count += 1
print(count, "backward forest prices checked")
