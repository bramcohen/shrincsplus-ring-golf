"""Pack old and tagged word choices, then read them without losing order."""
from itertools import product


def pack(xs, ys):
    q = ()
    for x in reversed(xs):
        q = (x, q)
    for tag, y in reversed(ys):
        q = (tag, (y, q))
    return q


count = 0
for n in range(6):
    for k in range(6-n):
        seen = set()
        for xs in product(range(3), repeat=k):
            for ys in product(list(product(range(2), range(3))), repeat=n):
                q = pack(xs, ys)
                assert q not in seen
                seen.add(q)
                for tag, y in ys:
                    assert q[0] == tag and q[1][0] == y
                    q = q[1][1]
                for x in xs:
                    assert q[0] == x
                    q = q[1]
                assert q == ()
                count += 1
print(count, "packed histories")
