"""Exact shape counts for Ordered over total and thinning-only legal size domains."""


def counts(n, thin):
    # At fixed x, a, c, z and room, y+z before capping may range up to
    # n-x iff the cap binds. k=0 witnesses all such splits in this domain.
    old = new = 0
    for x in range(n+1):
        for a in range(n-x+1):
            for c in range((a if thin else n-x)+1):
                r = n-x-max(a, c)
                for z in range(r+1):
                    total = n-x if z == r else z
                    old += 2 * (1+(x > 0)) * (1+min(2, total))
                    if a >= c:
                        new += (1+(a > c)) * (1+(x > 0)) * (1+min(2, z))
    return old, new


def verify(n, thin):
    before, after = set(), set()
    for x in range(n+1):
        for y in range(n-x+1):
            for z in range(n-x-y+1):
                for a in range(n-x+1):
                    for c in range((a if thin else n-x)+1):
                        d = min(y+z, n-x-max(a, c))
                        for o in range(2):
                            for t in range(1+(x > 0)):
                                for u in range(1+(y > 0)+(z > 0)):
                                    before.add((a, c, x, d, t, u, o))
                                    after.add((a-c if a > c else 0, c, x, d,
                                               min(o, max(0, a-c)), min(t, x), min(u, d)))
    assert counts(n, thin) == (len(before), len(after))


if __name__ == '__main__':
    for n in range(9):
        for thin in (False, True):
            verify(n, thin)
    for n in range(3, 29):
        full, new = counts(n, False)
        thin, check = counts(n, True)
        assert check == new
        print(n, full, thin, new)
