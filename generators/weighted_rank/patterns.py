"""Enumerate the rank patterns of a four-position bank."""


def shape(L, R, run, t):
    """Split the live marks, or keep them all and test every old lane."""
    bit = 1 << t
    for i in range(1 << len(L)):
        a = tuple((x for l, x in enumerate(L) if i >> l & 1))
        b = R + tuple((x for l, x in enumerate(L) if not i >> l & 1))
        yield (a, b, 0, (0, 0))
        yield (a, b + (bit,), 0, (1, 0))
        yield (a + (bit,), b, 0, (1, 0))
        if not a:
            yield ((bit,), b, 1, (1, 0))
    for k in [len(L)] if run else range(max(1, len(L)), 4):
        a = tuple((x + bit for x in L)) + (bit,) * (k - len(L))
        yield (a, R, 0, (k, run))
        yield (a, R, run + 1, (k, run))


def visit(L=(), R=(), run=0, t=0, seq=()):
    for a, b, r, p in shape(L, R, run, t):
        if p[1] == run and len(a) == p[0] and a and p[0] and all((x >> t for x in a)):
            yield (t + 1, True, tuple(sorted(a + b)), seq + (p,))
        if p == (0, 0):
            yield (t + 1, True, tuple(sorted(a + b)), seq + (p,))
        if t == 3:
            yield (4, False, tuple(sorted(a + b)), seq + (p,))
        else:
            yield from visit(a, b, r, t + 1, seq + (p,))

S = set(visit())
