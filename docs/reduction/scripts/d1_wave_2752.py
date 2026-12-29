"""Check the eight wave roots and the packed diagonal formula."""
from math import comb

N = 2**128 - 59


def root(s):
    lo, hi = 0, N
    while hi-lo > 1:
        mid = (lo + hi) // 2
        if mid**8 << s >= N**8:
            hi = mid
        else:
            lo = mid
    return hi


U = tuple(root(s) for s in range(8))


def vertex(m):
    d, s = divmod(m, 8)
    return (U[s] + (1 << d) - 1) >> d


def packed(entry, a, e):
    u = max(x.bit_length() for row in entry for x in row)
    w = u + 385
    base = 1 << w
    left = [(1+base)**i for i in range(29)]
    right = [sum(comb(j, l) * vertex(max(0, 4-a)*l*e) << (w*l)
                 for l in range(j+1)) for j in range(29)]
    for h in range(29):
        v = sum(entry[h-j][j] * left[h-j] * right[j] <<
                ((h-j)*a + j*max(0, a-4)) for j in range(h+1))
        assert v < 1 << (w*(h+1))
        yield [(v >> (w*r)) % base for r in range(h+1)]


def direct(entry, a, e, h, r):
    return sum((entry[h-j][j] << ((h-j)*a + j*max(0, a-4))) *
               sum(comb(h-j, r-l)*comb(j, l)*vertex(max(0, 4-a)*l*e)
                   for l in range(r+1)) for j in range(h+1))


def main():
    for m in range(897):
        assert ((vertex(m)-1)**8 << m) < N**8 <= (vertex(m)**8 << m)
    # Exercise carries at the maximum entry and on an asymmetric triangle.
    for entry in ([[2**200-1]*29]*29,
                  [[(1 << (i+3*j)) + i for j in range(29)] for i in range(29)]):
        for a in range(9):
            for e in (4, 6, 7, 8):
                for h, fields in enumerate(packed(entry, a, e)):
                    assert fields == [direct(entry, a, e, h, r) for r in range(h+1)]
    print(U)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
