"""Check integer assembly against D1's rational generator, without saving tables."""
import argparse
import sys
from math import factorial, perm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import d1_anchors_2752 as model


def price(u, q, left, right, table, c, h):
    def term(b):
        return u**b * table[b].get((c, h), 0), (u-1)**b * perm(b, c)

    n, d = term(right)
    if left and c <= left < right:
        x, y = term(left)
        n, d = (right-q)*x*d + (q-left)*n*y, (right-left)*y*d
    n *= (1 << 64) * (u-1)**q * perm(q, c)
    d *= u**q
    z = (n+d-1)//d
    assert (z-1)*d < n <= z*d
    return z


def verify(u, j, q, table, amp):
    x = model.moment(u, q, j, amp, table)
    left = max((b for b in table if b < q), default=0)
    right = min(b for b in table if b >= q)
    total = packed = count = 0
    lane = 1 << 640
    for c in range(q+1):
        for h in range(min(3, c)+1):
            z = price(u, q, left, right, table, c, h)
            assert z == model.scaled_cost(u, q, left, right, table, c, h)
            total += z
            packed += z*(1+8*lane)**h*(1+2*lane)**(c-h)*(1+lane)**(q-c)
            count += 1
    assert (1+total)*9**q < lane
    rate = model.degree(u, j+1)
    for d in range(q+1):
        n = factorial(d)*(packed % lane)*rate.numerator**d*amp.numerator
        b = (1 << 320)*rate.denominator**d*amp.denominator
        v = (x >> (352*(q-d))) % (1 << 352)
        assert (v-1)*b < n <= v*b
        packed //= lane
    assert not packed
    return count


def replay(real):
    rows = classes = digits = 0
    for k in range(3):
        u = 16 << k
        loads = model.pooled_loads(k)
        amp = model.amplitude(k)
        for j in range(8, 28):
            def sample(b):
                return {(c, h): (c+1)*(h+j)*(1 << (128-b))
                        for c in range(b+1) for h in range(min(3, c)+1)}
            table = {b: model.charges(u, b, j) if real else sample(b)
                     for b in [28, *model.plan()[27*k+j-1]]}
            for q in range(4, 29):
                classes += verify(u, j, q, table, amp*loads[q])
                rows += 1
                digits += q+1
    print("actual" if real else "synthetic", rows, classes, digits)
    assert (rows, classes, digits) == (1500, 93000, 25500)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--real', action='store_true', help='recompute all 129 anchors')
    replay(parser.parse_args().real)
