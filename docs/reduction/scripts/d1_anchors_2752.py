"""Reproduce the date 9 through 28 anchor and moment estimates for D1."""
import argparse
import hashlib
import sys
from ast import literal_eval
from fractions import Fraction
from functools import cache
from math import factorial, perm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
from d1_single_moments import amplitude, pooled_loads
from d1_slices import compute, masses, words, ceildiv


@cache
def plan():
    source = (ROOT / 'src/Uniform2754IncompleteD1AnchorPlan.lean').read_text()
    extras = literal_eval(source.split('def extras')[1].split(':=')[1].split('def plan')[0].strip())
    assert len(extras) == 81
    assert all(xs == sorted(set(xs)) and all(4 <= x < 28 for x in xs) for xs in extras)
    return extras


@cache
def seed(u, b):
    return list(masses(u, b, list(words())))


def charges(u, b, j):
    output = compute(u, b, j, None, seed(u, b), range(b+1))
    assert all(0 <= h <= min(c, 3) and c <= b for c, h in output)
    return {z: ceildiv(v, factorial(b)) for z, v in output.items() if v}


@cache
def basis(u, q, c):
    return Fraction(u-1, u)**q * perm(q, c)


def scaled_cost(u, q, left, right, table, c, h):
    def normalized(b):
        return table[b].get((c, h), 0) / basis(u, b, c)

    y = normalized(right)
    if left and c <= left:
        y = ((right-q)*normalized(left) + (q-left)*y) / (right-left)
    x = (1 << 64) * basis(u, q, c) * y
    return ceildiv(x.numerator, x.denominator)


def degree(u, t):
    n = 1 << max(t, 11)
    hits = (u*n+2048)//2049 - n//2049
    return max(Fraction(1, 2048), Fraction(hits, n*(u-1)))


LANE = 1 << 640


@cache
def profile(q, c, h):
    return (1+8*LANE)**h * (1+2*LANE)**(c-h) * (1+LANE)**(q-c)


def moment(u, q, j, amp, table):
    left = max((b for b in table if b < q), default=0)
    right = min(b for b in table if q <= b)
    rate = degree(u, j+1)
    total = poly = word = 0
    for c in range(q+1):
        for h in range(min(3, c)+1):
            cost = scaled_cost(u, q, left, right, table, c, h)
            total += cost
            poly += cost*profile(q, c, h)
    assert (1+total)*9**q < LANE
    for d in range(q+1):
        x = factorial(d)*(poly % LANE)*rate**d*amp / (1 << 320)
        v = ceildiv(x.numerator, x.denominator)
        assert 0 <= v < 1 << 352
        word = (word << 352) + v
        poly //= LANE
    assert not poly
    return word


def replay(dates):
    anchors, moments = hashlib.sha256(), hashlib.sha256()
    runs = entries = fields = 0
    for k in range(3):
        u = 16 << k
        amp = amplitude(k)
        loads = pooled_loads(k)
        for t in dates:
            j = t-1
            table = {}
            for b in [28, *plan()[27*k+j-1]]:
                table[b] = charges(u, b, j)
                for (c, h), x in sorted(table[b].items()):
                    anchors.update(f'{u} {j} {b} {c} {h} {x}\n'.encode())
                    entries += 1
                runs += 1
            for q in range(4, 29):
                word = moment(u, q, j, amp*loads[q], table)
                moments.update(f'{u} {j} {q} {word:x}\n'.encode())
                fields += q+1
            print('width', u, 'date', t, 'runs', runs, flush=True)
    print('anchors', runs, entries, anchors.hexdigest())
    print('moments', fields, moments.hexdigest())
    if dates == list(range(9, 29)):
        assert (runs, entries, fields) == (129, 9134, 25500)
        assert anchors.hexdigest() == '712a4c60155e6a295991c27b3d8100c2eec83bfb1008acd20c0663eeefaa040c'
        assert moments.hexdigest() == 'b6ff1d972b60a9894927e93f3e2b5b400c4f7bffa37d511f5581afae4d7d3600'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dates', nargs='*', type=int)
    args = parser.parse_args()
    if any(not 9 <= t <= 28 for t in args.dates):
        parser.error("dates must be between 9 and 28")
    replay(args.dates or list(range(9, 29)))
