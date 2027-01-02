"""Finite checks for ReaderProductAudit2752. Run in the pinned source tree."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, perm
from pathlib import Path
import runpy
import sys

sys.path.insert(0, str(Path.cwd()))
from generators import CandidateProduct as p, CandidateOrdinaryTables as o


def states(n, d):
    if d == 0:
        yield ()
        return
    for first in range(n + 1):
        for tail in states(n - first, d - 1):
            yield (first,) + tail


def rank(n, state):
    r = 0
    for d, z in zip(range(5, 1, -1), state):
        r += comb(n+d, d) - comb(n-z+d, d)
        n -= z
    return r + state[4]


def supported(j, s, c):
    k, x, y, h, w = s
    if k > 8 or min(s) < 0 or sum(s) > c:
        return False
    if j == 0:
        return k > 0 and x+y+h+w == 0
    if j == 1:
        return h+w == 0
    if j == 2:
        return w == 0
    return j in (3, 11) or w == 0 or sum(s) == c


def check_support():
    transitions = 0
    totals = {}
    for c in range(10):
        keys = set()
        rows = 0
        for i, s in enumerate(states(c, 5)):
            assert rank(c, s) == i
            k, x, y, h, w = s
            if supported(11, s, c):
                keys.add((k, x+y, h, w) if k < 4 else (k,))
                rows += 1
            # One representative per source and destination support rule.
            for j in (0, 1, 2, 3, 4, 10):
                if not supported(j, s, c):
                    continue
                for t, l in product(range(c-k-x-y-h+1), range(h+1)):
                    center = k+t+l
                    if center > 8:
                        continue
                    space = c-x-y-center
                    assert h-l <= space
                    ends = {0, space} if 3 <= j <= 9 else {h-l}
                    for a, b in states(center, 2):
                        for z in ends:
                            assert supported(j+1, (center-a-b, y+b, a, x, z), c)
                            transitions += 1
        assert i+1 == comb(c+5, 5)
        totals[c] = rows, len(keys)
    print("endpoint checks", transitions)
    print("terminal counts", [totals[c] for c in range(6, 10)])
    print("weighted by cells", [sum(totals[min(q, 9)][i] for q, _ in o.PRODUCT)
                                for i in range(2)])


def analytic(q, u, s):
    eta = F(40, 39*16*(u-1))
    tails = [min(1, F(perm(q-2, 2*i), 2**i*factorial(i))*eta**i)
             for i in range(4)] + [0]
    out = [F(0)] * 4
    for i in range(4):
        tau = q//2 if i == 3 else min(q//2, max(1, s//2)+i)
        chi = F(16*q, q+30*tau)
        b = 2 if chi >= 4 else 1 if chi >= 2 else 0
        delta = tails[i]-tails[i+1]
        out[b] += delta*(2-chi/2**b)
        out[b+1] += delta*(chi/2**b-1)
    return out


def clamp(r, h):
    return min(48, max(0, r+h)) if r else 0


def check_quota():
    rows = strict = 0
    for u, q in product((16, 32, 64), range(2, 29)):
        for s in range(q+1):
            weights = analytic(q, u, s)
            assert weights == analytic(q, u, 2*max(1, s//2)) == p.quota(q, u, s)
            assert min(weights) >= 0 and sum(weights) == 1
            rows += 1
    for r, v, h in product(range(49), range(4), range(-4, 16)):
        left = clamp(clamp(r, v), h)
        right = clamp(r, h+v)
        assert left <= right
        strict += left < right
    print("quota rows", rows, "strict clamps", strict)


def check_leaf():
    addresses = set()
    for idx in range(9*245):
        k, t, r = idx//245, idx//49 % 5, idx % 49
        a = t if k == 0 else 5+(k-1)*245+49*t+r if k < 4 else 740+(k-4)*49+r
        addresses.add(a)
        if a < 5:
            decoded = (0, a, 0)
        elif a < 740:
            decoded = ((a-5)//245+1, (a-5)//49 % 5, (a-5) % 49)
        else:
            decoded = ((a-740)//49+4, 0, (a-740) % 49)
        assert decoded == (k, 0 if k >= 4 else t, r if k else 0)
    assert addresses == set(range(985))
    print("leaf addresses", len(addresses))


def check_merge():
    m = runpy.run_path(str(Path("docs/reduction/scripts/ProductMerge2752.py").resolve()))
    b, p = m["b"], m["p"]
    B = 1 << 256
    cap = (1 << 188) - 1

    def pack(xs):
        return sum(x << (256*i) for i, x in enumerate(xs))

    def unpack(y):
        return [(y >> (256*i)) % B for i in range(48)]

    digits = [0, 1, 2**68-1, 2**68, 2**187, cap-1, cap]
    for a in range(7):
        for d in range(7):
            xs = [digits[(i+a) % 7] for i in range(48)]
            ys = [digits[(i//7+d) % 7] for i in range(48)]
            top, panel = m["join"]((max(xs), pack(xs)), (max(ys), pack(ys)))
            merged = list(map(max, xs, ys))
            assert unpack(panel) == merged
            assert top == max(merged)
            padded = b.pad_panel(top, panel)
            for h in range(-4, 16):
                shifted = unpack(padded >> (256*(4+h)))
                assert shifted == [([top]+merged)[min(48, max(0, r+h))] for r in range(1, 49)]
    for a in range(7):
        vals = [0, 1, 2**68-1, 2**68, 2**68+1, B-2**68-1, B-2**68]
        xs = [vals[(i+a) % len(vals)] for i in range(48)]
        rounded = ((pack(xs)+b.ROUND_68) >> 68) & b.OUT_PANEL_MASK
        assert unpack(rounded) == [-(-x//2**68) for x in xs]
    count = 0
    for h in range(29):
        for w in range(29-h):
            for f in range(29-h-w):
                dist = p.arrivals(h, w, f, True)
                assert sum(dist) == 79872**(h+w+f)
                count += 1
    print("join", 49*48, "padding", 49*20*48, "round", 7*48, "mass", count)


if __name__ == "__main__":
    check_support()
    check_quota()
    check_leaf()
    if "--merge" in sys.argv:
        check_merge()
