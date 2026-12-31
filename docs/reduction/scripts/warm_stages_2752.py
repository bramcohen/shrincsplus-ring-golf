"""Count the shared terminal walk and check the 104 warm caps at cut 26."""
from collections import Counter
from math import comb, ceil
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeFourReceipt import direct_prices
from Uniform2754WorkerThreeSixInputs import WIDTHS, deck, weight, scale
from Uniform2754WorkerThreeSixPrefix import settings
from Uniform2754WorkerThreeWalk import terms
from Uniform2754WorkerThreeWalkSum import read_prices, check_logs


def triangle(n):
    return comb(n + 2, 2) if n >= 0 else 0


def tags(n, g):
    return g if n else 1


def widths_at(q, b, envelope):
    if b >= 5:
        return 1
    if not envelope:
        return 3
    return 1 + int(b < (3 if q >= 24 else 4))


def envelope_caps(caps):
    def ratio(u, b):
        d, m = scale(u, b)
        e, t = scale(16, b)
        return Fraction(t*d, e*m)

    assert [ratio(32,b) for b in range(2,5)] == [
        Fraction(31,30), Fraction(961,945), Fraction(14911,14895)]
    assert [ratio(64,b) for b in range(2,5)] == [
        Fraction(21,20), Fraction(651,635), Fraction(10101,10085)]
    extra = [0,0]
    for q, row in caps.items():
        for i,(u,start) in enumerate(((32, 3 if q >= 24 else 4),(64,2))):
            r = max(ratio(u,b) for b in range(start,5))
            extra[i] += ceil((r**q-1) * row[i+1])
    print("envelope extras", extra, "room", 6574817553-sum(extra))
    assert sum(extra) == 5984813831


def sizes(q, envelope=False):
    """Multiplicities of matrix shapes, excluding terminal fees and prefix generation."""
    sizes = Counter()

    def add(which, groups, rows, columns):
        if groups and rows and columns:
            sizes[which, rows, columns] += groups

    for c in range(q + 1):
        # c = k + e + l in the inner sum, c = k in the outer.
        for x in range(q - c + 1):
            n = q - c - x
            young = tags(x, 2) * (1 + 2*n)
            # First block: no ordinary continuation and e = 0 at widths 16 and 32.
            for early in (False, True):
                count = young * (1 if early else 2)
                add("outer", count, 1, triangle(n) if early else n + 1)
                for wide in (False, True):
                    rows = sum((r+1 if early else 1) for r in range(c+1) if (r > 5) == wide)
                    add("inner", count, rows, 2*c+1 + (2*c if wide else 4*c))
            for b in range(2, 7):
                widths = widths_at(q,b,envelope)
                gy, gz = (2 if b == 2 else 4), (2 if b <= 3 else 4)
                ordinary = tags(x, 4) * (1 + gy*n) * widths
                start = young * widths
                for wide in (False, True):
                    rset = [r for r in range(c+1) if (r > 5) == wide]
                    rows = sum(r+1 for r in rset)
                    due = sum(max(0, r-1) for r in rset)
                    # At shared starting keys form start and the omitted empty h=0 piece.
                    add("inner", start, rows, 2*c+1 + (2*c if wide else 4*c))
                    add("inner", start, rows, 2*c+1)
                    add("inner", ordinary-start, rows, (4*c+1)*(1 if wide else 2))
                    add("inner", ordinary, due, 2*c if wide else 4*c)
                add("outer", 3*young, 1, triangle(n))
                for y in range(n+1):
                    groups = widths * tags(x, 4) * tags(y, gy)
                    for step in (0, 2):
                        add("outer", groups, 1 + gz*(n-y), triangle(n-step))
    return sizes


def summary(lo, hi, envelope=False):
    shapes = sum((sizes(q,envelope) for q in range(lo, hi+1)), Counter())
    for kind in ("inner", "outer"):
        data = [(r, c, g) for (s, r, c), g in shapes.items() if s == kind]
        print(lo, hi, kind, "products", sum(g for r,c,g in data),
              "digits", sum(r*c*g for r,c,g in data), "max", max(r*c for r,c,g in data))

    if lo == 3 and hi == 28:
        print("vectors", sum(c*g for (_,r,c),g in shapes.items()),
              "outputs", sum(r*g for (_,r,c),g in shapes.items()))


def matrix_digits(envelope=False):
    # Share within one load and block. Recount every starting outer row.
    inner = starts = ordinary = 0
    for q in range(3, 29):
        for c in range(q+1):
            for x in range(q-c+1):
                n = q-c-x
                starts += tags(x, 2)*(1+2*n)*(16*triangle(n)+2*(n+1))
            for r in range(c+1):
                h = 1 if r > 5 else 2
                a = 2*c+1 + 2*c*h
                inner += (2+r+1)*a
                inner += 5*((r+1)*(a + 2*c+1 + (4*c+1)*h) + max(r-1, 0)*2*c*h)
        for n in range(q+1):
            for b in range(2, 7):
                gy, gz = (2 if b == 2 else 4), (2 if b <= 3 else 4)
                ordinary += (widths_at(q,b,envelope)*(1+gz*n+gy*(n+gz*comb(n, 2))) *
                             (triangle(n)+triangle(n-2)))
    print("shared inner, starting outer, ordinary outer, total", inner, starts, ordinary,
          inner+starts+ordinary)


def packed(matrix, vector, shared=False):
    """Integer sample of the variable column scale test, with exact reference dots."""
    w = 91
    n = len(vector)
    assert 0 < n <= 435 and all(len(row) == n for row in matrix)

    def up(x, d):
        return x << d if d >= 0 else -(-x >> -d)

    exps = [x.bit_length() for x in vector]
    if shared:
        shift = [max(col).bit_length() for col in zip(*matrix)]
        # Fold J into every F_i. G_j increases by the same J, leaving X unchanged.
        common = max(e+s for e,s in zip(exps,shift))
        exps = [common-s for s in shift]
    v = sum(up(x, w-e) << (192*(n-1-i)) for i,(x,e) in enumerate(zip(vector,exps)))
    a = 0
    scales = []
    for j, row in enumerate(matrix):
        y = [x << e if shared or value else 0 for x,e,value in zip(row,exps,vector)]
        g = max(y).bit_length()
        scales.append(g)
        a += sum(up(x,w-g) << (192*(j*n+i)) for i,x in enumerate(y))
    z = a*v
    for j, (row,g) in enumerate(zip(matrix,scales)):
        exact = sum(x*y for x,y in zip(row,vector)) << (2*w)
        bound = ((z >> (192*((j+1)*n-1))) % (1 << 192)) << g
        assert exact <= bound
        assert (bound-exact) << w <= (3*n << (2*w+g))
        if not shared:
            assert (bound-exact) << w <= 12*n*exact


def support():
    tests = 0
    for a in range(1, 5):
        for c in (0, 1, 2, 5, 6, 9, 28):
            for r in sorted({0, 1, 2, 5, 6, c}):
                if r > c:
                    continue
                for e in sorted({0, min(1, r), r//2, r}):
                    for i, j in ((0, 0), (0, 1), (1, 1)):
                        row = terms(a, c-r, e, r-e, i, j)
                        if (a <= 2 and e) or (i and e < 2) or (a < 4 and i):
                            assert not row
                        assert all(s <= c and (s < c or (not t and not i)) and
                                   (not i or t >= 2) for h,s,t,v in row)
                        if r > 5:
                            for h,s,t,v in row:
                                if j or t >= 2:
                                    assert (1-h,s,t,v) in row
                        tests += 1
    print("sampled rank rows", tests)
    for n in (1, 3, 41, 435):
        rows = [[(i+j) << ((i*19+j*37) % 470) for i in range(n)] for j in range(6)]
        rows.append([0]*n)
        packed(rows, [0]*n)
        packed(rows, [(i%7) << ((i*23) % 638) for i in range(n)])
        packed(rows, [(i%7) << ((i*23) % 638) for i in range(n)], True)
    print("packed test rows", 84)


def receipts(files):
    direct, _ = direct_prices()
    caps, _ = read_prices()
    assert all(scale(u,b) == (4096,1) for b in (5,6,7) for u in WIDTHS)
    data = []
    for q in range(3,29):
        data.append((direct[q-1], *caps[q]))
        for u in WIDTHS:
            assert weight(u,q) > 0 and min(settings(u,q)) >= 0
            for b in range(1,8):
                assert deck(u,1,q) % deck(u,b,q) == 0
    assert sum(sum(row[1:]) for row in data) == 103713903664
    assert sum(map(sum,data)) == 1062628088447
    print("caps", len(data)*4, "decimal bytes", len(str([x for row in data for x in row])))
    if files:
        check_logs(list(map(Path,files)), caps)
    envelope_caps(caps)
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1:] in (["--shapes"], ["--envelope"]):
        for (_, r, c), g in sum((sizes(q,sys.argv[1] == "--envelope") for q in range(3, 29)), Counter()).items():
            print(r, c, g)
        sys.exit()
    if sys.argv[1:] == ["--caps"]:
        for q, row in enumerate(receipts([]), 3):
            print(q, *row)
        sys.exit()
    receipts(sys.argv[1:])
    for pair in ((3,12),(13,19),(20,28),(3,28)):
        summary(*pair)
    matrix_digits()
    print("width envelope")
    summary(3,28,True)
    matrix_digits(True)
    support()
