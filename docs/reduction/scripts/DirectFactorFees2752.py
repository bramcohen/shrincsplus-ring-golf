"""Check the normalized ticket factors and one-tick bias for grouped direct fees."""
from math import comb, factorial, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGroupedPair2752 as G


def order(x, shift):
    return x.bit_length() - shift if x else 0


def maxima(q, books):
    f = r = 0
    for k in range(q+1):
        for m in range(16 if k < 5 else 1):
            front = [left[k, m] for left, _ in books]
            for p, d, big, marks, items in G.left_sums(q, k, front):
                # The factor 2^(42p) from alignment is inside x.
                for y, x in items:
                    f = max(f, order(factorial(d)*x, 42*p+51*d-8*y))
    for _, rear in books:
        for row in rear.values():
            for (e, s, u), x in row.items():
                assert e >= s
                t = e-s
                r = max(r, order(factorial(t)*x, 51*t+48*s-8*u))
    return f, r


def bias(q, charge, last, table, grouped):
    X = G.X
    mask = X**(q+1)-1
    right = G.terminal(q, last, table, mask)
    low = [(8+X)**i for i in range(q+1)]
    medium = [(8+4*X)**i for i in range(q+1)]
    basis = [[low[d-l]*medium[l] for l in range(d+1)] for d in range(q+1)]
    result = 0
    ones = [(X**(i+1)-1)//(X-1) for i in range(q+1)]
    for k in range(q+1):
        for j in range(k+1):
            a = k-j
            scale = [(perm(a,s) << (2*(a-s))) * medium[a-s] for s in range(a+1)]
            # Every fine mask's left row is at most the single coarse row.
            left = G.left_rows(q, k, j, charge, grouped, [0], basis)
            fees = [sum(z*ones[s+p] for s,z in enumerate(scale)) for p in range(q-k+1)]
            for d in range(q-k+1):
                for b in range(min(d,25)+1):
                    h = j+b
                    p = d-b
                    lanes = right[h,b]
                    z = left[0,d] * (((lanes[0]+lanes[16])*fees[p]) & mask)
                    digit = (z >> (G.BITS*q)) & (X-1)
                    copies = 15 if k < 5 and h < 6 else 1
                    shift = 202+8*b+2*a+3*q-p
                    result += (copies*comb(d,b)*digit) << (512-shift)
    return result


def report(q, books, source, table, grouped):
    f, r = maxima(q, books)
    b = bias(q, source[3], source[4], table, grouped)
    print(q, f, r, 100+max(f,r), G.sat.up(2*b*10**12,G.X), hex(b), flush=True)


if __name__ == "__main__":
    import DirectOpenRanks2752 as ranks
    q = 22
    source = G.sat.books()
    table = G.sat.terminal_inputs()
    books = [G.sat.prepare(q, big, nonempty=True) for big in range(2)]
    tags = ranks.broaden(q, source[2], 0, 0, 7)
    grouped = G.grouped(q, G.early(q, (*source[:2], tags, *source[3:])))
    report(q, books, source, table, grouped)
