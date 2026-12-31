"""Check paired upper ranks and optionally replay individual grouped bills."""
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGroupedPair2752 as G


def upper(c, n, t):
    # The sum of coefficients of each power product is below the radix.
    X = 1 << 256
    center = 15 + X
    rates = ((98 + 30*X, 40 + 24*X), (226 + 30*X, 104 + 24*X))
    low, high = (center**(c-n) * a**(n-t) * b**t for a, b in rates)
    gap = high - low
    for j in range(c+1):
        low, f = divmod(low, X)
        gap, g = divmod(gap, X)
        shift = 4*c + 4*n - 32
        yield G.align(f, shift), G.align(g, shift+1) if j < c else 0
    assert low == gap == 0


def verify(tags):
    triples = cells = 0
    for c in range(29):
        for n in range(min(c, 25)+1):
            prev = None
            for t in range(n+1):
                triples += 1
                row = list(upper(c, n, t))
                for j, (a, b) in enumerate(row):
                    x, y = tags[c, n, t, j]
                    assert x <= a and y <= b
                    if prev is not None:
                        assert a <= prev[j][0] and b <= prev[j][1]
                        u, v = tags[c, n, t-1, j]
                        assert x <= u and y <= v
                    cells += 1
                prev = row
    print("checked", triples, cells, flush=True)


def broaden(q, tags, h, cap, cut):
    out = dict(tags)
    for c in range(cut, q+1):
        for n in range(h, min(c, 25)+1):
            for t in range(n+1):
                for j, pair in enumerate(upper(c, n, min(t, cap))):
                    out[c, n, t, j] = pair
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--load", type=int, choices=range(3, 29))
    parser.add_argument("trials", nargs="*", help="h,cap,cut")
    args = parser.parse_args()
    source = G.sat.books()
    verify(source[2])
    if args.load is None:
        assert not args.trials
        return
    q = args.load
    panels = list(G.price_inputs(q))
    table = G.sat.terminal_inputs()
    for triple in args.trials:
        h, cap, cut = map(int, triple.split(","))
        assert min(h, cap, cut) >= 0
        tags = broaden(q, source[2], h, cap, cut)
        state = G.early(q, (*source[:2], tags, *source[3:]))
        col = G.grouped(q, state)
        n = G.contract(q, source[3], source[4], table, col, panels)
        print(q, triple, G.sat.up(10**6*n, G.X), flush=True)


if __name__ == "__main__":
    main()
