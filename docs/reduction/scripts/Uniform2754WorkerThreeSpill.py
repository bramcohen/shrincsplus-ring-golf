"""Cross-check the prefix carry by grouping on total arrivals."""
import argparse
import sys
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixInputs import WIDTHS
from Uniform2754WorkerThreeSixPrefix import (
    A,
    D,
    advance,
    boot,
    cube,
    degree_rows,
    dense,
    marks,
    settings,
    transfer,
)


@cache
def coefficients(n):
    """Coefficients of (1+4X)^min(n,2) (1+2X)^max(n-2,0)."""
    row = [1]
    for i in range(n):
        weight = 4 if i < 2 else 2
        row = [a + weight * b for a, b in zip(row + [0], [0] + row)]
    return row


@cache
def peaks(u, b, q, l, n):
    """Maximize each survivor coefficient over all late counts."""
    best = [0] * (l + n + 1)
    for t in range(n + 1):
        if q <= 12:
            row = cube(u, b, l + n, n, t)
        else:
            row = dense(u, b, q, l + n, n, t)
            if l + n == 28 and n in (0, 1, 7, 14, 24, 25) and t in (0, n // 2, n):
                assert row == cube(u, b, l + n, n, t)
        for j in range(len(best)):
            x = row[j, 0] + (row[j, 1] if j < l + n else 0)
            best[j] = max(best[j], x)
    return best


def grouped(u, b, q, w, old):
    gross = Counter()
    for state in marks(q):
        gross[state[0]] += w[state]
    projection = Counter()
    spill = Counter()
    for l in range(q + 1):
        for n, c in enumerate(coefficients(q - l)[:26]):
            for j, rate in enumerate(peaks(u, b, q, l, n)):
                projection[j] += old[l] * c * rate
                if l + n > 9:
                    spill[j] += gross[l] * c * rate
    return projection, spill


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loads", nargs="*", type=int, metavar="Q")
    loads = parser.parse_args().loads or range(9, 13)
    if len(set(loads)) != len(loads) or not all(9 <= q <= 28 for q in loads):
        parser.error("Choose distinct loads between nine and twenty-eight")
    digest = sha256()
    for q in loads:
        sizes = []
        count = nonzero = changed = 0
        for width in WIDTHS:
            e, t = settings(width, q)
            w, old = boot(width, q, e, t)
            largest = 0
            support = set(marks(q))
            for r in range(6):
                assert w.keys() <= support
                largest = max(largest, max(w[s] + old[s[0]] for s in support))
                assert largest < D
                u, b = (width, 1) if r == 0 else (16, 7)
                actual = transfer(q, u, b, w, old)
                projection, spill = grouped(u, b, q, w, old)
                for j in range(q + 1):
                    a, s = projection[j], spill[j]
                    price = -(-a // A) - (-s // A)
                    assert actual[j] == price
                    changed += price != -(-(a + s) // A)
                    nonzero += s > 0
                    count += 1
                    digest.update(
                        f"{q} {width} {r} {j} {a:x} {s:x} {price:x}\n".encode("ascii")
                    )
                w, old = advance(width, q, r, t, w, old)
            sizes.append(largest.bit_length())
        if q > 12:
            print("load", q, "prefix bits", *sizes)
        assert count == 18 * (q + 1)
        print(
            "load",
            q,
            "checks",
            count,
            "positive spill",
            nonzero,
            "combined rounding changes",
            changed,
            flush=True,
        )
        peaks.cache_clear()
        degree_rows.cache_clear()
        dense.cache_clear()
        marks.cache_clear()
    print("transfers", digest.hexdigest())


if __name__ == "__main__":
    main()
