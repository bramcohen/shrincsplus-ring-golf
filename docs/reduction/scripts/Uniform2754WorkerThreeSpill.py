"""Cross-check the prefix carry by grouping on total arrivals."""
import sys
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixInputs import WIDTHS
from Uniform2754WorkerThreeSixPrefix import (
    A,
    advance,
    boot,
    cube,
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
def top(u, b, l, n, j):
    return max(
        sum(
            v
            for (k, f), v in cube(u, b, l + n, n, t).items()
            if k == j and (not f or j < l + n)
        )
        for t in range(n + 1)
    )


def grouped(u, b, q, w, old, j):
    gross = Counter()
    for state in marks(q):
        gross[state[0]] += w[state]
    projection = spill = 0
    for l in range(q + 1):
        for n, c in enumerate(coefficients(q - l)):
            if n >= 26 or j > l + n:
                continue
            x = c * top(u, b, l, n, j)
            projection += old[l] * x
            if l + n > 9:
                spill += gross[l] * x
    return projection, spill


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    digest = sha256()
    for q in range(9, 13):
        count = nonzero = changed = 0
        for width in WIDTHS:
            e, t = settings(width, q)
            w, old = boot(width, q, e, t)
            for r in range(6):
                u, b = (width, 1) if r == 0 else (16, 7)
                actual = transfer(q, u, b, w, old)
                for j in range(q + 1):
                    a, s = grouped(u, b, q, w, old, j)
                    price = -(-a // A) - (-s // A)
                    assert actual[j] == price
                    changed += price != -(-(a + s) // A)
                    nonzero += s > 0
                    count += 1
                    digest.update(
                        f"{q} {width} {r} {j} {a:x} {s:x} {price:x}\n".encode("ascii")
                    )
                w, old = advance(width, q, r, t, w, old)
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
    print("transfers", digest.hexdigest())


if __name__ == "__main__":
    main()
