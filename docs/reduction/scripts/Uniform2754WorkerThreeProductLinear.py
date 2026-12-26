"""Reproduce the linear Product survivor rows by target-word inclusion and exclusion."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as W

# (book, first eligible outsider slot)
SHAPES = ((0, 4), (1, 3), (1, 2), (1, 1), (2, 0), (3, 0))
LIMIT = 28
BITS = 768
EXPECTED = "84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0"


def factors(shape):
    book, start = SHAPES[shape]
    words = W.words(book)
    size = words.total()
    assert size == W.BOOKS[book][1]
    result = Counter()
    for target, mult in words.items():
        low = W.losses(target, words)
        for mask in range(16):
            # On every date of mask, every signal must miss the fixed target.
            a, b = W.profile(low, mask, 0)
            c = d = 0
            for r in range(start, 4):
                # Entry follows from r+1. The reference entrant has denominator 32768 N.
                leaves, survive = W.profile(low, mask, r + 1)
                assert leaves % 2 == survive % 2 == 0
                visit = 0 if mask >> r & 1 else size
                send = low[mask & (1 << r)]
                c += leaves // 2 + 8 * (visit + send)
                d += survive // 2
            assert 0 <= a + b <= 16 * size and 0 <= c + d <= 24 * (4 - start) * size
            result[a, b, c, d] += mult * (-1) ** mask.bit_count()
    return [(v, *k) for k, v in result.items() if v]


def digest(rows):
    out = sha256()
    for key in sorted(rows):
        out.update((" ".join(map(str, (*key, *rows[key]))) + "\n").encode("ascii"))
    return out.hexdigest()


def denominator(shape, k, m):
    n = W.BOOKS[SHAPES[shape][0]][1]
    return n * (16 * n) ** k * (32768 * n) ** m


def survivors():
    rows = {}
    for shape in range(6):
        enc = {
            (k, m): 0
            for k in range(LIMIT + 1)
            for m in range(LIMIT + 1 - k if shape else 1)
        }
        for w, a, b, c, d in factors(shape):
            centers = w
            for k in range(LIMIT + 1):
                val = centers
                for m in range(LIMIT + 1 - k if shape else 1):
                    enc[k, m] += val
                    val = c * val + ((d * val) << BITS)
                centers = a * centers + ((b * centers) << BITS)
        # Signed arithmetic until the sums count complete labelled outcomes.
        for (k, m), num in enc.items():
            divis = denominator(shape, k, m)
            assert divis < 1 << BITS
            row = []
            for _ in range(k + m + 1):
                num, v = divmod(num, 1 << BITS)
                row.append(v)
            assert num == 0 and sum(row) <= divis
            rows[shape, k, m] = row
    assert len(rows) == 2204 and digest(rows) == EXPECTED
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    all_rows = survivors()
    print("Survivor rows", len(all_rows), digest(all_rows))
