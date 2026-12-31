"""Compare reference terminal vectors against the physical rank recurrence."""
from collections import Counter
from fractions import Fraction
from math import ceil, factorial
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeInteriorCheap as C


def ranks():
    text = (HERE.parents[2] / "src" / "Alias29ContactsRanks.lean").read_text()
    row = re.search(r"weights12 : List Nat := \[([0-9, ]+)\]", text)[1]
    weights = list(map(int, row.split(",")))
    assert len(weights) == 165 and sum(weights) == 255
    out = Counter()
    for i, n in enumerate(weights):
        a, b = divmod(i + (i >= 153), 14)
        out[a, b, 22-a-b] += n
    return +out


def counts():
    words = C.W.CH
    hist = ranks()
    center = list(words.columns(0, hist))
    outside = [x for s in (512, 513, 1024, 1025, 1536, 1537)
               for x in words.columns(s, hist)]
    result = [[0] * 5 for _ in range(13)]
    for target, mult in center:
        def masks(cols):
            out = Counter()
            for x, n in cols:
                out[words.mask(x, target)] += n
            return out

        inside, other = masks(center), masks(outside)
        finish = [[int(i == 15) for i in range(16)]]
        for _ in range(4):
            finish.append([sum(v * finish[-1][i | j] for j, v in other.items()
                               if i | j != i) for i in range(16)])
        a = [1] + [0] * 15
        for c in range(13):
            for h in range(5):
                result[c][h] += mult * sum(a[i] * finish[h][i] for i in range(16))
            b = [0] * 16
            for i, v in enumerate(a):
                for j, w in inside.items():
                    b[i | j] += v * w
            a = b
    return result


def main():
    rows = counts()
    assert rows == C.guard_counts(False)
    for g in range(18, 175):
        cells = [0] * 5
        for c, row in enumerate(rows):
            p = sum(Fraction(n * g**h, 1020**(1+c+h) * factorial(h) * 2048**h)
                    for h, n in enumerate(row))
            v = ceil(p * 2**200 / 16**max(0, c-4))
            i = min(4, c)
            cells[i] = max(cells[i], v)
        assert tuple((v, 0) for v in cells) == C.terminal(g, False)
        print(g, *cells)


if __name__ == "__main__":
    main()
