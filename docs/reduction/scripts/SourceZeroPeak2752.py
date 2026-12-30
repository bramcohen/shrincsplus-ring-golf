"""Check the two separate front lanes and rear maximum at native precision."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetainSat2752 as sat


def front():
    reference = {}
    checks = 0
    for (key, a), (other, b) in zip(sat.triples(16, 7, 0), sat.triples(16, 7, 2), strict=True):
        assert key == other
        q, n, t, j = key
        d = 1445 * (16 * 1445)**q << (12 * n)
        for m in range(16):
            x = sat.up(max(0, a[m]) << 500, d)
            y = sat.up(max(0, b[m] - a[m]) << 500, 2 * d) if j < q else 0
            if t == 0:
                reference[q, n, j, m] = x, y
            else:
                first, second = reference[q, n, j, m]
                assert x <= first and y <= second, (key, m, x, y, first, second)
                checks += 2
    return 2 * len(reference), checks


def rear():
    reference = {}
    checks = 0
    for k, n, t, data in sat.last.all_ranks(28):
        if n <= 25:
            for j in range(k + n + 1):
                for m in range(16):
                    x = data[m, j]
                    if t == 0:
                        reference[k, n, j, m] = x
                    else:
                        assert x <= reference[k, n, j, m], (k, n, t, j, m, x)
                        checks += 1
    return len(reference), checks


if __name__ == "__main__":
    rows = 16 * sum((q + 1) * (min(q, 25) + 1) for q in range(29))
    comparisons = 16 * sum((q + 1) * sum(range(min(q, 25) + 1)) for q in range(29))
    for name, check, lanes in (("front", front, 2), ("rear", rear, 1)):
        counts = check()
        assert counts == (lanes * rows, lanes * comparisons), counts
        print(name, *counts, flush=True)
