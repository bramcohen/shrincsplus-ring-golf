"""Count visits selected by the limb guard before the terminal step."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainNumerators2752 import exact


def measure(step, group):
    totals = Counter()
    for (k, x, tx, rem, tr, e, l, inc, seen), a in group.items():
        totals[k, x, tx, rem, tr, e+l, inc, seen] += a
    longer = selected = matrix = digits = 0
    for (k, x, tx, rem, tr, n, inc, seen), z in totals.items():
        m = max(1, (z.bit_length() + 589) // 590)
        if m <= 2:
            continue
        longer += 1
        width, height = n + 1, k + n + 1
        if m * (width + height) < width * height:
            selected += 1
            matrix += width * height
            digits += m * (width + height)
    print("visits", step, len(totals), longer, selected, matrix, digits, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for q, u in ((6, 64), (10, 16)):
        print("input", q, u)
        exact(q, u, lambda *_: 0, measure)
