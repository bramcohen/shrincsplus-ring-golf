"""Finite endpoint and dependency audit, deliberately allowing unused dates."""
from collections import Counter


def exit_frames():
    counts = Counter()
    for d in range(10):
        m = 2**d
        for z in range(-512, 513+m):
            # Place the helper's exit point at zero before choosing origin.
            left, origin = (True, -1) if z < 0 else (False, int(z > 512))
            x = origin if left else -origin
            y = 1024 + z
            dest = m*origin - y + m-1 if left else y - m*origin
            assert -1 <= x <= 0 and 1024 <= dest % 2049 <= 1536
            counts[left, origin] += 1
    print("exit frame cases", sorted(counts.items()))


def audit():
    counts = Counter()
    for j in range(1, 28):
        first = range(j+1, j+10)
        for t in range(44):
            a = t//4*4
            end = a+4 if t > j else a
            dates = first if t == j else range(t, min(46, t+(10 if t > j else 2)))
            for s in dates:
                moved = j < t and s < a+4
                key = (s//4, moved, s)
                if t < j:
                    assert s <= a+4
                elif t == j:
                    assert s <= a+12
                    assert s <= (a if s <= a+10 else a+4)+10
                else:
                    assert s <= end+10
                for r in range(end):
                    assert (r//4, False, r) < key
                    counts["extra"] += 1
                    if r in first:
                        counts["compulsory"] += 1
                    if r >= s:
                        assert moved and r-t <= 3 and r < a+4
                        counts["later or tied"] += 1
                if moved:
                    counts["moved"] += 1
                counts["site"] += 1
    print("dependencies", sorted(counts.items()))


if __name__ == "__main__":
    exit_frames()
    audit()
