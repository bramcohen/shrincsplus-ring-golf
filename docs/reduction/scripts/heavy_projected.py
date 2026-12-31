"""Reproduce the final HeavyProjectedLoads2752 experiment with python3 -I -B."""

from fractions import Fraction
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreePrefixFold as fold
import heavy_review as review

# Width, inclusive load interval and cutoff. The C++ suffix selects the mask.
GROUPS = (
    (16, 29, 30, 128),
    (32, 29, 31, 128),
    (16, 31, 33, 129),
    (32, 32, 36, 128),
    (64, 29, 37, 127),
    (16, 34, 39, 136),
    (16, 40, 45, 141),
    (32, 37, 45, 137),
    (64, 38, 45, 142),
)


def replay(tmp):
    source = tmp / "projected.cpp"
    common = Path(fold.__file__).with_suffix(".cpp").read_text()
    assert common.count("struct Date {") == 1
    source.write_text(common.split("struct Date {")[0] + Path(__file__).with_suffix(".inc").read_text())
    program = tmp / "projected"
    fold.compile_program(program, source=source)
    specs = [(u, n, j, cut) for u, _, n, cut in GROUPS for j in range(36, 44)]
    totals = {}
    digest = sha256()
    log = tmp / "counts"
    with log.open("w") as stats:
        rows = fold.generate(program, specs, centers=True, stderr=stats)
        for spec, line in zip(specs, rows, strict=True):
            digest.update(line.encode())
            u, n, _, _ = spec
            totals[u, n] = totals.get((u, n), 0) + sum(review.price(spec, line))
    print(digest.hexdigest())
    assert digest.hexdigest() == "8542deb77412b13445085a5c0283f642be48ea089f326179bac19c8b7d376f33"
    counts = [list(map(int, line.split())) for line in log.read_text().splitlines()]
    assert len(counts) == 120 * len(GROUPS)
    bill = 0
    next_load = dict.fromkeys((16, 32, 64), 29)
    print("width first last cut endpoint charge emissions runs blocks")
    for i, (u, a, n, cut) in enumerate(GROUPS):
        assert a == next_load[u] and a <= n
        next_load[u] = n + 1
        k = (16, 32, 64).index(u)
        ratio = sum(
            review.weight(k, m) / review.weight(k, n) * Fraction(2048, 2045) ** (n - m)
            for m in range(a, n + 1)
        )
        charge = ceil(ratio * totals[u, n])
        bill += charge
        group = counts[120 * i : 120 * (i + 1)]
        assert all(len(row) == 10 and row[0] == n for row in group)
        print(u, a, n, cut, totals[u, n], charge, *work(group))
    assert set(next_load.values()) == {46}
    print("total", bill, *work(counts))
    assert bill == 236771465 and work(counts) == (43470523, 23157000, 2061523)
    heavy = Fraction(109 * 4002, 4379) + Fraction(5284316 + 390492639 + 9286386 + bill, 2**20)
    assert heavy <= Fraction(71358, 100)
    print("heavy µG", heavy, float(heavy))
    for size in (8, 4, 2, 1):
        leaves = split_counts(counts, size)
        print("dates per leaf, leaves, runs, largest", size, len(leaves), sum(leaves), max(leaves))


def split_counts(counts, size):
    """Charge each unique shared layer once within an aligned leaf."""
    leaves = []
    for group in range(len(GROUPS)):
        offset = group * 120
        cursor = offset
        paths = {}
        for j in range(36, 44):
            if j % 2:
                parent, start = j - 1, j - 9
            elif j == 36:
                parent, start = None, 0
            elif j == 38:
                parent, start = 36, 24
            else:
                parent, start = 38, 28
            path = [] if parent is None else paths[parent][:start]
            for turn in range(start, j + 1):
                assert counts[cursor][1] == turn
                path.append(cursor)
                cursor += 1
            paths[j] = path
        assert cursor == offset + 120
        for first in range(36, 44, size):
            used = {row for j in range(first, first + size) for row in paths[j]}
            leaves.append(sum(counts[row][5] for row in used))
    return leaves


def work(rows):
    return tuple(sum(row[j] for row in rows) for j in (4, 5, 7))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    with TemporaryDirectory() as folder:
        replay(Path(folder))
