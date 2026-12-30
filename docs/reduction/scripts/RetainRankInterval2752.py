"""Check last-axis interval support against the four direct word dictionaries."""
from itertools import product
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from Uniform2754WorkerThreeSixRank import profile, word_counts


def check(book):
    words = word_counts(book)
    cap = max(max(w) for w in words)
    total, = {sum(w) for w in words}
    hidden = cap + 1
    visits = set()
    active = set()
    for point in product(range(hidden + 1), repeat=4):
        visible = sum(x for x in point[:3] if x <= cap)
        upper = visible + cap * point[:3].count(hidden)
        if not visible <= total <= upper + cap:
            continue
        if point[3] != hidden and not total - upper <= point[3] <= total - visible:
            continue
        visits.add(point)
        if hidden in point and 0 not in point[:point.index(hidden)]:
            active.add(point)
    for _, count, point, stay, follow in profile(book):
        assert count > 0 and point in visits
        if stay or follow:
            assert point in active
    print(book, cap, total, (cap + 2)**4, len(visits), len(active))


if __name__ == "__main__":
    for index in range(4):
        check(index)
