"""Regroup the sparse Walk join by the unmarked rear count."""
from collections import defaultdict
from functools import cache
from math import comb, perm
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from Uniform2754WorkerThreeMenuRows import front, rear


def joins(q, k, minimum, front_reader=front, rear_reader=rear):
    @cache
    def left(r, d, m, high, long_rear):
        terms = front_reader(q, d, k, r, m, high)
        sums = [defaultdict(int) for _ in range(q - k + 1)]
        for (n, fresh, h), x in terms.items():
            assert fresh == 0 and minimum <= n <= q and h <= n
            if n > q - k or (n > 12 or long_rear) != high:
                continue
            for b in range(h + 1):
                u, t = n - b, h - b
                factor = x * comb(h, b)
                for w in range(b, q - k - u + 1):
                    sums[w][u + w, t] += factor * perm(w, b) << (42 * (w - b))
        result = []
        for group in sums:
            by_degree = defaultdict(list)
            for (degree, t), x in group.items():
                if x:
                    by_degree[degree].append((t, x))
            result.append(list(by_degree.items()))
        return result

    @cache
    def right(rad, v, limit, high):
        grouped = defaultdict(list)
        for (e, a, j), y in rear_reader(q, v, limit, rad, high).items():
            if a <= k and 0 <= e - a <= q - k and (high or e <= 12) and y:
                grouped[e, a].append((j, y))
        return list(grouped.items())

    def read(r, d, m, v, limit):
        rows = {}
        for high in (False, True) if q > 12 else (False,):
            for (e, a), rhs in right(4 if r else 2, v, limit, high):
                for degree, lhs in left(r, d, m, high, e > 12)[e - a]:
                    key = degree, a
                    if key not in rows:
                        rows[key] = [0] * (degree + a + 1)
                    row = rows[key]
                    shift = 42 * (2 * q - degree - e)
                    for t, x in lhs:
                        for j, y in rhs:
                            row[t + j] += x * y << shift
        result = defaultdict(list)
        for (degree, a), row in rows.items():
            result[degree].append((a, [(i, z) for i, z in enumerate(row) if z]))
        return {degree: sorted(group) for degree, group in result.items()}

    return read


def verify():
    """Exercise both cutoffs and every count with distinguishable input rows."""
    from Uniform2754WorkerThreeMenu import sparse

    checked = cells = 0
    for q in (6, 12, 13, 17, 19, 20, 28):
        minimum = 2 if q <= 7 else int(q <= 19)

        def sample_front(q, d, k, r, m, high):
            return {(n, 0, h): (high + 1) * (n + 1) + 3 * h
                    for n in range(minimum, q + 1) for h in {0, n // 2, n}}

        def sample_rear(q, v, limit, rad, high):
            return {(e, a, j): (high + 1) * (e + 1) + 5 * j + 7 * a
                    for e in range(q + 1) for a in {0, e // 2, e} for j in {0, e}}

        for k in range(q - minimum + 1):
            expected = defaultdict(int)
            for high in (False, True) if q > 12 else (False,):
                lhs = sample_front(q, 0, k, 0, 1, high)
                rhs = sample_rear(q, 1, 0, 2, high)
                for degree, terms in sparse(q, k, lhs, rhs, minimum, high).items():
                    for a, i, x in terms:
                        expected[degree, a, i] += x
            read = joins(q, k, minimum, sample_front, sample_rear)
            actual = {(degree, a, i): x for degree, group in read(0, 0, 1, 1, 0).items()
                      for a, row in group for i, x in row}
            assert actual == expected, (q, k)
            checked += 1
            cells += len(actual)
    print("comparisons", checked, "coefficients", cells)


if __name__ == "__main__":
    verify()
