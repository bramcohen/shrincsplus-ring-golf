"""Independent Product terminal inputs for fee and positive part, using tail moments."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, product
from math import ceil, comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductColumns as C
from Uniform2754WorkerThreeProductLinear import digest
from Uniform2754WorkerThreeProductPairs import cells

z = (4992 * 2160 << 18) - (36 * 614407 + 512 * 36 * 82 + 512 * 4992 * 6 * 2)
U = Q(
    (1 << 81) * 39 * 135 * 255**15 * ((1 << 62) // 255**6) * 5713 * 745,
    2**129 * 29 * z,
)
BASE = Q(2561, 2300) * 2**32 / U, Q(2**59 + 131, 131 * 2**52) * 2**32 / U


@cache
def moments(k, t):
    _, h = C.laws()
    hist = h[k, t]
    xs = sorted(hist)
    sums = [
        list(accumulate((hist[x] * x**i for x in xs), initial=0)) for i in range(3)
    ]
    return xs, *sums


def upper(k, t, theta, excess):
    means, h = C.laws()
    mu = means.get((k, t), Q(1))
    if theta == 0:
        return mu
    if (k, t) not in h:
        if excess:
            return mu * max(0, 1 - theta)
        return mu * (1 - theta if 2 * theta < 1 else 1 / (4 * theta))
    xs, ct, first, second = moments(k, t)
    j = bisect_right(xs, theta * (1020 if excess else 2040))
    val = Q(first[-1] - first[j], 1020) - theta * (ct[-1] - ct[j])
    if not excess:
        val += second[j] / (4 * theta * 1020**2)
    return val / ct[-1]


@cache
def table(q, k, excess):
    base = BASE[excess] * k / q
    rows = []
    for r in range(49):
        theta = base * (1 << r) if r else 0
        row = [ceil(2**244 * upper(k, t, theta, excess)) for t in range(5)]
        assert min(row) >= 0 and max(row) <= 2**244
        if rows:
            assert all(y <= x for x, y in zip(rows[-1], row))
        rows.append(row)
    return rows


@cache
def trials(h, w, free):
    weights = [1, 0, 0, 0]
    den = 79872
    for n, p in ((h, 1920), (w, 480), (free, 240)):
        poly = [
            comb(n, i) * p**i * (den - p) ** (n - i) for i in range(min(n, 3) + 1)
        ]
        weights = [
            sum(poly[i] * weights[j - i] for i in range(min(j + 1, len(poly))))
            for j in range(4)
        ]
    total = den ** (h + w + free)
    weights.append(total - sum(weights))
    assert min(weights) >= 0
    return weights, total << 204


@cache
def terminal(q, k, h, w, free, excess):
    weights, den = trials(h, w, free)
    return tuple(
        -(-sum(x * y for x, y in zip(row, weights)) // den)
        for row in table(q, k, excess)
    )


def compare_lean(root):
    for pilot, file in enumerate(("Common", "6_16Defs")):
        src = (root / "src" / f"Uniform2752FinalPProductCell{file}.lean").read_text()
        assert C.read_lean(src, pilot) == C.laws()

        def integer(name):
            return int(re.search(rf"def guardBase{name} : ℕ := (\d+)", src)[1])

        base = Q(
            integer("Num6" if pilot else "1Num"), integer("Den6" if pilot else "1Den")
        )
        assert base == BASE[0] / (6 if pilot else 1)


def run(root):
    means, h = C.laws()
    print(
        "Means",
        len(means),
        "histograms",
        [(k, len(v), v.total()) for k, v in h.items()],
        flush=True,
    )
    if root is not None:
        compare_lean(root)
        sys.path.insert(0, str(root.resolve()))
        from generators import CandidatePinnedBounds as F, CandidateProduct as P

        assert P.guard_laws() == (means, h)
    rows = {}
    less = greater = 0
    qs = sorted(set(q for q, _ in cells()))
    for q in qs:
        for k in range(min(q, 8) + 1):
            fee, excess = table(q, k, False), table(q, k, True)
            if root is not None:
                assert fee == F.guard_fee_inputs(q, k) and excess == P.guard_inputs(
                    q, k
                )
            for r in range(49):
                # Different thresholds. Only the zero lane or zero centers force equality.
                less += sum(x < y for x, y in zip(fee[r], excess[r]))
                greater += sum(x > y for x, y in zip(fee[r], excess[r]))
                if r == 0 or k == 0:
                    assert fee[r] == excess[r]
                rows[q, k, r] = fee[r] + excess[r]
    for h, w, f in product(range(10), range(10), range(28)):
        if h + w <= 9 and h + w + f <= 27:
            weights, den = trials(h, w, f)
            if root is not None:
                assert weights == P.arrivals(h, w, f, True)
    assert (
        digest(rows)
        == "455a7ca45ddd6fba42f9a436e13f1979b36e2b3272185686103b7dc5371d0cef"
    )
    assert (len(rows) * 5, trials.cache_info().currsize) == (47775, 1210)
    print("Fee below excess", less, "above", greater)
    print(
        "Per grid",
        len(rows) * 5,
        "arrival rows",
        trials.cache_info().currsize,
        "digest",
        digest(rows),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = ArgumentParser()
    parser.add_argument(
        "--compare",
        type=Path,
        help="Checkout containing both generators and guard definitions",
    )
    run(parser.parse_args().compare)
