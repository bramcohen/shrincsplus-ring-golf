"""Compute the full Product scalar continuation, including all discarded degrees."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as W
import Uniform2754WorkerThreeProductLinear as L
from Uniform2754WorkerThreeProductPairs import cells
from Uniform2754WorkerThreeProductRadii import banked_radii

SCALE = 1 << 244
G = Q(111, 100)
EXPECTED = "1164259f50dbbe368f984390e029ea69cb8c74596a009daf9afe845418157636"


def choose(n, x, y):
    return [comb(n, j) * x**j * y ** (n - j) for j in range(n + 1)]


def convolve(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


@cache
def terminal(k, n):
    if k >= 4:
        return SCALE
    mu = [
        Q(w, 1020 ** (k + 1) * 6120**t) for t, w in enumerate(W.union_counts()[k][:4])
    ]
    best = 0
    for r in range(n + 1):
        dist = convolve(choose(r, 48, 2000), choose(n - r, 6, 2042))
        assert sum(dist) == 2048**n
        missed = sum(v * (1 - a) for v, a in zip(dist, mu))
        best = max(best, ceil(SCALE * (1 - missed / Q(2048**n)) / G**r))
    return best


def shape_rate(u, j):
    if j == 0:
        return 0, Q(0)
    if j == 1:
        return (1 if u == 16 else 2), Q(u, u - 1)
    if j <= 4:
        return 4, 1 + Q(1, (u - 1) * {2: 1, 3: 2, 4: 32}[j])
    return (4 if j < 8 else 5), Q(1)


def integers(rows):
    den = lcm(*(x.denominator for row in rows for x in row))
    return [[x.numerator * (den // x.denominator) for x in row] for row in rows], den


@cache
def selectors(n, rate):
    return integers(
        [
            [x / G**r for x in convolve(choose(r, 4, 1), choose(n - r, rate, 1))]
            for r in range(n + 1)
        ]
    )


def scalar(q, u, survivors):
    values = {11: [terminal(k, q - k) for k in range(q + 1)]}
    radii = {}

    @cache
    def transition(shape, rate, k):
        n = q - k
        ys, den = integers(
            [
                [
                    G ** (2 * (k + m - i)) * v / L.denominator(shape, k, m)
                    for i, v in enumerate(survivors[shape, k, m])
                ]
                for m in range(n + 1 if shape else 1)
            ]
        )
        choices, cd = selectors(n, rate)
        best = [0] * (q + 1)
        for coeffs in choices:
            now = [0] * (q + 1)
            for coeff, row in zip(coeffs, ys):
                for i, x in enumerate(row):
                    now[i] += x * coeff
            best = [max(x, y) for x, y in zip(now, best, strict=True)]
        return ys, den, best, den * cd

    for j in range(10, -1, -1):
        shape, rate = shape_rate(u, j)
        row = []
        for k in range(q + 1):
            ys, den, best, bden = transition(shape, rate, k)

            def pay(nums, div):
                return ceil(Q(sum(x * v for x, v in zip(nums, values[j + 1])), div))

            row.append(pay(best, bden))
            for m, nums in enumerate(ys):
                radii[j, k, m] = pay(nums, den)
        values[j] = row
    transition.cache_clear()
    return values, radii


def branches(src, name, arity):
    block = src.split(f"def {name} :", 1)[1].split("\n\n", 1)[0].splitlines()[1:]
    assert block.pop() == "  | " + ", ".join(["_"] * arity) + " => 0"
    out = {}
    for line in block:
        key, val = line.removeprefix("  | ").split(" => ")
        key = tuple(map(int, key.split(", ")))
        assert len(key) == arity and key not in out
        out[key] = int(val, 0)
    return out


def check_lean(root, q, u, values, radii):
    tag = f"{q}_{u}"
    file = root / "src" / f"Uniform2752FinalPProductCell{tag}Defs.lean"
    if not file.exists():
        return None
    src = file.read_text()
    if q >= 9:
        roots = branches(src, "scalar0_" + tag, 1)
        assert roots == {(k,): values[0][k] for k in range(9, q + 1)}
    if f"def rawRad{tag} " in src:
        data = banked_radii(src, tag)
    else:
        data = branches(src, "rad" + tag, 3)
    assert all(value == radii.get(key, 0) for key, value in data.items())
    # m>4 is required by the discard payment. Check all defaults too.
    missing = [key for key, v in radii.items() if key[1] <= 8 and data.get(key, 0) != v]
    if missing:
        print("Incomplete radii", q, u, len(missing), "first missing", missing[0])
    return len(missing)


def run(root):
    if root is not None:
        sys.path.insert(0, str(root.resolve()))
        from generators import CandidateProduct as product
    rows = L.survivors()
    print("Survivor rows", len(rows), L.digest(rows))
    table = {}
    tally = costs = checked = missing = 0
    for q, u in cells():
        values, radii = scalar(q, u, rows)
        tally += sum(map(len, values.values()))
        costs += len(radii)
        for j, row in values.items():
            table[q, u, j, -1] = row
        for (j, k, m), v in sorted(radii.items()):
            arr = table.setdefault((q, u, j, k), [])
            assert len(arr) == m
            arr.append(v)
        if (q, u) == (7, 16):
            charge = Q(40, 39) ** 6 * (6 * radii[10, 1, 5] + radii[10, 1, 6]) / 2**124
            assert ceil(charge) == 28081408057009057532223
        if root is not None:
            assert (values, radii) == product.scalar(q, u, rows), (q, u)
            err = check_lean(root, q, u, values, radii)
            if err is not None:
                checked += 1
                missing += err
    digest = L.digest(table)
    assert (tally, costs, digest) == (8616, 75648, EXPECTED)
    print("Scalar entries", tally, "radii", costs, digest)
    if root is not None:
        print(
            "Generator matches",
            len(list(cells())),
            "Lean files",
            checked,
            "missing radii",
            missing,
        )
        if not checked or missing:
            raise SystemExit("Require complete radii in every available Lean cell")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = ArgumentParser()
    parser.add_argument(
        "--compare", type=Path, help="Checkout with generator and cell definitions"
    )
    run(parser.parse_args().compare)
