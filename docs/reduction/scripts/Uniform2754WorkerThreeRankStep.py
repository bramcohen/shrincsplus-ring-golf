"""Check the exact cumulative rank inequalities for every legal active roster."""

from collections import Counter
from itertools import accumulate
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductEdges as E
import Uniform2754WorkerThreeProductRank as R

PIN = "c8d4922e310e701005fe09f0a6313a51bcb9e606"
SCALE = 1 << 60
SHAPES = (0, 1, 2, 4, 5)
ZERO = (0,) * 17


def bank():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        for suffix in ("CellCommon", "EBankDefs"):
            name = f"src/Uniform2752FinalPProduct{suffix}.lean"
            data = subprocess.check_output(
                ["git", "show", f"{PIN}:{name}"], cwd=R.S.W.ROOT
            )
            (root / name).write_bytes(data)
        return E.unpack(root, "EBankDefs", "sharedRawRankGroup")


def check_bins():
    for n in sorted({n for _, n in R.S.W.BOOKS}):
        for f in range(n + 1):
            weights = [max(0, (2 * f - n) * 2048)]
            for j in range(1, 12):
                w = 2048 * n // (1 << j)
                weights.append(max(0, min(4096 * f - w, 2 * w - 2048 * f)))
            assert sum(weights) == 2048 * f
            assert sum(w << (192 * j) for j, w in enumerate(weights)) == R.S.split(n, f)


def groups(shape):
    for k in range(9):
        for m in range(1 if shape == 0 else min(4, 8 - k) + 1):
            yield 0, k, m, (0,)
            if shape >= 4 and m:
                yield 1, k, m, (1,)
                yield 2, k, m, (2, 3, 4, 5)


def exits(k, m):
    for a in range(k + m + 1):
        for b in range(k + m - a + 1):
            yield a, b


def shifts(shape, i):
    # Return the two integer weights and their denominator at the lower shift s.
    if shape or not i:
        return 0, 1, 0, 1
    if i == 1:
        return -4, 1, 0, 1
    s = -(i - 1).bit_length() + 1
    hi = (2 << -s) - i
    assert 0 <= hi < i and (i + hi) == 2 << -s
    return s, i - hi, hi, i


def thresholds(row, m, s, lo, hi):
    # A threshold on the 21 lanes reads at most two of the 17 raw prefixes.
    def at(j):
        return row[max(0, min(16, j))]

    return [lo * at(t - 4 + m - s) + hi * at(t - 5 + m - s) for t in range(21)]


def check(shape, shared):
    inputs = R.S.profiles(shape)
    raw = [
        dict(R.prefixes(shape, role, *inputs))
        for role in range(6 if shape >= 4 else 1)
    ]
    roster, extra = Counter(), Counter()
    used = {}
    witness = None
    for role, k, m, profiles in groups(shape):
        count = extra if role == 1 and m > 1 else roster
        before = count["edges"]
        count["groups"] += 1
        count["profiles"] += len(profiles)
        for a, b in exits(k, m):
            key = shape, role, k, m, a, b
            i = k + m - a - b
            s, lo, hi, weight = shifts(shape, i)
            den = weight * 2048 * R.L.denominator(shape, k, m)
            rows = []
            for p in profiles:
                row = raw[p].get((k, m, a, b), ZERO)
                assert 0 <= row[0] and all(x <= y for x, y in zip(row, row[1:]))
                assert row[12 + m] == row[-1]
                if not i or not k:
                    assert row[0] == row[-1]
                rows.append(thresholds(row, m, s, lo, hi))
                assert rows[-1][0] == row[0] * weight
                assert rows[-1][-1] == row[-1] * weight
            digits = shared.get(key, (0,) * 21)
            if any(digits):
                used[key] = digits
                count["edges"] += 1
            count["exits"] += 1
            count["tests"] += 21 * len(rows)
            for t, (top, values) in enumerate(zip(accumulate(digits), zip(*rows))):
                delta = top * den - SCALE * max(values)
                assert 0 <= delta < den, (key, t, delta, den)
                if delta:
                    count["strict"] += 1
                gap = top * den - SCALE * min(values)
                if gap >= 2 * den and witness is None:
                    witness = key, t, values.index(min(values)), gap // den
        if count["edges"] > before:
            count["nonempty"] += 1
    assert used == {key: v for key, v in shared.items() if key[0] == shape}
    print("Shape", shape, dict(roster), "extra", dict(extra), flush=True)
    if witness:
        print("Profile gap in grid units, rounded down", witness)
    return roster, extra


def main():
    check_bins()
    shared = bank()
    assert R.L.SHAPES == ((0, 4), (1, 3), (1, 2), (1, 1), (2, 0), (3, 0))
    assert R.S.ROLES[:2] == ((1, 1, 1, 1), (2, 1, 1, 1))
    for d, row in enumerate(R.S.ROLES[2:]):
        assert row == tuple(0 if t < d else max(1, 4 >> (t - d)) for t in range(4))
    total, extended = Counter(), Counter()
    for shape in SHAPES:
        counts, extra = check(shape, shared)
        total.update(counts)
        extended.update(counts + extra)
    assert total["groups"] == 217 and total["tests"] == 181713
    assert extended["groups"] == 253 and extended["edges"] == len(shared) == 5138
    print("Roster", dict(total))
    print("All", dict(extended), R.L.digest(shared))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    main()
