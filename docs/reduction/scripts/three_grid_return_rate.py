"""Check the per-site counts and the positive singleton comparison in ThreeGridReturnRate."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import argparse

M = 2049
UNIT = 2048


def count(delta, gap, target, sign):
    length = 1 << gap
    residue = (target + (M + sign) // 2 - length * delta) % M
    return (length + M - 1 - residue) // M


def rate(gap, radius):
    if gap < 9:
        return 0
    if gap == 9:
        return 4 if radius == 2 else 0
    return 2 if gap == 10 else 1


def check_counts():
    # Build multiplicities by extending both children, independently of the formula.
    checks = 0
    extreme = []
    for delta in (-2, -1, 1, 2):
        paths = [0] * M
        paths[delta % M] = 1
        for gap in range(28):
            length = 1 << gap
            assert sum(paths) == length
            largest = 0
            for target in range(min(length, M)):
                for sign in (-1, 1):
                    actual = paths[(target + (M + sign) // 2) % M]
                    assert actual == count(delta, gap, target, sign)
                    checks += 1
                    largest = max(largest, actual)
                    if actual and abs(delta) == 2 and gap == 10:
                        extreme.append((delta, target, sign))
            limit = rate(gap, abs(delta))
            assert UNIT * largest <= limit * length
            if gap <= 11:
                assert UNIT * largest == limit * length
            nxt = [0] * M
            for i, n in enumerate(paths):
                nxt[2*i % M] += n
                nxt[(2*i + 1) % M] += n
            paths = nxt
    assert extreme == [(-2, 0, -1), (2, 1023, 1)]
    # The helper starts at owner 8, the target at 0. Take the singleton send at 7.
    pos = 8
    for bit in (0, 0, 0, 0, 0, 0, 1):
        pos = (2 * pos + bit) % M
    assert 2 * pos % M == 1
    assert (2 * pos + 1) % M == 2
    assert [count(2, 9, 0, sign) for sign in (-1, 1)] == [1, 1]
    print("relative-site checks", checks, "double at ten", extreme)


def first(v):
    def ceiling(n):
        return (n + M - 1) // M

    size = 16 << v
    raw = ceiling(size) if v <= 10 else size // M - ceiling(1 << v)
    loss = sum(2 * ceiling(16 << i) * ceiling(1 << (v - i)) for i in range(7, v - 9))
    value = Q(max(0, raw - loss), 15 << v)
    if v >= 19:
        n = 1 << (v - (4 if v < 23 else 8))
        value = min(value, Q(n // M, n))
    return value


def check_cube():
    # An erased silent choice uses a specified turn. Compare the next debit on
    # the unscheduled, labelled expansion, before the move to word maxima.
    silent = Q(14**2, 128) * Q(1, 1024) * 4
    worst = 0
    for k in range(1, 15):
        variants = sum(comb(k, j) for j in range(1, k + 1))
        assert (variants + 1) * 2**k == 4**k
        for b in range(15 - k):
            covered = Q(b * (14 - k - b), 128) + silent
            worst = max(worst, covered)
            assert covered * 4**k <= variants * 2**k
    assert worst == Q(42, 128) + Q(196, 128 * 256) < Q(1, 2)
    old = [Q(x, 3 * 2**20) for x in (1581, 1572, 1564)]
    young = [Q(x, 2**20) for x in (2054, 1030, 1030)]
    assert all(c <= 4 * b for c, b in zip(young, old))
    least, at = min((first(v) * UNIT, v) for v in range(7, 28))
    assert (least, at) == (Q(14, 15), 11)
    assert 2 / least == Q(15, 7) < Q(3200265, 10**6)
    assert 4 > Q(3200266, 10**6) * UNIT * first(17)
    print("all-send miss cap", worst, "smallest first in units", least, "at", at)
    print("uniform multiplier over first", 2 / least)


def profile(delay, slot, kind):
    def at(gap):
        if kind == "paired":
            return min(2, rate(gap, 2))
        return rate(gap, kind)

    return tuple(at(delay + i - slot - 1) for i in range(-1, 4))


def check_words():
    expected = {
        1: ((2, 0, 0, 0), (2, 2, 2, 2)),
        2: ((4, 4, 0, 0), (2, 4, 4, 4)),
        "paired": ((2, 2, 0, 0), (2, 2, 2, 2)),
    }
    for kind in (1, 2, "paired"):
        rows = []
        for delay in (8, 12):
            table = [profile(delay, j, kind) for j in range(4)]
            rows.append(tuple(map(max, table)))
            if kind == "paired":
                cap = tuple(map(max, zip(*table)))
                assert cap == ((0, 0, 0, 2, 2) if delay == 8 else (2, 2, 2, 2, 1))
                print("alias caps at delay", delay, cap)
        assert tuple(rows) == expected[kind]
        for j in range(4):
            assert max(profile(4, j, kind)) == 0
            assert set(profile(16, j, kind)) == {1}
    print("scheduled caps", expected)


def paired_paths(paths):
    def generate(d, silent=False, reserve=False, wide_cap=4):
        assert silent and reserve
        for kind, v, free, ranked, term in paths(d, silent, reserve, 2):
            if d <= 16 and (kind, v - d, free, ranked) == (1, 1, 2, 0):
                idle, early, live, last = term
                assert not early and not live and idle > 0
                term = idle, 2 * idle, live, last
            yield kind, v, free, ranked, term
    return generate


def pilot():
    import importlib.util
    import subprocess
    import tempfile

    source = Path(__file__).with_name("three_grid_reserved.py")
    spec = importlib.util.spec_from_file_location("reserved", source)
    reserved = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reserved)
    pairs = reserved.U
    assert pairs.witness(27, True) == Q(13, 256)
    assert pairs.roles(0)[1] == 2 * Q(2 + 6 + 8, 1024)
    pairs.paths_at = paired_paths(pairs.paths_at)
    assert all(first(t) == pairs.R.U.first(t) for t in range(7, 28))
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "pairs")
        cpp = str(Path(pairs.__file__).with_suffix(".cpp"))
        subprocess.run(["c++", "-O3", "-std=c++17", "-isystem", "/opt/homebrew/include",
                        "-L/opt/homebrew/lib", cpp, "-lgmpxx", "-lgmp", "-o", exe], check=True)
        with pairs.P.M.processor(exe) as worker:
            matrices = {(d, False): pairs.mat(worker, d, False, True, True, True)
                        for d in range(0, 28, 4)}
    reserved.run(matrices, pairs.tables(), False)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true", help="replay the reserved word calculation")
    args = parser.parse_args()
    check_counts()
    check_cube()
    check_words()
    if args.pilot:
        pilot()
