"""Recheck fixed joint schedules independently of the pricing optimizers."""
import re
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from math import ceil, comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeEarly import weights, T

ROOT = HERE.parents[2]
PIN = "696ed294df502255cfa79f193d2b179be496ce18"
EARLY = (29, 30, 31, 32, 34, 36, 38, 40, 42, 45)
SWEEP = (47, 51, 56, 62, 68, 72, 73)
LATE = (9, 12, 14, 15, 17, 19, 20, 22, 24, 26, 28)
WIDTHS = (16, 32, 64)
W = weights([(k, q) for k, top in enumerate((68, 72, 73)) for q in range(3, top + 1)])


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def read(name):
    path = f"src/{name}.lean"
    data = git("show", f"{PIN}:{path}")
    assert data == (ROOT / path).read_bytes(), path
    return data.decode()


def lists(name):
    return [list(map(int, s.split(","))) for s in
            re.findall(r"\[([0-9, \n]{20,})\]", read(name))]


def next_load(loads, q):
    return next(m for m in loads if m >= q)


def early_cost():
    rows = lists("Uniform2752LargeOriginalCaps")
    assert [len(r) for r in rows] == [17] * 6
    rows[1][0] -= 1518252
    rows[4][0] -= 29459
    first = middle = 0
    for k, u in enumerate(WIDTHS):
        for q in range(29, 46):
            m = next_load(EARLY, q)
            ratio = W[u, q] / W[u, m]
            spill = (Fraction(comb(m, 34), u**34) + Fraction(comb(m, 19), (16*u)**19)
                     + Fraction(10*m*comb(m, 13), 512*2048**13)
                     + Fraction(11*comb(m, 15), 1024**15))
            first += ratio * Fraction(u, u-1)**(m-q) * rows[k][m-29]
            middle += ratio * Fraction(8*u, 8*u-1)**(m-q) * (
                rows[k+3][m-29] + W[u, m] * spill)
    return ceil(first + middle)


def sweep_cost():
    rows = lists("Uniform2752LargePortTotals")
    groups = Counter()
    assert list(map(len, rows)) == [23, 27, 28]
    for u, prices in zip(WIDTHS, rows):
        for q in range(46, 46 + len(prices)):
            m = next_load(SWEEP, q)
            groups[m] += prices[m-46] * W[u, q] / W[u, m]
    return sum(map(ceil, groups.values()))


def late_cost(loads=LATE):
    direct = read("LateDirectSixFees").split("def ticks")[1]
    rows = [list(map(int, x.split(","))) for x in re.findall(r"=> \[([0-9,\n ]+)\]", direct)]
    assert list(map(len, rows)) == [28]*3 and sum(map(sum, rows)) == 723140559
    paid = read("Uniform2754ChainLateProofDpSharedRows")
    cells = {}
    for j, k, i, amount in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), sharedCharge", paid):
        key = (int(j), int(k), int(i)+1)
        assert key not in cells
        cells[key] = int(amount)
    assert set(cells) == {(j, k, m) for j in range(32, 40) for k in range(3)
                          for m in range(10 if j <= 34 else 9 if j == 35 else 11, 29)}
    assert sum(cells.values()) == 89609654
    total = 384789314
    for k, u in enumerate(WIDTHS):
        for n in range(3, 29):
            m = next_load(loads, n)
            charge = rows[k][m-1] + sum(cells.get((j, k, m), 0) for j in range(32, 40))
            total += ceil(charge * W[u, n] / W[u, m] * Fraction(512, 511)**(m-n))
    return total


def inventory(loads=LATE, include_early=True):
    early = {f"src/Uniform2752S1bLoad{n}{suffix}.lean" for n in range(29, 46)
             if n not in EARLY for suffix in ("", "Data")}
    late = {f"src/LateDirect{stem}{n}.lean" for n in range(7, 29) if n not in loads
            for stem in ("Frames", "Ready", "State", "Dates", "Charges")}
    paths = early | late if include_early else late
    sizes = {line.split()[4]: int(line.split()[3]) for line in
             git("ls-tree", "-rl", PIN, "--", *sorted(paths)).decode().splitlines()}
    assert set(sizes) == paths
    return len(sizes), sum(sizes.values())


if __name__ == "__main__":
    read("Alias29Pooled")
    early, sweep, late = early_cost(), sweep_cost(), late_cost()
    heavy = early + sweep + 114961936
    assert heavy == 624509691 and late == 1500900504
    assert Fraction(109*4002, 4379) + Fraction(heavy, T) <= Fraction(71358, 100)
    assert 1136 + Fraction(4271, 2) + Fraction(late, T) <= Fraction(9423, 2)
    assert inventory() == (69, 1945423)
    print("early+middle, sweep, heavy, late ticks:", early, sweep, heavy, late)
    print("named files, raw bytes:", inventory())

    regen = "91cd900c12892b6633534bf934c7b8ee60e1f3d6"
    assert not git("diff", "--name-only", regen+"^", regen, "--", "src/LateDirect*")
    old = [f"src/Uniform2752S1bLoad{n}{suffix}.lean" for n in range(29, 46)
           if n not in EARLY for suffix in ("", "Data")]
    assert not git("diff", "--name-only", PIN, regen+"^", "--", *old)
    blobs = git("ls-tree", "-rl", regen, "--", *old).splitlines()
    assert len(blobs) == 14 and sum(int(x.split()[3]) for x in blobs) == 79211
    assert inventory(LATE, False) == (55, 876585)
    base = 388974387 + 9256927 + 21242 + 114961936
    assert base + sweep <= heavy
    for sw, loads, expected in [
        (sweep, (11,14,16,18,20,22,24,26,28), (1620208477, 71286, 65, 1012955)),
        (1199707+4037459+47150, (7,11,13,15,17,19,21,23,25,28),
         (1626416044, 9279461, 60, 1016355)),
    ]:
        d = base + sw
        assert d <= 644188467
        price = late_cost(loads)
        slack = 5584610697 - d - T*(1136 + Fraction(4271, 2)) - price
        result = (price, slack, *inventory(loads, False))
        assert result == expected
        print("deep, late, slack, files, raw bytes:", d, *result)
