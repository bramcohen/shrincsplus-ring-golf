"""Reproduce the paper bound on E in Uniform2754WorkerThreeLate.md."""

import argparse
import re
import runpy
import sys
from fractions import Fraction
from hashlib import sha256
from math import ceil
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions are required")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as E
import Uniform2754WorkerThreeLateRates as R
import Uniform2754WorkerThreeLateSat as S

ROOT = R.SRC.parent
LOADS = range(7, 29)
PROJECTION = 89609654
INCOMPLETE = 384789314
CAP = 1199570944


def small(k, n):
    """Match the direct tick entry against the indicated whole-cell statement."""
    u = 16 << k
    if n == 3:
        name = f"Trace3U{u}"
    elif n == 4:
        name = f"Simple4U{u}"
    elif n == 5 and k == 0:
        name = "Middle5U16"
    else:
        name = f"LeanOnly{n}U{u}"
    stem = name + ("Quick" if name.startswith("LeanOnly") else "") + "Total"
    theorem = "total" + name
    if n == 4 and not k:
        stem, theorem = "RollFour", "totalRoll4U16"
    if n == 6 and not k:
        theorem = "totalRollSix"
    code = (R.SRC / f"Uniform2754ChainPrefixProof{stem}.lean").read_text()
    charge = "charge" if n == 3 else "Late.PooledRows.charge"
    head = f"theorem {theorem} (bits : ℕ) : (∑ p, {charge} {k} {n-1} p) ≤ "
    found = re.findall(re.escape(head) + r"(\d+) :=", " ".join(code.split()))
    assert len(found) == 1, stem
    return int(found[0])


def costs():
    src = ROOT / "generators" / "Uniform2754ChainLateProofDpDirectFees.py"
    assert (
        sha256(src.read_bytes()).hexdigest()
        == "2054c5c993b10c9e1c329ab9ea2ecf86198f4c8076aa446937b6e9cfcc588e78"
    )
    script = runpy.run_path(str(src))
    table = script["INPUT"]
    assert (
        sha256(table.read_bytes()).hexdigest()
        == "acbd88b2922d18d7259af105124de5199dde1e6de158c2afb79c23e30f85bf0d"
    )
    high = script["read"](table)
    early = script["EARLY"]
    low = 0
    for k in range(3):
        assert early[k][:2] == [0, 0]
        for n in range(3, 7):
            ticks = small(k, n)
            assert ticks == early[k][n - 1]
            low += ticks
    assert low == 16334585
    weights = E.weights(tuple(high))
    units = {}
    targets = {}
    for (k, n), (bound, ticks) in high.items():
        u = 16 << k
        divisor = u**n * 4096**n * (4 * R.T.WORD ** (n + 1) * (2**72 * 2048**n))
        units[u, n] = weights[u, n] / divisor
        assert units[u, n] * bound <= ticks
        targets[u, n] = bound
    total = low + sum(t for _, t in high.values())
    assert total == 723609753 and total + PROJECTION + INCOMPLETE <= CAP
    print("Low", low, "High targets", total - low, "Direct target", total, flush=True)
    return low, targets, units


def chart():
    # Current Chart44 includes all small entries of three dated functions.
    text = (R.SRC / "Uniform2754ChainOrderedProofNativeChart44.lean").read_text()
    for j in range(41, 44):
        part = text.split(f"def data{j+1} ")[1].split(f"def chart{j+1} ")[0]
        rows = {
            (int(d), int(a), int(r)): int(x, 16)
            for d, a, r, x in re.findall(r"\| (\d+),(\d+),(\d+) => (0x[\da-f]+)", part)
        }
        assert rows == {
            (d, a, r): R.T.level(j, d, a, r)
            for d in R.T.degrees(j)
            for a in range(5)
            for r in range(5 - a)
        }
    h = sha256()
    count = 0
    for j in range(32, 44):
        for d in R.T.degrees(j):
            for a in range(29 - d):
                for r in range(29 - d - a):
                    x = R.T.level(j, d, a, r)
                    h.update(f"{j} {d} {a} {r} {x}\n".encode())
                    count += 1
    assert count == 22761
    assert (
        R.T.level(32, 3, 0, 25)
        == 0x28E1C4E6E9737696EDA58A4756D194C37FF2C613DACAC819BB4AF
    )
    print("Levels", count, h.hexdigest(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="only check low statements, fee conversion and terminal levels",
    )
    parser.add_argument(
        "--trace",
        action="store_true",
        help="also print the opening numerators and rate fingerprints",
    )
    parser.add_argument(
        "--load",
        type=int,
        choices=LOADS,
        nargs="+",
        help="restrict replay to the given loads",
    )
    args = parser.parse_args()
    if args.check and args.load:
        parser.error("--check skips all loads")
    selected = sorted(set(args.load or LOADS))
    low, targets, units = costs()
    chart()
    if args.check:
        return
    deck = R.generate(trace=args.trace, verify=True)
    rows = {}
    h = sha256()
    for n in selected:
        for u, amount in S.solve(n, deck):
            bound = targets[u, n]
            assert 0 < 20 * amount <= 19 * bound, (u, n, amount, bound)
            assert (u, n) not in rows
            rows[u, n] = ceil(units[u, n] * amount)
            h.update(f"{n} {u} {amount}\n".encode())
            if args.trace:
                print("Opening", n, u, amount, flush=True)
        print("Load", n, *(rows[u, n] for u in (16, 32, 64)), flush=True)
    print("Openings", len(rows), h.hexdigest())
    if selected != list(LOADS):
        return
    assert rows.keys() == targets.keys()
    high = sum(rows.values())
    direct = low + high
    assert direct <= 723609753
    total = direct + PROJECTION + INCOMPLETE
    assert total <= CAP
    print("High", high, "Direct", direct)
    print("With the quoted projection and incomplete bounds", total, "late ticks")
    print("Late µG", Fraction(total, E.T), "Room µG", Fraction(CAP - total, E.T))


if __name__ == "__main__":
    main()
