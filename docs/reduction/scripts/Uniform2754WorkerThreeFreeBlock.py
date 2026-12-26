"""Verify the three-day and four-day free-helper comparisons using GMP and C++20."""
import argparse
import os
import re
import shlex
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeHistory import upper


def check_profiles(days, sum_pairs=False):
    rho = Q(17, 32) if sum_pairs else Q(5, 9)
    if days == 3:
        profiles = [[0] * j + [1] + [rho] * (3 - j) for j in range(4)]
        mix = (rho, rho * (1 - rho), rho * (1 - rho)**2, (1 - rho)**3)
    else:
        profiles = [[1, rho, rho, 1, rho], [0, 1, rho, rho, 1], [0, 0, 1, rho, rho]]
        mix = (rho, rho * (1 - rho), (1 - rho)**2)
    if sum_pairs:
        weights = (72, 34, 15, 7) if days == 3 else (72, 34, 22)
        mix = tuple(Q(t, 128) for t in weights)
    assert sum(mix) == 1
    assert all(sum(a * b for a, b in zip(mix, col)) >= Q(5, 9) for col in zip(*profiles))
    for b in (0, 4, 5, 6):
        first = 11 if b else 10
        for h in range(b, 47 + b - days):
            den = 2**h - (2**(h - b) if b else 0)
            den -= sum(2 * upper(i) * 2**(h - i) for i in range(first, h))
            assert den > 0
            rates = [Q(1024 * upper(h + d), den * 2**d) if h + d >= first else Q(0)
                     for d in range(days + 1)]
            if max(rates) > Q(5, 9):
                assert any(all(x <= y for x, y in zip(rates, row)) for row in profiles)


def histogram():
    text = (HERE.parents[2] / "src" / "Alias29Alphabet.lean").read_text()
    bank = int(re.search(r"def middle : Nat := 0x([0-9a-fA-F]+)", text)[1], 16)
    pairs = Counter(((bank >> (16 * i + 8)) & 15, (bank >> (16 * i + 12)) & 15)
                    for i in range(1445))
    assert len(pairs) == 71 and all(max(key) <= 8 for key in pairs)
    for x, y in sorted(pairs):
        counts = [0] * 4
        for (u, v), n in pairs.items():
            counts[(u >= x) + 2 * (v >= y)] += n
        assert sum(counts) == 1445
        yield " ".join(map(str, counts)) + "\n"


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the block replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("days", type=int, choices=(3, 4))
    parser.add_argument("--changes", type=int, nargs="+", help="distinct change masks, default all")
    parser.add_argument("--jobs", type=int, default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--extra-owner", action="store_true", help="only the new rows at n=29")
    mode.add_argument("--carry-pair", action="store_true", help="count a last pair as a center, n up to 29")
    mode.add_argument("--sum-pairs", action="store_true", help="sum ordered witnesses with the last shift, n up to 29")
    mode.add_argument("--weighted-pairs", action="store_true", help="sum with factor 17/16 on each pair")
    mode.add_argument("--incoming-repeat", action="store_true", help="weighted four-day test with a prior pair")
    parser.add_argument("--audit-only", action="store_true", help="compare explicit outcomes for the selected mode")
    args = parser.parse_args()
    size = 1 << (args.days - 1)
    masks = args.changes or list(range(size))
    if args.jobs < 1 or len(set(masks)) != len(masks) or not all(0 <= m < size for m in masks):
        parser.error("Choose positive jobs and distinct masks in range")
    if args.incoming_repeat and args.days != 4:
        parser.error("An incoming repeat starts a full four-day block")
    weighted = args.weighted_pairs or args.incoming_repeat
    ordered = args.sum_pairs or weighted
    check_profiles(args.days, ordered)
    data = "".join(histogram()) if args.days == 4 else ""
    flags = subprocess.check_output(["pkg-config", "--cflags", "--libs", "gmpxx"], text=True)
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "check"
        subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O3",
                        f"-DFREE_DAYS={args.days}", f"-DEXTRA_OWNER={int(args.extra_owner)}",
                        f"-DCARRY_PAIR={int(args.carry_pair)}", f"-DSUM_PAIRS={int(ordered)}",
                        f"-DWEIGHTED_PAIRS={int(weighted)}",
                        f"-DINCOMING_REPEAT={int(args.incoming_repeat)}",
                        str(Path(__file__).with_suffix(".cpp")),
                        *shlex.split(flags), "-o", str(binary)], check=True)

        if args.audit_only:
            subprocess.run([str(binary), "audit"], check=True)
            return

        def run(m):
            subprocess.run([str(binary), str(m)], input=data, text=True, check=True)

        with ThreadPoolExecutor(max_workers=min(len(masks), args.jobs)) as pool:
            list(pool.map(run, masks))


if __name__ == "__main__":
    main()
