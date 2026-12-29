"""Check the retained terminal comparison and add the tagged walk prices."""
import argparse
import re
import subprocess
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeWalkSum import check_logs, read_prices


def masks():
    sizes = set()
    rows = 0
    for inc, first, d, m in product(range(2), range(2), range(4), range(16)):
        if not (m >> d) & 1:
            continue
        due = 2 * (m % (1 << d)) + inc
        if first and not due:
            continue
        slots = [j for j in range(4) if due >> j & 1]
        assert len(slots) == due.bit_count()
        sizes.add(len(slots))
        rows += 1
    assert sizes == set(range(5))
    return rows, sorted(sizes)


def support():
    """Test the scalar inequalities after the factory support argument.

    Only c = E+L is used. Each c admits a split, including both extremes.
    The test deliberately includes mu beyond the selectPrice cutoff.
    """
    rows, sizes = masks()
    count = excess = 0
    for q in range(3, 29):
        for b in range(q + 1):
            population = q - b
            for c in range(population + 1):
                for f in sizes:
                    if not 2*f <= c < 26 + 2*f:
                        continue
                    for s in range(population - f + 1):
                        assert s + b + f <= q
                        last = min(f, q - s - b - f)
                        assert 0 <= last <= f
                        for j in range(f + 1):
                            mu = f + j
                            assert s + b <= q and mu <= q - b
                            assert (j > last) == (s + b + mu > q)
                            if mu == 0:
                                assert f == 0 and j == 0
                            else:
                                assert 0 < f <= mu <= 2*f
                            count += 1
                            excess += j > last
    assert excess > 0
    print("selected masks", rows, "scalar cases", count, "above cutoff", excess)


def regenerate(prices):
    """Run the same two exact drivers used by Walk and LastWalk."""
    with TemporaryDirectory() as tmp:
        paths = []
        for name, loads in (("Walk", range(3, 13)), ("HighWalk", range(13, 29))):
            script = HERE / f"Uniform2754WorkerThree{name}.py"
            path = Path(tmp) / name
            paths.append(path)
            with path.open("w") as log:
                subprocess.run(
                    [sys.executable, "-IBu", str(script), *map(str, loads)],
                    stdout=log, check=True,
                )
        check_logs(paths, prices)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="regenerate all 624 prices")
    parser.add_argument("logs", nargs="*", type=Path, help="all raw walk transcripts")
    args = parser.parse_args()
    if args.full and args.logs:
        parser.error("choose either --full or existing logs")
    support()
    prices, _ = read_prices()
    if args.full:
        regenerate(prices)
    elif args.logs:
        check_logs(args.logs, prices)
    else:
        print("using the four published walk tables")
    assert sorted(prices) == list(range(3, 29))
    source = (SRC / "Uniform2754ChainRadiusProofTenBudget.lean").read_text()
    match = re.search(r"def target : ℚ := (\d+) / 10\^(\d+)", source)
    assert match
    target = Fraction(int(match[1]), 10 ** int(match[2]))
    total = 0
    for q, row in sorted(prices.items()):
        amount = sum(row)
        print("load", q, "index", q - 1, "upper", amount)
        total += amount
    assert total == 103_713_903_664
    balance = target * 10**9 - total
    assert balance == 13_865_002_336
    print("billionths of a micro-unit", total, "balance", balance)


if __name__ == "__main__":
    main()
