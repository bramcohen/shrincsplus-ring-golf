"""Add the four terminal tables and optionally match complete Walk transcripts."""

import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeWarm import EXCESS, FIRST, OFFSET, REFERENCE, TAIL, TERMINAL


def read_prices():
    source = HERE.parents[2] / "src/Uniform2754ChainRadiusProofJointShiftForecast.lean"
    body = source.read_text(encoding="utf-8").split("def fiveReference ", 1)[1]
    reference = tuple(map(int, re.search(r"\[([\d,\s]+)\]", body)[1].split(",")))
    assert len(reference) == 28 and reference[:5] == (0, 0, *FIRST)
    assert sum(reference) == REFERENCE

    prices = {}
    for stem, last in (("Walk", 9), ("Spill", 12), ("HighWalk", 19), ("LastWalk", 28)):
        note = HERE.parent / f"Uniform2754WorkerThree{stem}.md"
        table = note.read_text(encoding="utf-8").split("| q | Width 16 |", 1)[1]
        rows = table.split("\n\n", 1)[0].splitlines()[2:]
        for row in rows:
            q, a, b, c, total, *ref = map(int, row.strip("|").replace(",", "").split("|"))
            assert q == len(prices) + 3 and min(a, b, c) >= 0 and a + b + c == total
            assert ref == ([] if q <= 9 else [reference[q - 1]])
            prices[q] = (a, b, c)
        assert len(prices) == last - 2
    return prices, reference


def check_logs(files, prices):
    seen = set()
    for path in files:
        q = None
        subtotal = 0
        complete = False
        for line in path.read_text(encoding="utf-8").splitlines():
            fields = line.split()
            if line.startswith("load ") and fields[2] == "policy":
                assert q is None and not complete
                q = int(fields[1])
                assert q in prices and q not in seen
                widths = []
            elif line.startswith("stages "):
                assert q is not None and len(fields) == 12 and fields[10] == "sum"
                assert int(fields[1]) == (16 << len(widths))
                stages = tuple(map(int, fields[2:10]))
                assert min(stages) >= 0 and stages[-1] == 0
                assert sum(stages) == int(fields[-1])
                widths.append(sum(stages))
            elif line.startswith("load ") and fields[2] == "total":
                assert q == int(fields[1]) and tuple(widths) == prices[q]
                assert sum(widths) == int(fields[3])
                seen.add(q)
                subtotal += sum(widths)
                q = None
            elif line.startswith("total in billionths of a micro-unit "):
                assert not complete and q is None and subtotal == int(fields[-1])
                complete = True
        assert complete and q is None and subtotal > 0, path
    assert seen == set(prices)
    print("checked stage prices", len(seen) * 3 * 8)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="*", type=Path)
    logs = parser.parse_args().logs
    prices, reference = read_prices()
    if logs:
        check_logs(logs, prices)
    for start, end in ((3, 5), (6, 9), (10, 12), (13, 19), (20, 28), (6, 28), (1, 28)):
        amount = sum(sum(prices[q]) for q in range(max(start, 3), end + 1))
        base = sum(reference[start - 1 : end])
        print(start, end, "upper", amount, "reference", base, "difference", amount - base)
    total = sum(map(sum, prices.values()))
    large = total - sum(sum(prices[q]) for q in (3, 4, 5))
    alternative = large + sum(FIRST) + sum(EXCESS)
    assert total <= alternative <= TERMINAL
    for value in (total, alternative):
        print("terminal", value, "balance", TERMINAL - value)
    print("conditional posted four", sum(OFFSET) + TAIL + total)


if __name__ == "__main__":
    main()
