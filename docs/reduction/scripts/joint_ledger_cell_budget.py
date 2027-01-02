"""Check the scalar packing budget and count the installed arrival domain."""

from fractions import Fraction
from math import factorial, lcm
from pathlib import Path
import re
import sys


def check_cell_budget() -> None:
    weight_denom = 4096 * lcm(*range(1, 15)) * 32**14
    mass = 2**320
    rate_units = 2**18 // 32
    multiple = sum(Fraction(rate_units, 1024)**m / factorial(m) for m in range(5))
    rounding = 5 * 4 * 17 * weight_denom * rate_units**4
    if multiple != 297 or multiple * weight_denom * mass + rounding >= 2**429:
        raise ValueError("Scalar budget exceeds the stated field bound")
    print(f"site cap {2**18}, non-rounding multiple {multiple}, strict field exponent 429")


def check_case_domain(source: str) -> None:
    digits = {
        (int(k), int(q)): (int(plain, 16), int(triple, 16))
        for k, q, plain, triple in re.findall(
            r"\| (\d+), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)", source
        )
    }
    if set(digits) != {(k, q) for k in range(3) for q in range(4, 29)}:
        raise ValueError("Unexpected width/load pairs in the installed plan")
    menus = [[], [4], [2, 6], [1, 3, 7], [1, 2, 4, 8], [1, 2, 3, 6, 12]]
    counts = []
    for (k, q), (plain, triple) in digits.items():
        count = 0
        for first, code in [(1, plain), (5 - k, triple)]:
            for date in range(first, 28):
                menu = menus[code // 6**date % 6]
                count += 1 + sum(cap < q for cap in menu)
        counts.append(count)
    print(
        f"{len(counts)} width/load pairs, {sum(counts)} cases, "
        f"{min(counts)} to {max(counts)} per pair, {sum(counts) * 4 * 44} arrival entries"
    )


if __name__ == "__main__":
    check_cell_budget()
    check_case_domain(Path(sys.argv[1]).read_text())
