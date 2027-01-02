"""Replay the tail divisor calculation against the installed core constant."""

from math import factorial
from pathlib import Path
import re
import sys


def trailing_twos(n: int) -> int:
    return (n & -n).bit_length() - 1


def check_shape(mass: int, before: int, k: int) -> str:
    exponents = {}
    visits = 0
    for support in (False, True):
        for forced in (0, 1):
            for c in range(min(before + 1, 29)):
                for m in range(15 - forced if support else 1):
                    exponent = 4 * (c + m + forced) + 4 * max(c - k, 0) + 17 * m
                    divisor = 2**exponent * factorial(m)
                    if mass % divisor:
                        raise ValueError(f"Nondividing loop term {(before, k, c, m, forced)}")
                    visits += 1
                    exponents[(c, m, forced)] = exponent
    return f"({before}, {k}): {visits} visits, {len(exponents)} terms, exponent {max(exponents.values())}"


def main() -> None:
    source = Path(sys.argv[1]).read_text()
    match = re.search(r"431, 5, 16,\s+(\d+),\s+2048⟩", source)
    if match is None:
        raise ValueError("Could not find the installed core constants")
    mass = int(match[1])
    old = 16**43 * 16**28 * (2 * 2048 * 32)**14 * factorial(14)
    if mass != 2**416 * factorial(14) or mass % old == 0:
        raise ValueError("Unexpected installed mass or divisibility of the old product")
    print(f"old valuation {trailing_twos(old)}; mass valuation {trailing_twos(mass)}")
    shapes = [(33, 29), (18, 7), (12, 4)]
    print(" | ".join(check_shape(mass, before, k) for before, k in shapes))


if __name__ == "__main__":
    main()
