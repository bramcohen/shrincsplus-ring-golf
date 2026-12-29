"""Check the published common numerators directly against the floored targets."""
import argparse
import ast
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from Uniform2754WorkerThreeSixInputs import WIDTHS, deck, weight
from RetainRefinedCaps2752 import convert


def read(path):
    return next(ast.literal_eval(node.value) for node in ast.parse(path.read_text()).body
                if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id == "UPPER")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bills", type=Path, default=here / "Uniform2754WorkerThreeWalkBill2752.py")
    upper = read(parser.parse_args().bills)
    tests = 0
    max_bits = 0
    spare = []
    for q in range(6, 29):
        for u, (m, e) in zip(WIDTHS, upper[q], strict=True):
            ticks, _ = convert(q, u, (m, e))
            factor, rem = divmod(deck(u, 1, q), deck(u, 7, q))
            assert rem == 0
            scale = weight(u, q)
            limit = ((ticks << 192) * deck(u, 7, q) * scale.denominator //
                     (10**9 * scale.numerator))
            target = factor * limit
            assert 0 < m << e <= target
            tests += 1
            max_bits = max(max_bits, target.bit_length())
            spare.append(((target - (m << e)).bit_length(), q, u))
    print(tests, max_bits, min(spare))


if __name__ == "__main__":
    main()
