"""Generate the two Lean lists for RetainJointPort2752 from source inputs.

Run with python3 -I -B docs/reduction/scripts/RetainJointTables2752.py "$B/hi".
Use --compare path/to/RetainJointPort2752.md to require an exact match.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from RetainSum2752 import read
from Uniform2754WorkerThreeWalkSum import read_prices


def direct(path):
    rows = read(path)
    result = [0, 0]
    for q, line in enumerate(path.read_text().splitlines(), 3):
        literal = line.split()[1]
        m = re.fullmatch(r"0x([1-9a-f])(?:\.([a-f0-9]+))?p([+-]\d+)", literal)
        assert m, (q, literal)
        fraction = m[2] or ""
        exact = Fraction(int(m[1]+fraction, 16), 16**len(fraction)) * Fraction(2)**int(m[3])
        assert rows[q][0] == exact > 0
        scaled = exact * 2**71
        assert scaled.denominator == 1
        result.append(scaled.numerator)
    assert len(result) == 28
    assert sum(result)*10**6 <= 918182972*2**71
    return result


def terminal():
    values = [0, 0]
    for module, lemma in [("PriceThree","paidThree"), ("FourOnce","paidFourOnce"),
                          ("FiveTotal","paidFive")]:
        src = HERE.parents[2]/"src"/("Uniform2754ChainRadiusProofJointShiftLight"+module+".lean")
        pattern = rf"theorem {lemma} : measured {len(values)} ≤ (\d+)/10\^9"
        values.append(int(re.search(pattern, src.read_text())[1]))
    prices, _ = read_prices()
    values.extend(sum(prices[q]) for q in range(6,29))
    assert len(values) == 28 and sum(values) == 105096406426
    return values


def format_tables(z, t):
    nums = [hex(x) for x in z[2:]]
    lines = [", ".join(nums[i:i+3]) for i in range(0,len(nums),3)]
    rows = [", ".join(map(str,t[a:b])) for a,b in [(0,8),(8,14),(14,19),(19,24),(24,28)]]
    return ("def numerators : List ℕ :=\n  [0, 0,\n   " + ",\n   ".join(lines) +
            "]\n\ndef terminalTicks : List ℕ :=\n  [" + ",\n   ".join(rows) + "]")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upper", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    tables = format_tables(direct(args.upper), terminal())
    if args.compare:
        assert tables in args.compare.read_text(), "Generated tables differ from port"
    print(tables)
