"""Check the proposed Walk numerators directly against firstLimit."""
from fractions import Fraction
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeWalkBill2752 as bill


def population(u, q):
    v = 2**192 * 4096**q * 8 * 23120**(q+1) * 10**6 * 2**320
    for b in range(6, 0, -1):
        d = 4096
        if b <= 4:
            d *= (u-1) * (1, 1, 2, 32)[b-1]
        v *= d**q * 8 * (16 * (255 if b < 2 else 1445))**(q+1)
    return v


def main():
    assert __debug__
    caps = (SRC / "RetainRefinedCaps2752.lean").read_text().split("def widthTicks")[0]
    rows = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+), (\d+)\)", caps)]
    assert len(rows) == 23
    pool = (SRC / "Alias29Pooled.lean").read_text()
    den = 4233566932182983561830534051091732347198977301038435044941933865368420008067072
    margins = []
    for q in range(6, 29):
        for i, u in enumerate((16, 32, 64)):
            m, e = bill.UPPER[q][i]
            cap = rows[q-6][i]
            row = re.search(r"if k = %d then \[([0-9, ]+)\]" % i, pool)[1]
            atom = 13259844660446897677660399132889935970306396484375 * (223142400, 86906880, 2649600)[i]
            a = atom * int(row.split(",")[q])
            assert Fraction(a, den) == bill.weight(u, q)
            v = population(u, q)
            assert v == bill.D * bill.deck(u, 1, q)
            limit = cap * den * v // (10**9 * a)
            assert (cap-1) * den * v // (10**9 * a) < (m << e) <= limit
            margins.append((Fraction(limit - (m << e), limit), q, u))
    f, q, u = min(margins)
    print(len(margins), sum(map(sum, rows)), float(f), q, u)


if __name__ == "__main__":
    main()
