"""Check joint upper endpoints, terminal arithmetic and the 2752 physical route."""
from fractions import Fraction
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2]/"src"
sys.path.insert(0, str(HERE))
from RetainSum2752 import read
from Uniform2754WorkerThreeWalkSum import read_prices

Z = (0, 0, 2476, 99114, 1428550, 11642131, 64101123, 262731538, 853310540,
     2254790807, 5109361148, 10245605278, 18011981976, 29410575206,
     41669444725, 52961936375, 62109081027, 71738497620, 76596985114,
     80755690361, 80756626307, 79153589667, 68040098169, 61246906280,
     56061161821, 42589395957, 44918944399, 33358983598)


def check(path):
    upper = read(path)
    for q, (z, _, _) in upper.items():
        assert 0 <= z <= Fraction(Z[q-1], 10**9), q
    assert len(Z) == 28 and sum(Z) == 918182971307 <= 918182972000
    print("Joint upper sum (exact binary64 endpoints)", sum(x[0] for x in upper.values()))
    print("Separate load ceilings in billionths", sum(Z))
    light = "Uniform2754ChainRadiusProofJointShiftLight"
    small = []
    for t, (suffix, name) in enumerate([("PriceThree","paidThree"),
                                         ("FourOnce","paidFourOnce"),
                                         ("FiveTotal","paidFive")], 2):
        body = (SRC/(light+suffix+".lean")).read_text()
        small.append(int(re.search(
            rf"theorem {name} : measured {t} ≤ (\d+)/10\^9", body)[1]))
    walk, _ = read_prices()
    terminal = [0,0]+small+[sum(walk[q]) for q in range(6,29)]
    assert len(terminal) == 28 and sum(terminal) == 105096406426
    note = (HERE.parent/"RetainJoint2752.md").read_text()
    totals = [int(n) for n in re.findall(r"^\| [^|]+ \| [^|]+ \| (\d+) \|$", note, re.M)]
    assert totals == small+[sum(terminal[5:19]),sum(terminal[19:])]
    assert sum(map(sum,walk.values())) == 103713903664
    f = 918182972000 + sum(terminal)
    assert f == 1023279378426 <= 1023280000000 < 1064020000000
    print("Terminal vector", terminal)
    print("F, F plus fee, room to 1064.02", f, f+123000000, 1064020000000-f)
    for suffix, edges in [
        ("Joint", [("fourCheck_joint","jointValid1")]),
        ("Natural", [("four_at_natural_four",n) for n in
                     ("fourCheck_joint","naturalChecked","posted_le_adjusted_four","combinedPrice")]
                    + [("four_total_at_four","four_at_natural_four"),
                       ("actualFour_total","four_total_at_four"),("actualFour_total","localFour26")]),
        ("M1", [("retain_natural","actualFour_total"),("retain_natural","retained_exact")])]:
        text = (SRC/("Uniform2752LocalFour"+suffix+".lean")).read_text()
        for lemma, used in edges:
            block = text.split("theorem "+lemma+" ",1)[1].split("\n\n",1)[0]
            assert used in block and "Current" not in block, (lemma, used)
    print("LocalFour references checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(sys.argv[1])
