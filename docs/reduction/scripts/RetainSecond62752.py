"""Generate the ordinary columns from the verified width-16 first step."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import digits, refined
from RetainStart62752 import certificate


def columns():
    for lo, hi in [(0, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6)]:
        for (k, x, y, z, tx, ty, tz, inc), weight in sorted(certificate(lo, hi).items()):
            n = 6-k-x
            word = refined(16, 2, n, y, z, ty, tz, 6)
            for e, late, d in sorted(digits(word, n, 6, 96), key=lambda t: (t[0]+t[1], t[0])):
                rem = min(y, n-e-late)
                yield (k, x, rem, e+late, tx, ty if rem else 0, inc, 1, e), weight*d


def show(key, w):
    k, x, rem, n, tx, ty, inc, seen, e = key
    h = str(bool(inc)).lower()
    j = str(bool(seen)).lower()
    return f"  ((⟨{k},{x},{tx},{rem},{ty},{n},{h},{j}⟩,{e}),{w})"


if __name__ == "__main__":
    rows = list(columns())
    assert len(rows) == 1469
    print("""import RetainStartJoin62752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000
def secondInputs : Batch Column := [""")
    print(",\n".join(show(k, w) for k, w in rows)+"]")
    print("""theorem secondInputs_eq :
    expand (regularGood 16 2 6) checked = secondInputs := by decide +kernel

theorem secondRest_eq : expand (regularRest 16 2 6) checked = [] := by decide +kernel
end RetainPacked2752.Check6""")
