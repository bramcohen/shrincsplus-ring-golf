"""Check the independent raw input from the second start at width 16."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import digits, streams, young
from RetainSecond62752 import show


def fresh():
    prefix = list(streams(16, 6))[1]
    for k, x, y, tx, ty, word, bits in sorted(young(16, 2, prefix, 6)):
        for e, late, mass in sorted(digits(word, 6-k-x, 6, bits), key=lambda s: (s[0]+s[1], s[0])):
            rem = min(y, 6-k-x-e-late)
            yield (k, x, rem, e+late, tx, ty if rem else 0, 0, 0, e), mass


if __name__ == "__main__":
    rows = list(fresh())
    assert len(rows) == 861
    print("""namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
def fresh2 : Batch Column := [""")
    print(",\n".join(show(key, w) for key, w in rows)+"]")
    print("""theorem fresh2_cached :
      (expand (freshColumns 6) (youngList 16 2 6 (cachedMass s6 1))) = fresh2 := by decide +kernel
end RetainPacked2752.Check6""")
