"""Generate reduced ordinary input blocks for the third width-16 step."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import ordinary
from RetainSecond62752 import show
from RetainSecondBand62752 import exact_rows


def emit(c):
    states = sorted(exact_rows(c).items())
    rows = Counter()
    size = 0
    for key, mass in ordinary(16, 3, states):
        rows[key] += mass
        size += 1
    print(f"""import RetainCondense2752
import RetainSecondBand{c}62752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

/-- {len(states)} states, {size} ordinary contributions, {len(rows)} distinct columns. -/
def reduced3_{c} : Batch Column := [""")
    print(",\n".join(show(key, mass) for key, mass in sorted(rows.items()))+"]")
    print(f"""
theorem encoded3_{c} : Encodes 16 3 6 targets{c} reduced3_{c} := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

end RetainPacked2752.Check6""")


if __name__ == "__main__":
    emit(int(sys.argv[1]))
