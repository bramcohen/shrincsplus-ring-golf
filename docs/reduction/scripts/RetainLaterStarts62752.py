"""Generate exact width-16 raw start certificates after step two."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import starts, streams
from RetainSecond62752 import show


def emit(b):
    assert 3 <= b <= 6
    rows = list(starts(16, b, list(streams(16, 6))[b-1]))
    assert len(rows) == 1435
    print(f"""import RetainFresh62752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def fresh{b} : Batch Column := [""")
    print(",\n".join(show(key, w) for key, w in rows)+"]")
    print(f"""
theorem fresh{b}_cached :
    expand (freshColumns 6) (youngList 16 {b} 6 (cachedMass s6 {b-1})) = fresh{b} := by
  decide +kernel

theorem fresh{b}_eq :
    expand (freshColumns 6) (youngList 16 {b} 6 (mass s6 {b-1})) = fresh{b} := by
  rw [← cachedMass_eq]
  exact fresh{b}_cached

end RetainPacked2752.Check6""")


if __name__ == "__main__":
    emit(int(sys.argv[1]))
