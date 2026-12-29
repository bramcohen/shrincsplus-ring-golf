"""Materialize the direct width-16 terminal input at load six."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import streams


def emit():
    direct = list(streams(16, 6))[6]
    rows = sorted((k, w) for k, w in direct.items() if w)
    print("""import RetainSeventh2752
import RetainFresh62752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def direct7 : Batch Output := [""")
    for pos, (key, weight) in enumerate(rows):
        counts = ",".join(map(str, key))
        end = "," if pos+1 < len(rows) else ""
        print(f"  ((false,⟨{counts}⟩),{weight}){end}")
    print("""]

theorem direct7_eq : seventh 6 (mass s6 6) = direct7 := by
  rw [← cachedMass_eq]
  decide +kernel

end RetainPacked2752.Check6""")


if __name__ == "__main__":
    emit()
