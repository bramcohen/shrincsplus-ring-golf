"""Emit the direct load-six inputs at width 32 or 64."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import streams
from Uniform2754WorkerThreeSixPrefix import settings


def emit(u):
    assert u in (32, 64)
    e, t = settings(u, 6)
    config = f"⟨{u},6,{e},{t},WarmCore.Cube{u}B1.data,WarmCore.Cube16B7.data⟩"
    direct = list(streams(u, 6))[6]
    rows = sorted((k, w) for k, w in direct.items() if w)
    assert len(rows) == 833
    data = ",\n".join(f"  ((false,⟨{','.join(map(str, key))}⟩),{w})" for key, w in rows)
    return f"""import RetainSeventh2752
import RetainFresh62752
import Uniform2754ChainWarmProofTraceCube{u}B1

namespace RetainPacked2752.Width{u}Q6
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def config6 : Config := {config}

def direct7 : Batch Output := [
{data}
]

theorem direct7_eq : seventh 6 (mass config6 6) = direct7 := by
  rw [← cachedMass_eq]
  decide +kernel

end RetainPacked2752.Width{u}Q6
"""


if __name__ == "__main__":
    print(emit(int(sys.argv[1])), end="")
