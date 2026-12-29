"""Emit the direct inputs at loads seven through nine."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import streams
from Uniform2754WorkerThreeSixPrefix import settings


def emit(q, u):
    assert q in (7, 8, 9) and u in (16, 32, 64)
    e, t = settings(u, q)
    config = f"⟨{u},{q},{e},{t},WarmCore.Cube{u}B1.data,WarmCore.Cube16B7.data⟩"
    direct = list(streams(u, q))[6]
    rows = sorted((k, w) for k, w in direct.items() if w)
    assert len(rows) == {7: 1408, 8: 2241, 9: 3400}[q]
    for (k, x, y, z, a, b, c), mass in rows:
        assert min(k, x, y, z, a, b, c) >= 0 and k+x+y+z <= q and mass > 0
        assert a <= min(x, 1) and b <= min(y, 1) and c <= min(z, 1)
    data = ",\n".join(f"  ((false,⟨{','.join(map(str, key))}⟩),{w})" for key, w in rows)
    return f"""import RetainSeventh2752
import RetainFresh62752
import Uniform2754ChainWarmProofTraceCube{u}B1

namespace RetainPacked2752.Width{u}Q{q}
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def config{q} : Config := {config}

def direct7 : Batch Output := [
{data}
]

theorem direct7_eq : seventh {q} (mass config{q} 6) = direct7 := by
  rw [← cachedMass_eq]
  decide +kernel

end RetainPacked2752.Width{u}Q{q}
"""


if __name__ == "__main__":
    print(emit(*map(int, sys.argv[1:])), end="")
