"""Emit the exact degree checks at width 16 after step two."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import walk


def emit(b, c, states):
    assert 3 <= b <= 6 and 0 <= c <= 6
    rows = [(k, w) for k, w in states if k[0]+k[1] == c]
    assert rows == sorted(rows)
    step = ["Third", "Fourth", "Fifth", "Sixth"][b-3]
    parent = f"Retain{step}Data62752" if b == 3 or c < 5 else f"RetainCondense{b}{c}2752"
    if b == 3 and c >= 5:
        print(f"import RetainSecondBand{c}62752")
    print(f"""import {parent}

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def targets{b}_{c} : Batch Output := [""")
    for pos, (key, w) in enumerate(rows):
        h = str(bool(key[-1])).lower()
        counts = ",".join(map(str, key[:-1]))
        end = "," if pos+1 < len(rows) else ""
        print(f"  (({h},⟨{counts}⟩),{w}){end}")
    print(f"""]

theorem verify{b}_{c} :
    Lookup.part book{c} 16 {b} 6 (interval {c} {c}) full{b} = targets{b}_{c} := by
  decide +kernel

theorem targets{b}_{c}_eq : band{b} {c} {c} = targets{b}_{c} := by
  rw [band{b}, ← Lookup.part_eq book{c}]
  exact verify{b}_{c}

end RetainPacked2752.Check6""")


if __name__ == "__main__":
    b, c = map(int, sys.argv[1:])
    emit(b, c, next(row[-1] for row in walk(16) if row[0] == b))
