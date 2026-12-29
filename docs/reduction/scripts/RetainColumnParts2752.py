"""Split a load-six degree check and restore the normal output order."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import walk


def table(name, rows):
    print(f"def {name} : Batch Output := [")
    for pos, (key, w) in enumerate(rows):
        h = str(bool(key[-1])).lower()
        counts = ",".join(map(str, key[:-1]))
        end = "," if pos+1 < len(rows) else ""
        print(f"  (({h},⟨{counts}⟩),{w}){end}")
    print("]\n")


def emit(b, c, states, part):
    assert 4 <= b <= 6 and 0 <= c <= 4
    rows = [(k, w) for k, w in states if k[0]+k[1] == c]
    step = ["Fourth", "Fifth", "Sixth"][b-4]
    ident = f"{b}_{c}"
    if part == "join":
        for i in range(4):
            print(f"import Retain{step}Band{c}Part{i}62752")
    else:
        print("import RetainColumnParts2752")
        print(f"import Retain{step}Data62752")
    print("""
namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
""")
    if part == "join":
        table(f"targets{ident}", rows)
        lists = " ++ ".join(f"part{ident}_{i}" for i in range(4))
        lemmas = ", ".join(f"side{ident}_{i}" for i in range(4))
        print(f"""theorem sorted{ident} :
    radix stateIndex 27 ({lists}) = targets{ident} := by
  decide +kernel

theorem parts{ident} : fourParts 16 {b} 6 {c} full{b} = targets{ident} := by
  rw [fourParts, {lemmas}, sorted{ident}]""")
    else:
        i = int(part)
        assert 0 <= i < 4
        table(f"part{ident}_{i}", [(k, w) for k, w in rows if min(k[2], 3) == i])
        print(f"""theorem verify{ident}_{i} :
    Lookup.part book{c} 16 {b} 6 (side {c} {i}) full{b} = part{ident}_{i} := by
  decide +kernel

theorem side{ident}_{i} : slice 16 {b} 6 (side {c} {i}) full{b} = part{ident}_{i} := by
  rw [← Lookup.part_eq book{c}]
  exact verify{ident}_{i}""")
    print("\nend RetainPacked2752.Check6")


if __name__ == "__main__":
    b, c = map(int, sys.argv[1:3])
    emit(b, c, next(row[-1] for row in walk(16) if row[0] == b), sys.argv[3])
