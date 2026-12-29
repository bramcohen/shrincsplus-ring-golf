"""Split long ordinary expansions at state boundaries before radix collection."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import ordinary, walk
from RetainSecond62752 import show


def chunks(b, states, limit):
    current = Counter()
    count = size = 0
    for state in states:
        part = list(ordinary(16, b, [state]))
        if count and size + len(part) > limit:
            yield count, size, current
            current = Counter()
            count = size = 0
        for key, mass in part:
            current[key] += mass
        count += 1
        size += len(part)
    yield count, size, current


def emit(b, c, states, limit=3000):
    assert 4 <= b <= 6 and 0 <= c <= 6
    xs = [(k, w) for k, w in states if k[0]+k[1] == c]
    blocks = list(chunks(b, xs, limit))
    assert sum(n for n, _, _ in blocks) == len(xs)
    step = ["Third", "Fourth", "Fifth"][b-4]
    print(f"""import RetainSplit2752
import Retain{step}Band{c}62752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
""")
    root = f"targets{b-1}_{c}"
    rest = root
    proof = ""
    names = []
    for i, (n, size, rows) in enumerate(blocks):
        name = f"block{b}_{c}_{i}"
        names.append(name)
        print(f"/-- {n} states, {size} contributions. -/")
        print(f"def {name} : Batch Column := [")
        print(",\n".join(show(key, w) for key, w in sorted(rows.items()))+"]")
        if i+1 == len(blocks):
            source = rest
            proof += f"{name}_ok" + ")"*i
        else:
            source = f"({rest}.take {n})"
            proof += f"Encodes.splitAt {rest} {n} {name}_ok (\n    "
            rest = f"({rest}.drop {n})"
        print(f"""
theorem {name}_ok : Encodes 16 {b} 6 {source} {name} := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel
""")
    expr = names[-1]
    for name in reversed(names[:-1]):
        expr = f"{name} ++ ({expr})"
    print(f"""def reduced{b}_{c} : Batch Column := {expr}

theorem encoded{b}_{c} : Encodes 16 {b} 6 {root} reduced{b}_{c} :=
  {proof}

end RetainPacked2752.Check6""")


if __name__ == "__main__":
    b, c = map(int, sys.argv[1:])
    emit(b, c, next(row[-1] for row in walk(16) if row[0] == b-1))
