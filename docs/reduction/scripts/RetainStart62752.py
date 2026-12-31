"""Emit a raw sorted kernel witness for the first load-six transition."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import digits, kind, scale, streams, terms, young


def certificate(lo, hi, width=16):
    q, b = 6, 1
    den, _ = scale(width, b)
    rows = Counter()
    for k, x, y, tx, ty, word, bits in young(width, b, next(streams(width, q)), q):
        for e, late, mass in digits(word, q-k-x, q, bits):
            c = k+e+late
            if not lo <= c <= hi:
                continue
            rem = min(y, q-x-c)
            factor = mass * den**(q-e-late) * (16*255)**(q-c)
            for h, s, tag, value in terms(kind(width, b), k, e, late, 0, 0):
                state = s, c-s, x, rem, tag, tx, ty if rem else 0, h
                rows[state] += factor * value
    return rows


def emit(lo, hi):
    assert 0 <= lo <= hi <= 6
    rows = certificate(lo, hi)
    print("""import RetainCached2752
import RetainFastCheck2752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000""")
    print(f"def exactRows{lo}{hi} : Batch Output := [")
    lines = []
    for state, mass in sorted(rows.items()):
        if mass:
            flag = "true" if state[-1] else "false"
            counts = ",".join(map(str, state[:-1]))
            lines.append(f"  (({flag},⟨{counts}⟩),{mass})")
    print(",\n".join(lines)+"]")
    print(f"""theorem rows{lo}{hi} :
    radix stateIndex 27 (render (cachedVec 16 1 6)
      (b6.filter fun x => decide ({lo} ≤ x.1.k+x.1.n ∧ x.1.k+x.1.n ≤ {hi}))) = exactRows{lo}{hi} := by
  decide +kernel
end RetainPacked2752.Check6""")


if __name__ == "__main__":
    emit(*map(int, sys.argv[1:]))
