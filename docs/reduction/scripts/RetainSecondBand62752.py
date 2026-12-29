"""Generate an exact second-step output band using the shared middle ranks."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainSecond62752 import columns
from RetainForward2752 import terms, kind, scale
from RetainFresh62752 import fresh


def exact_rows(m):
    rows = Counter()
    den = scale(16, 2)[0]
    prefix = scale(16, 1)[0]**6 * 8 * (16*255)**7
    for entries, weight in [(columns(), 1), (fresh(), prefix)]:
        for (k, x, rem, n, tx, ty, inc, seen, e), w in entries:
            if k+n != m:
                continue
            coeff = w * weight * den**(6-n) * (16*1445)**(6-k-n)
            for h, s, tag, v in terms(kind(16, 2), k, e, n-e, inc, seen):
                rows[s, m-s, x, rem, tag, tx, ty, h] += coeff*v
    assert len(rows) == [0, 152, 269, 458, 335, 156, 35][m]
    return rows


def emit(m, files):
    rows = exact_rows(m)
    print("import RetainSecondJoin62752\nimport RetainShared2752")
    book = "Lookup.empty"
    for name in files:
        a, b, c = name
        assert int(a) == m
        print(f"import RetainRank{name}2752")
        book = f"(Lookup.Degree{a}From{b}To{c}.insert {book})"
    print(f"""
namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

def book{m} := {book}
def targets{m} : Batch Output := [""")
    for pos, (key, w) in enumerate(sorted(rows.items())):
        h = str(bool(key[-1])).lower()
        counts = ",".join(map(str, key[:-1]))
        end = "," if pos+1 < len(rows) else ""
        print(f"  (({h},⟨{counts}⟩),{w}){end}")
    print(f"""]

theorem verify{m} : Lookup.part book{m} 16 2 6 (interval {m} {m}) full2 = targets{m} := by
  decide +kernel

theorem targets{m}_eq : band2 {m} {m} = targets{m} := by
  rw [band2, ← Lookup.part_eq book{m}]
  exact verify{m}

end RetainPacked2752.Check6""")


if __name__ == "__main__":
    emit(int(sys.argv[1]), sys.argv[2:])
