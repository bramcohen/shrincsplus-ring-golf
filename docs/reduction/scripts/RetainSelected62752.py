"""Generate fully checked mask-selection lists for one load-six triple."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainRawSupport62752 import raw


def counts():
    expected = [(1, 1), (50, 28), (238, 47), (753, 74),
                (1780, 115), (3532, 150), (6556, 200)]
    for c, pair in enumerate(expected):
        sizes = [len(raw(k, e, c-k-e, off))
                 for k in range(c+1) for e in range(c-k+1) for off in range(3)]
        assert (sum(sizes), max(sizes)) == pair
        print(c, len(sizes), *pair)


def emit(k, e, late):
    assert min(k, e, late) >= 0 and k+e+late <= 6
    print(f"""import RetainIndexed{k}{e}{late}62752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
""")
    for off, flags in enumerate(["false false", "true false", "false true"]):
        rows = sorted(((d, s, m, r), z) for (r, d, m, s), z in raw(k, e, late, off).items())
        name = f"selected{k}{e}{late}_{off}"
        print(f"def {name} : Batch Key := [")
        for i, ((d, s, m, r), z) in enumerate(rows):
            suffix = "," if i+1 < len(rows) else ""
            print(f"  (({d},{s},{m},{r}),{z}){suffix}")
        print(f"""]

theorem {name}_eq :
    entries 16 6 {k} {e} {late} {flags} = {name} := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b{k}{e}{late}]
  decide +kernel
""")
    print("end RetainPacked2752.Selection")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        counts()
    else:
        emit(*map(int, sys.argv[1:]))
