"""Generate the sorted width-16 input columns for load six."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import digits, streams, young


def columns():
    rows = Counter()
    for k, x, y, tx, ty, word, bits in young(16, 1, next(streams(16, 6)), 6):
        for e, late, weight in digits(word, 6-k-x, 6, bits):
            rem = min(y, 6-x-k-e-late)
            rows[k, x, rem, e+late, tx, ty if rem else 0, e] += weight
    return rows


if __name__ == "__main__":
    rows = columns()
    assert len(rows) == 182
    print("""import RetainFastCheck2752
namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
def seed : Batch Column := [""")
    print(",\n".join(
        f"  ((⟨{k},{x},{a},{r},{t},{n},false,false⟩,{e}),{d})"
        for (k, x, r, n, a, t, e), d in sorted(rows.items())
    ) + "]")
    print("""def reduced := seed.foldr RetainBatch2752.attach []
theorem seed_eq : radix (fun x => rowIndex x.1) 26 c6 = seed := by decide +kernel
theorem reduced_eq : b6 = reduced := by rw [b6, seed_eq]; rfl
end RetainPacked2752.Check6""")
