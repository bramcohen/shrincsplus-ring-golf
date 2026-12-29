"""Materialize the first transition at the two larger widths using the same degree split."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainStart62752 import certificate
from RetainForward2752 import digits, streams, young

RANGES = [(0, 1)] + [(i, i) for i in range(2, 7)]


def head(u, deps):
    assert u in (32, 64)
    return "".join("import " + d + "\n" for d in deps) + f"""
namespace RetainPacked2752.Width{u}Q6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

"""


def seed(u):
    data = Counter()
    for k, x, y, tx, ty, word, bits in young(u, 1, next(streams(u, 6)), 6):
        for e, late, weight in digits(word, 6-k-x, 6, bits):
            rem = min(y, 6-x-k-e-late)
            data[k, x, rem, e+late, tx, ty if rem else 0, e] += weight
    assert len(data) == 182
    rows = ",\n".join(
        f"  ((⟨{k},{x},{a},{r},{t},{n},false,false⟩,{e}),{d})"
        for (k, x, r, n, a, t, e), d in sorted(data.items()))
    return head(u, [f"RetainWideInput{u}62752", "RetainBands2752"]) + f"""def seed : Batch Column := [
{rows}]

def reduced := seed.foldr RetainBatch2752.attach []

theorem seed_eq :
    radix (fun x => rowIndex x.1) 26
      (expand (freshColumns 6) (youngList {u} 1 6 (mass config6 0))) = seed := by
  decide +kernel

theorem firstRows_eq : firstRows config6 = reduced := by
  unfold reduced
  rw [← seed_eq]
  rfl

end RetainPacked2752.Width{u}Q6
"""


def band(u, lo, hi):
    assert (lo, hi) in RANGES
    rows = []
    for key, w in sorted(certificate(lo, hi, u).items()):
        if w:
            h = str(bool(key[-1])).lower()
            state = ",".join(map(str, key[:-1]))
            rows.append(f"  (({h},⟨{state}⟩),{w})")
    body = ",\n".join(rows)
    return head(u, [f"RetainWideSeed{u}62752"]) + f"""def rows{lo}{hi} : Batch Output := [
{body}]

theorem rows{lo}{hi}_eq : band {u} 1 6 {lo} {hi} reduced = rows{lo}{hi} := by
  decide +kernel

end RetainPacked2752.Width{u}Q6
"""


def join(u):
    deps = [f"RetainWideStart{u}_{a}{b}62752" for a, b in RANGES]
    expr = " ++ ".join(f"rows{a}{b}" for a, b in RANGES)
    proof = "".join(f"  rw [join_band F {u} 1 6 0 {i} {i+1} (by decide) (by decide) reduced, append_eq]\n"
                     for i in range(5, 0, -1))
    eqs = ", ".join(f"rows{a}{b}_eq" for a, b in RANGES)
    return head(u, deps) + f"""def checked : Batch Output := {expr}

theorem checked_eq (F : Output → Nat) :
    value F (common config6 2) = value F checked := by
  rw [first_eq, firstRows_eq]
  change value F (band {u} 1 6 0 6 reduced) = _
{proof}  simp only [checked, append_eq, {eqs}, Nat.add_assoc]

end RetainPacked2752.Width{u}Q6
"""


if __name__ == "__main__":
    u = int(sys.argv[1])
    cmd = sys.argv[2]
    if cmd == "seed":
        print(seed(u), end="")
    elif cmd == "join":
        print(join(u), end="")
    else:
        print(band(u, *map(int, cmd)), end="")
