"""Materialize the first transition at the two larger widths using the same degree split."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainStart62752 import certificate
from RetainFirstRank2752 import patch
from RetainForward2752 import digits, streams, young, kind, scale, terms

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


def partition(u, c):
    parts = [Counter() for _ in range(6)]
    den = scale(u, 1)[0]
    for k, x, y, tx, ty, word, bits in young(u, 1, next(streams(u, 6)), 6):
        for e, late, mass in digits(word, 6-k-x, 6, bits):
            if k+e+late != c:
                continue
            rem = min(y, 6-x-c)
            factor = mass * den**(6-e-late) * (16*255)**(6-c)
            for h, dest, tag, v in terms(kind(u, 1), k, e, late, 0, 0):
                key = dest, c-dest, x, rem, tag, tx, ty if rem else 0, h
                parts[min(k, 5)][key] += factor*v
    assert sum(parts, Counter()) == certificate(c, c, u)
    return parts


def output(rows):
    data = []
    for key, w in sorted(rows.items()):
        if w:
            h = str(bool(key[-1])).lower()
            state = ",".join(map(str, key[:-1]))
            data.append(f"  (({h},⟨{state}⟩),{w})")
    return ",\n".join(data)


def split_band(u, c):
    deps = [f"RetainWideSeed{u}62752", "RetainStartParts2752"]
    modules = []
    names = []
    for i, part in enumerate(partition(u, c)):
        name = f"keep{c}_{i}"
        names.append(name)
        mod = f"RetainWideKeep{u}_{c}{i}62752"
        modules.append(mod)
        s = head(u, deps) + f"""def {name} : Batch Output := [
{output(part)}]

theorem {name}_eq : keepBand {u} 6 {c} {i} {i} reduced = {name} := by
  decide +kernel

end RetainPacked2752.Width{u}Q6
"""
        yield mod, patch(c, i, s) if u == 64 else s
    label = f"rows{c}{c}"
    eqs = ", ".join(n+"_eq" for n in names)
    yield f"RetainWideStart{u}_{c}{c}62752", head(u, modules) + f"""def {label} : Batch Output := [
{output(certificate(c, c, u))}]

theorem {label}_sorted :
    radix stateIndex 27 ({" ++ ".join(names)}) = {label} := by decide +kernel

theorem {label}_eq (F : Output → Nat) :
    value F (band {u} 1 6 {c} {c} reduced) = value F {label} := by
  rw [startParts_eq, startParts, {eqs}, {label}_sorted]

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
{proof}  simp only [checked, append_eq, Nat.reduceAdd, {eqs}, Nat.add_assoc]

end RetainPacked2752.Width{u}Q6
"""


if __name__ == "__main__":
    u = int(sys.argv[1])
    cmd = sys.argv[2]
    if cmd == "seed":
        print(seed(u), end="")
    elif cmd.startswith("keep"):
        print(list(split_band(u, int(cmd[4])))[int(cmd[5])][1], end="")
    elif cmd == "join":
        print(join(u), end="")
    else:
        lo, hi = map(int, cmd)
        if lo >= 4 or (u == 64 and lo == 3):
            print(list(split_band(u, lo))[-1][1], end="")
        else:
            print(band(u, lo, hi), end="")
