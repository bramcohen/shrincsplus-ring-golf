"""Use the width-independent block-two rank books on the larger load-six inputs."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainWideStarts62752 import head
from RetainExactSix2752 import walk, streams, starts
from RetainSecond62752 import show


def fresh(u, b):
    assert 2 <= b <= 6
    rows = list(starts(u, b, list(streams(u, 6))[b-1]))
    assert len(rows) == (861 if b == 2 else 1435)
    data = ",\n".join(show(k, w) for k, w in rows)
    return head(u, [f"RetainWideInput{u}62752", "RetainBands2752"]) + f"""def fresh{b} : Batch Column := [
{data}]

theorem fresh{b}_eq :
    expand (freshColumns 6) (youngList {u} {b} 6 (mass config6 {b-1})) = fresh{b} := by
  rw [← cachedMass_eq]
  decide +kernel

end RetainPacked2752.Width{u}Q6
"""


def base(u, b):
    assert 2 <= b <= 6
    return f"""def full{b} := inputs{b} ++ RetainBatch2752.scale (multiplier {u} 6 {b}) fresh{b}

def band{b} (lo hi : Nat) := Products.slice {u} {b} 6 (interval lo hi) full{b}

theorem range{b} : (full{b}.filter fun x => interval 0 6 x.1) = full{b} := by
  decide +kernel

theorem whole{b} : band{b} 0 6 = radix stateIndex 27 (cachedRows {u} {b} 6 full{b}) := by
  rw [band{b}, Products.slice, range{b}]

end RetainPacked2752.Width{u}Q6
"""


def ordinary(u):
    rows = next(r[1] for r in walk(u) if r[0] == 2)
    assert len(rows) == 1469
    data = ",\n".join(show(k, w) for k, w in rows)
    imports = [f"RetainWideJoin{u}62752", f"RetainWideFresh{u}_262752", "RetainColumnBands2752"]
    return head(u, imports) + f"""def inputs2 : Batch Column := [
{data}]

theorem inputs2_eq :
    expand (regularGood {u} 2 6) checked = inputs2 := by decide +kernel

theorem rest2_eq :
    expand (regularRest {u} 2 6) checked = [] := by decide +kernel

""" + base(u, 2)


def output(rows):
    lines = []
    for key, weight in rows:
        h = str(bool(key[-1])).lower()
        counts = ",".join(map(str, key[:-1]))
        lines.append(f"  (({h},⟨{counts}⟩),{weight})")
    return ",\n".join(lines)


def band(u, b, c, states):
    assert 2 <= b <= 6 and 0 <= c <= 6
    rows = [(k, w) for k, w in states if k[0]+k[1] == c]
    assert rows == sorted(rows)
    imports = [f"RetainWideData{u}_{b}62752", f"RetainSecondBand{c}62752"]
    return head(u, imports) + f"""def targets{b}_{c} : Batch Output := [
{output(rows)}]

theorem targets{b}_{c}_eq : band{b} {c} {c} = targets{b}_{c} := by
  rw [band{b}, ← Lookup.part_eq Check6.book{c}]
  decide +kernel

end RetainPacked2752.Width{u}Q6
"""


if __name__ == "__main__":
    u = int(sys.argv[1])
    cmd = sys.argv[2]
    if cmd == "fresh":
        print(fresh(u, int(sys.argv[3])), end="")
    elif cmd == "inputs":
        print(ordinary(u), end="")
    elif cmd == "band":
        b, c = map(int, sys.argv[3:])
        print(band(u, b, c, next(r[-1] for r in walk(u) if r[0] == b)), end="")
    else:
        raise SystemExit("expected fresh, inputs or band")
