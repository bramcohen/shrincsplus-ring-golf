"""Check load-six columns in short blocks and split dense output degrees by age."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import ordinary, walk, render
from RetainWideSecond62752 import head, show, base, output, band


def split(u, b, states, limit=3000):
    data = Counter()
    count = size = 0
    for state in states:
        rows = list(ordinary(u, b, [state]))
        if count and size+len(rows) > limit:
            yield count, data
            count = size = 0
            data = Counter()
        for key, w in rows:
            data[key] += w
        count += 1
        size += len(rows)
    yield count, data


def condense(u, b, c, prev):
    root = f"targets{b-1}_{c}"
    rest = root
    states = [(k, w) for k, w in prev if k[0]+k[1] == c]
    blocks = list(split(u, b, states))
    assert sum(n for n, _ in blocks) == len(states)
    s = head(u, ["RetainSplit2752", f"RetainWideBand{u}_{b-1}{c}62752"])
    proofs = []
    names = []
    for i, (n, data) in enumerate(blocks):
        z = f"block{b}_{c}_{i}"
        names.append(z)
        if i+1 == len(blocks):
            source = rest
            proofs.append(z + "_eq" + ")"*i)
        else:
            source = f"({rest}.take {n})"
            proofs.append(f"Encodes.splitAt {rest} {n} {z}_eq (")
            rest = f"({rest}.drop {n})"
        rows = ",\n".join(show(k, w) for k, w in sorted(data.items()))
        s += f"""def {z} : Batch Column := [
{rows}]

theorem {z}_eq : Encodes {u} {b} 6 {source} {z} := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

"""
    expr = names[-1]
    for name in reversed(names[:-1]):
        expr = f"{name} ++ ({expr})"
    proof = "\n    ".join(proofs)
    return s + f"""def reduced{b}_{c} : Batch Column := {expr}

theorem encoded{b}_{c} : Encodes {u} {b} 6 {root} reduced{b}_{c} :=
  {proof}

end RetainPacked2752.Width{u}Q6
"""


def inputs(u, b):
    deps = [f"RetainWideFresh{u}_{b}62752", "RetainColumnBands2752"]
    deps += [f"RetainWideBlock{u}_{b}{c}62752" for c in range(7)]
    expr = " ++ ".join(f"reduced{b}_{c}" for c in range(7))
    return head(u, deps) + f"def inputs{b} : Batch Column :=\n  {expr}\n\n" + base(u, b)


def sides(u, b, c, cols, states):
    rows = [(k, w) for k, w in states if k[0]+k[1] == c]
    parts = []
    modules = []
    names = []
    for i in range(4):
        sub = {k: w for k, w in cols.items() if k[0]+k[3] == c and min(k[1], 3) == i}
        piece = render(u, b, sub)
        parts.extend(piece)
        name = f"part{b}_{c}_{i}"
        names.append(name)
        mod = f"RetainWideSide{u}_{b}{c}{i}62752"
        modules.append(mod)
        deps = ["RetainColumnParts2752", f"RetainWideData{u}_{b}62752", f"RetainSecondBand{c}62752"]
        yield mod, head(u, deps) + f"""def {name} : Batch Output := [
{output(piece)}]

theorem {name}_eq : slice {u} {b} 6 (side {c} {i}) full{b} = {name} := by
  rw [← Lookup.part_eq Check6.book{c}]
  decide +kernel

end RetainPacked2752.Width{u}Q6
"""
    assert sorted(parts) == rows
    expr = " ++ ".join(names)
    proofs = ", ".join(n+"_eq" for n in names)
    yield f"RetainWideBand{u}_{b}{c}62752", head(u, modules) + f"""def targets{b}_{c} : Batch Output := [
{output(rows)}]

theorem sorted{b}_{c} :
    radix stateIndex 27 ({expr}) = targets{b}_{c} := by decide +kernel

theorem parts{b}_{c} : fourParts {u} {b} 6 {c} full{b} = targets{b}_{c} := by
  rw [fourParts, {proofs}, sorted{b}_{c}]

end RetainPacked2752.Width{u}Q6
"""


def generate(u):
    prev = []
    for b, regular, _, cols, states in walk(u):
        if b >= 3:
            for c in range(7):
                yield f"RetainWideBlock{u}_{b}{c}62752", condense(u, b, c, prev)
            yield f"RetainWideData{u}_{b}62752", inputs(u, b)
            for c in range(7):
                if b >= 4 and 2 <= c <= 4:
                    yield from sides(u, b, c, cols, states)
                else:
                    yield f"RetainWideBand{u}_{b}{c}62752", band(u, b, c, states)
        prev = states


if __name__ == "__main__":
    for name, body in generate(int(sys.argv[1])):
        if len(sys.argv) == 2:
            print(name, len(body))
        elif name == sys.argv[2]:
            print(body, end="")
            break
