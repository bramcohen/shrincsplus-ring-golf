"""Pack the visit coefficients, gap tick proposals and layout recurrence."""
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent


def save(name, rows):
    template = (BASE / (name + ".in")).read_text()
    text = template.replace("@rows@", "\n".join(rows))
    Path("Uniform2754ChainRepair" + name + ".lean").write_text(text)


def load(name):
    return json.loads((BASE / (name + ".json")).read_text())


def pack(width, values):
    if any(v < 0 or v >= 1 << width for v in values):
        raise ValueError("coefficient outside lane")
    return sum(v << (width * j) for j, v in enumerate(values))


def layouts(m):
    return (0, 1, 1, 3, 8, 27, 84)[m] if m <= 6 else 4**m * 280000 // 1048576


rows = []
for b, k, d, digits in load("Catalogue"):
    word = pack(144 * (k + d + 1), [int(x, 16) for x in digits])
    rows.append(f"  | {b},{k},{d} => {hex(word)}")
save("Catalogue", rows)

for name in ("GapClipPlan", "GapTrimPlan"):
    save(name, [f"  | {k},{q} => {v}" for k, q, v in load(name)])

rows = []
ways = [1] + [0] * 77
for h in range(9):
    rows.append(f"  | {h} => {hex(pack(208, ways))}")
    ways = [sum(ways[j] * layouts(i - j) for j in range(i + 1)) for i in range(78)]
save("LayoutBins", rows)
