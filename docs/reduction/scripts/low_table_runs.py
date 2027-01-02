"""Test whether the live LowTables linear rows need more than run lengths."""
from itertools import groupby
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"
S = 2**64
NODE = re.compile(
    r"noncomputable def c(\d+) : Cert := \.linear (\d+) \d+ (\d+) \d+ 0 (\d+) "
    r"\[\] ls\1 \(List\.replicate ls\1\.length \4\) rows\1 c\d+ c\d+"
)


def triples(text, name, kind):
    prefix = f"noncomputable def {name} : List {kind} := "
    literal, = (s[len(prefix):] for s in text.splitlines() if s.startswith(prefix))
    data = [tuple(map(int, t)) for t in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", literal)]
    if literal != "[" + ", ".join(f"⟨{x}, {y}, {z}⟩" for x, y, z in data) + "]":
        raise ValueError(f"unexpected {name} syntax")
    return data


def replay():
    nodes = rows = payload = 0
    runs = []
    for path in sorted(SRC.glob("Uniform2752LowTables?P*.lean")):
        text = path.read_text()
        for line in text.splitlines():
            if " : Cert := .linear " not in line:
                continue
            match = NODE.fullmatch(line)
            if not match:
                raise ValueError(f"unexpected node in {path.name}")
            index, m, n, h = map(int, match.groups())
            lines = triples(text, f"ls{index}", "Line")
            original = triples(text, f"rows{index}", "Row")
            counts = [len(list(group)) for _, group in groupby(r[2] for r in original)]
            rebuilt = []
            for i, ((a, b, scale), length) in enumerate(zip(lines, counts, strict=True)):
                denominator = scale * S
                if not denominator:
                    raise ValueError("zero scale")
                for _ in range(length):
                    t = len(rebuilt) + 1
                    numerator = a*S + b*m*(t*S + h)
                    rebuilt.append((t, (numerator + denominator - 1)//denominator, i))
            if rebuilt != original or len(rebuilt) != n:
                raise ValueError(f"{path.name} c{index} does not reconstruct")
            nodes += 1
            rows += n
            runs.extend(counts)
            payload += len(("[" + ",".join(f"⟨{t},{v},{i}⟩" for t, v, i in rebuilt) + "]").encode())
    print(f"{nodes} nodes, {rows} rows, {len(runs)} runs, longest {max(runs)}")
    print(f"{payload} compact row bytes, {sum(len(str(c))+1 for c in runs)+nodes} run-list bytes")


if __name__ == "__main__":
    replay()
