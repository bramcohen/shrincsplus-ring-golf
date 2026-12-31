"""Verify grouped direct numerators against the installed integer limits."""
from hashlib import sha256
from pathlib import Path
import re
import sys


def main(path, qmax):
    assert __debug__ and 3 <= qmax <= 28
    text = (Path(__file__).resolve().parents[3] / "src" / "Uniform2752RetainAssembly.lean").read_text()
    raw = text.split("def pairTicks", 1)[1].split("def pairCap", 1)[0]
    caps = list(map(int, re.findall(r"\d+", raw)))
    assert len(caps) == 28
    lines = path.read_text().splitlines(keepends=True)
    size = qmax-2
    assert len(lines) >= size
    digest = sha256("".join(lines[:size]).encode("ascii")).hexdigest()
    if qmax == 28:
        assert len(lines) == 28 and lines[-1].split() == ["rows", "sha256", digest]
        assert digest == "010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3"
    margins = []
    for q, line in enumerate(lines[:size], 3):
        i, z, n = line.split()
        n = int(n, 16)
        cap = caps[q-1]
        assert int(i) == q and int(z) == cap
        d = cap * 2**512 // 10**6
        assert 0 <= n <= d and (cap-1) * 2**512 < n * 10**6
        margins.append((d-n, q))
    print("rows", sha256("".join(lines[:size]).encode("ascii")).hexdigest())
    print("sum", sum(caps[:qmax]))
    margin, q = min(margins)
    print("least", q, margin)


if __name__ == "__main__":
    main(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) == 3 else 28)
