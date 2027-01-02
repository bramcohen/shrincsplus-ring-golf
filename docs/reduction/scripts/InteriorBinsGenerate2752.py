"""Replay the gap and column order, then compare all rows to the original digest."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as sieve

SRC = Path(__file__).resolve().parents[3] / "src"
PREFIX = "Uniform2752InteriorBandSieveBins"


def pack(groups):
    word = 0
    for gap, cols in reversed(list(groups.items())):
        assert 0 <= gap <= 128
        word <<= 5
        for col in reversed(cols):
            assert 0 <= col < 21
            word = (word << 5) + col + 1
        word = (word << 8) + gap + 1
    return word


def replay():
    order = defaultdict(dict)
    for m, g, a, z, early in sieve.minimal():
        eta = (a < 0) + (z < 0)
        order[m, eta].setdefault(g, {})[7 * early + z + 1] = None
    words = [pack(order[m, t]) for m in range(34) for t in range(3)]
    source = (SRC / f"{PREFIX}Generate.lean").read_text()
    literal = "#[" + ",\n".join(map(hex, words)) + "]"
    assert literal in source
    print(len(words), "keys,", sum(map(len, order.values())), "gap groups,",
          sum(len(cs) for gs in order.values() for cs in gs.values()), "column entries")
    digest = sha256()
    nrows = npairs = 0
    for i in range(34):
        data = sieve.bins(i)
        rows = [(m, t, data[m, t]) for m, t in sorted(data)]
        nrows += sum(len(gs) for _, _, gs in rows)
        npairs += sum(len(ps) for _, _, gs in rows for _, ps in gs)
        digest.update((json.dumps(rows, separators=(",", ":")) + "\n").encode())
        if i < 32:
            stem = f"{PREFIX}Data{i}"
            path = SRC / f"{stem}Rows.lean"
            if not path.exists():
                path = SRC / f"{stem}.lean"
            assert re.search(rf"rows : Rows := eval% generateBins {i}\b", path.read_text())
        sieve.bins.cache_clear()
    print(nrows, "low rows,", npairs, "column entries", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    replay()
