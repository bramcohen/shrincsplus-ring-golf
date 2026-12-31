"""Direct upper price with one additional fine front count."""
from pathlib import Path
import inspect
import sys
from collections import Counter
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGroupedPair2752 as G


def main():
    assert __debug__
    for f in (G.sat.prepare, G.price_inputs, G.left_rows, G.contract, G.dimensions):
        src = inspect.getsource(f)
        assert "k < 5" in src
        exec(src.replace("k < 5", "k < 6").replace("k >= 5", "k >= 6"), f.__globals__)
    table = G.sat.terminal_inputs()
    source = G.sat.books()
    counts = Counter()
    total = 0
    digest = sha256()
    for q in range(3,29):
        z = G.evaluate(q, source, table, counts)
        cap = G.sat.up(10**6*z, G.X)
        total += cap
        line = f"{q} {cap} {z:#x}"
        print(line, flush=True)
        digest.update((line+"\n").encode("ascii"))
    print(total, digest.hexdigest())
    print(sorted(counts.items()))


if __name__ == "__main__":
    main()
