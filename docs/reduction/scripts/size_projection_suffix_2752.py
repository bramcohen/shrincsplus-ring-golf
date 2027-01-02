"""Use common late stages with width-specific first eight steps."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_projection_2752 import (E, P, Q, WIDTHS, ceil, envelope, factors, fields, original,
                                  read, rounded, shared)

GROUPS = ((18, 20, 22, 23, 24, 26, 28), (19, 22, 24, 26, 28), (20, 24, 28), (19, 22, 25, 28)) + ((28,),)*4


def split(w, date, d):
    return original(w, date, d) if date < 8 else shared(w, date, d)


def run():
    weights = E.weights({(k, n) for k in range(3) for n in range(9, 29)})
    stages = cells = total = rows = visits = calls = 0
    for j, ends in enumerate(GROUPS, 32):
        low = 10 if j < 35 else 9 if j == 35 else 11
        for m in ends:
            nums = factors(j, m)
            price = 0
            for w in WIDTHS:
                with patch.object(P, "point", split if j < 36 else shared), patch.object(P, "up", rounded):
                    _, steps = P.plan(w, m, j, nums)
                if w == 16:
                    reference = steps
                    keep = steps
                else:
                    cut = 8 if j < 36 else 0
                    assert steps[cut:] == reference[cut:]
                    keep = steps[:cut]
                stages += len(keep)
                cells += fields(j, keep)
                calls += len(steps)
                visits += fields(j, steps)
                v, _ = P.plan(w, m, j, nums, steps)
                for n in range(low, m + 1):
                    leaf = min(1, Q(2*n, 2**min(11, 45-j)))
                    price += ceil(weights[w, n]*2*leaf*envelope(j, n, nums)
                                  * Q(P.opening(w, n, v), 2**256 * 2048**n))
                    rows += 1
            total += price
            print(j, low, m, price, flush=True)
            low = m + 1
        assert low == 29
    assert rows == 447
    bits = stages * 30 + cells * 25
    print("rows stages cells bits ASCII", rows, stages, cells, bits, 5*((bits+31)//32))
    print("checks", calls, visits)
    print("projected", total, "remaining", 89609654-total)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "Uniform2754LateWeightedWalk.lean").write_text(read("Uniform2754LateWeightedWalk"))
        with patch.object(P, "SRC", path), patch.object(E, "data", lambda name: read(name[:-5])):
            run()
