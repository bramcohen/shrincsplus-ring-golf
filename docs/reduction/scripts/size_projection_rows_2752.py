"""Re-rate projected receipts at reduced precision with fixed row allowances."""
from functools import partial
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
from size_projection_2752 import E, P, Q, WIDTHS, ceil, envelope, factors, fields, read, rounded


def run():
    weights = E.weights({(k, n) for k in range(3) for n in range(9, 29)})
    total = published = rows = stages = cells = plans = changed = over = 0
    for j in range(32, 40):
        for k, w in enumerate(WIDTHS):
            s = read(f"Uniform2754ChainLateProofDpSharedCheck{j}K{k}")
            data = [tuple(map(int, r.split())) for r in re.findall(r"packedReceipt ([0-9 \n]+) = true", s)]
            low = 10 if j < 35 else 9 if j == 35 else 11
            assert [r[2]+1 for r in data] == list(range(low, 29))
            nums = None
            for j0, k0, i, u, h, z, a, b, cap, ticks in reversed(data):
                assert (j0, k0) == (j, k)
                n = i + 1
                if (u, h, z) != nums:
                    nums = u, h, z
                    assert nums == factors(j, n)
                    v, steps = P.plan(w, n, j, nums)
                    stages += len(steps)
                    cells += fields(j, steps, 16)
                    plans += 1
                assert Q(a, b) == envelope(j, n, nums)
                leaf = min(1, Q(2*n, 2**min(11, 45-j)))
                unit = weights[w, n] * 2 * leaf * Q(a, b) / (2**256 * 2048**n)
                assert ticks == ceil(unit * cap * Q(1005, 1000)) + 1
                new = P.opening(w, n, v)
                price = ceil(unit * new)
                published += ticks
                total += price
                changed += int(new != cap)
                over += int(price > ticks)
                rows += 1
            print(j, k, rows, total, published, over, flush=True)
    assert (rows, published, plans, stages) == (447, 89609654, 50, 1762)
    bits = stages * 30 + cells * 29
    print("plans stages cells bits ASCII", plans, stages, cells, bits, 5*((bits+31)//32))
    print("changed caps", changed, "overruns", over, "remaining", published-total)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "Uniform2754LateWeightedWalk.lean").write_text(read("Uniform2754LateWeightedWalk"))
        with patch.object(P, "SRC", path), patch.object(E, "data", lambda name: read(name[:-5])), \
                patch.object(P, "up", partial(rounded, precision=16)):
            run()
