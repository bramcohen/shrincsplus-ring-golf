"""Reproduce the conditional load-six bound in Uniform2754WorkerThreeSix.md."""
import sys
from pathlib import Path
from hashlib import sha256
from math import ceil

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixFlow import check_steps, prices
from Uniform2754WorkerThreeSixEntry import ready
from Uniform2754WorkerThreeSixInputs import WIDTHS


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    ready()
    check_steps()
    digest = sha256()
    paid = 0
    for u in WIDTHS:
        row = prices(u)
        assert len(row) == 8
        ticks = [ceil(v * 10**9) for v in row]
        print("Width", u, *ticks, "sum", sum(ticks))
        for p, (v, z) in enumerate(zip(row, ticks, strict=True)):
            assert 0 <= v and z - 1 < v * 10**9 <= z
            digest.update(f"{u} {p} {v} {z}\n".encode())
        paid += sum(ticks)
    print("SHA256 of prices", digest.hexdigest())
    print("Total", paid, "extra", paid - 232208, "left", 116196386432 - paid)
    assert paid == 1217718108
    print("Conditional on SmallLane.Prices 6 ceiling6")


if __name__ == "__main__":
    main()
