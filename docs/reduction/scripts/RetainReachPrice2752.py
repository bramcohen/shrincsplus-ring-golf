"""Check the grouped upper bound after refining the fee grid by 48 bits."""
from pathlib import Path
import argparse
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeGroupedPair2752 as pair


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--load", type=int, choices=range(3, 29))
    load = parser.parse_args().load
    src = HERE.parents[2] / "src" / "Uniform2752RetainAssembly.lean"
    body = src.read_text().split("def pairTicks")[1].split("def pairCap")[0]
    ticks = list(map(int, re.findall(r"\d+", body)))
    assert len(ticks) == 28 and sum(ticks) == 1016573717
    # Only the fee digits use align and the 94-bit bound. The final
    # left shift in contract still uses the original exponent 512.
    extra = 48
    assert pair.BITS == 512
    align, pack = pair.align, pair.pack
    pair.BITS += extra
    pair.X = 1 << pair.BITS
    pair.align = lambda x, shift: align(x, shift - extra)
    pair.pack = lambda xs, bound: pack(xs, bound + extra if bound == 94 else bound)
    source = pair.sat.books()
    table = pair.sat.terminal_inputs()
    total = 0
    for q in ([load] if load else range(3, 29)):
        z = pair.evaluate(q, source, table)
        margin = ticks[q - 1] * pair.X - 10**6 * z
        assert margin > 0
        print(q, ticks[q - 1], f"{z/pair.X:.12f}", f"{margin/pair.X:.10f}", flush=True)
        total += z
    if not load:
        print("total", f"{total/pair.X:.12f}")


if __name__ == "__main__":
    main()
