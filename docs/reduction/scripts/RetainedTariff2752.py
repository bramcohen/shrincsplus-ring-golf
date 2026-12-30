"""Encode and check the 612 tariffs for the width 32, load 29 calculation."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainedCompact2752 import B, ENDS, early
from RetainedQuoteReplay2752 import large


def encode(values, width, count):
    assert len(values) == count
    packed = sum(x << (width*i) for i, x in enumerate(values))
    mask = (1 << width) - 1
    assert all((packed >> (width*i)) & mask == x for i, x in enumerate(values))
    return packed


def cases():
    first = next(i for i, v in enumerate(early.prices.basic(32, 29)) if v)
    assert first == 6 and B.U == 32 and B.COST == 2**88
    for end in ENDS:
        for j in range(36):
            for triple in (False, True):
                if triple and j < 4:
                    continue
                r, rates, guards, prices, _, _ = early.prices.dated(32, 29, end, j, triple)
                if j >= 26:
                    guards = tuple(x + large.extra(j, triple) for x in guards)
                front = early.sieve.upper(29, r, max(0, first-j-1), triple)
                # The triple case returns only the three potentially nonzero entries.
                assert len(front) <= 7
                front = tuple(front) + (0,) * (7 - len(front))
                blocks = [B.ceildiv(max(row[4*z:4*z+4]), 32)
                          for z in range(11) for row in rates]
                assert max(blocks) <= 120 and max(prices[:44]) <= 2**88
                assert sum(front) <= 2**224 and max(guards) <= 227
                assert all(bool(rates[3][i]) == (6 <= i) for i in range(44))
                for z in range(11):
                    for f in range(8):
                        p = blocks[4*z+f//2]
                        bound = max(rates[f//2][4*z:4*z+4])
                        assert bound <= 32*p and (bound+31)//32 == (32*p+31)//32 == p
                yield (end, j, int(triple)), (
                    encode(blocks, 7, 44), encode(prices[:44], 89, 44),
                    encode(guards, 8, 2), encode(front, 225, 7))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = dict(cases())
    assert len(data) == 612
    fronts = dict.fromkeys(x[-1] for x in data.values())
    names = {x: f"front{i}" for i, x in enumerate(fronts)}
    if args.lean:
        for x, name in names.items():
            print(f"def {name} : ℕ := {hex(x)}")
        for (e, j, b), (p, h, g, v) in data.items():
            print(f"def a{e}_{j}_{b} : Raw := ⟨{hex(p)}, {hex(h)}, {hex(g)}, {names[v]}⟩")
    else:
        print(len(data), "tariffs,", len(fronts), "distinct front vectors")
        print("all", 88*len(data), "block prices preserved")


if __name__ == "__main__":
    main()
