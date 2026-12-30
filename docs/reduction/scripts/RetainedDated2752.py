"""Generate the exact per-date tariff rows used in RetainedContact2752 §6.

Run python3 -I -B docs/reduction/scripts/RetainedDated2752.py from the repo root.
The output between the two row delimiters in Uniform2752RetainedDated.lean
is checked by default. Pass --rows to print it instead.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeEarlyPrices import dated


def generate():
    rows = []
    rates = set()
    count = 0
    ends = (1, 2, 3, 4, 5, 8, 13, 20, 33)
    for e in ends:
        rows.append(f"def datedRow{e} (j : Nat) (b : Bool) : Nat :=")
        for j in range(36):
            pair = []
            for triple in (False, True):
                if triple and j < 4:
                    pair.append(0)
                    continue
                r, _, _, _, p, _ = dated(32, 29, e, j, triple)
                assert len(p) == 46 and all(0 <= x < 65536 for x in p)
                row = sum(x << (16 * s) for s, x in enumerate(p))
                for s, x in enumerate(p):
                    assert row >> (16 * s) & 65535 == x
                assert (max(p[j+1:j+(3 if triple else 10)]) + 31) // 32 == r
                rates.add(r)
                count += 1
                pair.append(row)
            rows.append(f"  if j = {j} then (if b then {pair[1]:#x} else {pair[0]:#x}) else")
        rows.extend(["  0", ""])
    rows.append("def datedRow (e j : Nat) (b : Bool) : Nat :=")
    rows.extend(f"  if e = {e} then datedRow{e} j b else" for e in ends)
    rows.append("  0")
    assert count == 612 and len(rates) == 20 and min(rates) == 30 and max(rates) == 66
    return "\n".join(rows)


if __name__ == "__main__":
    data = generate()
    if sys.argv[1:] == ["--rows"]:
        print(data)
    else:
        assert len(sys.argv) == 1
        lean = Path("src/Uniform2752RetainedDated.lean").read_text()
        assert lean.split("-- Begin rows\n")[1].split("\n-- End rows")[0] == data
        print("612 exact tariff rows, 46 dates per row, 20 distinct first rates")
