"""Check the retained selection prices in the ordinary-root window.

Run python3 -I -B docs/reduction/scripts/RetainedDonor2752.py from the repo root.
Pass --rows to emit the generated Lean rows.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeEarlyPrices import ALPHA, dated


def generate():
    ends = (1, 2, 3, 4, 5, 8, 13, 20, 33)
    assert ALPHA == 2**25
    for e in ends:
        yield f"def donorRow{e} (j : Nat) (b : Bool) : Nat :="
        for j in range(36):
            pair = []
            for b in (False, True):
                row = 0
                if not b or j >= 4:
                    a = dated(32, 29, e, j, b)[5]
                    assert len(a) == 36
                    for s, v in enumerate(a):
                        assert len(v) == 10
                        for i, w in enumerate(v):
                            assert 0 <= w <= ALPHA
                            row |= w << (26 * (10*s + i))
                    for s, v in enumerate(a):
                        for i, w in enumerate(v):
                            assert row >> (26 * (10*s + i)) & (2**26 - 1) == w
                pair.append(row)
            yield f"  if j = {j} then (if b then {pair[1]:#x} else {pair[0]:#x}) else"
        yield "  0"
        yield ""
    yield "def donorRow (e j : Nat) (b : Bool) : Nat :="
    for e in ends:
        yield f"  if e = {e} then donorRow{e} j b else"
    yield "  0"


if __name__ == "__main__":
    rows = "\n".join(generate()) + "\n"
    if sys.argv[1:] == ["--rows"]:
        print(rows, end="")
    else:
        text = Path("src/Uniform2752RetainedDonor.lean").read_text()
        assert rows == text.split("-- Begin rows\n")[1].split("-- End rows")[0]
        print("612 selection rows checked, 36 dates, 10 fields per date")
