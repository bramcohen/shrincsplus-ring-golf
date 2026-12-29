"""Generate the positive D1 area label ceilings and check all actual grids."""
from pathlib import Path


def word(n, a):
    target = a**(n-1) * 4096**n
    lo, hi = -1, a * 4096
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**n >= target:
            hi = mid
        else:
            lo = mid
    assert hi**n >= target and (not hi or (hi-1)**n < target)
    return hi


def check():
    rows = {n: [word(n, 2**i-1) for i in range(7)] for n in (2, 3, 4, 7)}
    for r in range(2, 29):
        for i in range(7):
            a = 2**i-1
            x = a**(r-1)
            grid = 2**192 if r != 8 else 2**128-59 if x <= 1 else 2**64
            w, d = (a, 1) if r >= 8 else (rows[r if r <= 4 else 7][i], 4096)
            assert grid % d == 0 and x * d**r <= w**r
    source = Path(__file__).resolve().parents[3] / "src/Uniform2754IncompleteD1AreaBands2752.lean"
    for n, values in rows.items():
        line = f"def row{n} : List ℕ := {values}"
        print(line)
        assert line in source.read_text()


if __name__ == "__main__":
    check()
