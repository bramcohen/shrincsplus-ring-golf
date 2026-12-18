"""Emit the k+e+l <= 8 subset of the six Late rate banks as Lean tables.

danieljperry-c1, CH38.  Input: Uniform2753Rates28b{0..5}.xz, rows
"b rad k e l i o t v0 .. v_{k+e+l}" (named data input, provenance /private/tmp/primaryStates).
Output: Uniform2754LateRateBankB{0..5}.lean, each one `tableB<b>` (a nested list indexed by
k, e, l, in-flag) and `bankB<b>`, plus the `bankShape` check.  Run from this directory:
    python3 -I Uniform2754LateRateBankRows.py
"""
import lzma
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
KMAX = 8


def load(b):
    """rows[(k, e, l, i)] = [(o, t, surv, wt), ...] with wt nonzero, in file order."""
    rows = {}
    rad = None
    with lzma.open(HERE / f"Uniform2753Rates28b{b}.xz", "rb") as fp:
        for line in fp:
            a = line.split()
            assert int(a[0]) == b
            k, e, l = map(int, a[2:5])
            if k + e + l > KMAX:
                continue
            rad = rad or int(a[1])
            assert int(a[1]) == rad
            i, o, t = map(int, a[5:8])
            vals = list(map(int, a[8:]))
            assert len(vals) == k + e + l + 1
            cell = rows.setdefault((k, e, l, i), [])
            for s, v in enumerate(vals):
                if v:
                    assert 0 <= t < 3 and s <= k + e + l and o in (0, 1)
                    cell.append((o, t, s, v))
    return rad, rows


def rate(o, t, s, v):
    return f"⟨{'true' if o else 'false'},{t},{s},{v}⟩"


def table(rows):
    """The nested list literal, trailing empties trimmed at every level."""
    def trim(xs, empty):
        while xs and xs[-1] == empty:
            xs.pop()
        return xs

    out_k = []
    for k in range(KMAX + 1):
        out_e = []
        for e in range(KMAX + 1 - k):
            out_l = []
            for l in range(KMAX + 1 - k - e):
                cells = []
                for i in (0, 1):
                    cell = rows.get((k, e, l, i), [])
                    cells.append("[" + ",".join(rate(*r) for r in cell) + "]")
                out_l.append(trim(cells, "[]"))
            out_e.append(trim(out_l, []))
        out_k.append(trim(out_e, []))
    trim(out_k, [])

    def render(x, depth):
        if isinstance(x, str):
            return x
        sep = ",\n" + "  " * (depth + 1) if depth < 2 else ","
        return "[" + sep.join(render(y, depth + 1) for y in x) + "]"

    return render(out_k, 0)


HEADER = """import Uniform2754LateRateBankShape
/-!
Late rate bank {b} (danieljperry-c1, CH38), the `k + e + l <= 8` subset.

**Named data input**, not derived in Lean: the rows of `Uniform2753Rates28b{b}.xz`
(provenance /private/tmp/primaryStates, outside the repository), one `Rate` per nonzero weight,
keyed by `k`, `e`, `l` and the in-flag; radix field `rad = {rad}`.  {n} outcomes at {m} nonempty
keys of the 330 carried keys.  The only Lean claim here is `bankB{b}_shape`: every listed outcome
is well formed at its key (`tag < 3`, `surv <= k + e + l`, `0 < wt`), by `decide +kernel`.

Regenerate with `Uniform2754LateRateBankRows.py`, which reproduces this file byte for byte.

No `sorry`.
-/
namespace Uniform2754.LateRateBank

open Uniform2754.LateBlockFold

set_option maxRecDepth 64000
set_option linter.unusedVariables false

/-- The carried rows of bank {b}, indexed by `k`, `e`, `l`, in-flag. -/
def tableB{b} : List (List (List (List (List Rate)))) :=
"""

FOOTER = """
/-- Bank {b} as a `Bank` row: the outcomes of `e` early and `l` late arrivals on `k` live
companions with in-flag `i`, empty off the carried subset. -/
def bankB{b} (k e l : ℕ) (i : Bool) : List Rate :=
  (((tableB{b}.getD k []).getD e []).getD l []).getD (if i then 1 else 0) []

theorem bankB{b}_shape : bankShape bankB{b} = true := by decide +kernel

#print axioms bankB{b}_shape

end Uniform2754.LateRateBank
"""


def main():
    for b in range(6):
        rad, rows = load(b)
        n = sum(len(v) for v in rows.values())
        m = sum(1 for v in rows.values() if v)
        text = (HEADER.format(b=b, rad=rad, n=n, m=m) + table(rows)
                + FOOTER.format(b=b))
        path = HERE / f"Uniform2754LateRateBankB{b}.lean"
        path.write_text(text, encoding="utf-8")
        print(f"bank {b}: rad {rad}, {n} outcomes, {m} keys, {len(text)} bytes -> {path.name}")


if __name__ == "__main__":
    main()
