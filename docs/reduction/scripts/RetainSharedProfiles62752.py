"""Compare the terminal support at all three widths at load six."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainCards62752 import requests, keys, raw, fees, header, NS, literal
from RetainColdJoin62752 import refined, digits, joined


def support(u):
    states = keys(u)
    groups = set()
    for k, x, y, z, tx, ty, tz, off in states:
        n = 6-k-x
        word = refined(u, 7, n, y, z, ty, tz, 6)
        assert word == refined(16, 7, n, y, z, ty, tz, 6)
        for e, late, _ in digits(word, n, 6, 96):
            if k+e+late <= 4:
                groups.add((k, e, late, off, x, tx))
    return states, groups


def compare():
    with redirect_stdout(StringIO()):
        original, selectors, minima, active = requests()
        a, small = support(16)
        b, wide = support(32)
        assert support(64) == (b, wide)
        assert set(original) == small < wide and a < b
        delta = wide-small
        needed = []
        for g in sorted(delta):
            k, e, late, off, x, tx = g
            sel = raw(k, e, late, off)
            if not sel:
                continue
            needed.append(g)
            assert selectors[g[:4]] and off == 2
            for call in fees((r, d, m, k+e+late, s, x, tx) for r, d, m, s in sel):
                assert call[-1] < minima[call[:4]] or call in active
        data = {g: joined(*g) for g in needed}
        sizes = len(a), len(b), len(delta), len(data), sum(map(bool, data.values())), sum(map(len, data.values()))
    return sizes, data


def emit(data):
    s = header(["RetainProfileTree62752", "RetainShareProfiles62752"])
    s += "open RetainBatch2752\n\n"
    for (k, e, late, off, x, tx), rows in data.items():
        label = f"wide{e}{late}_{x}"
        args = literal((k, e, late, False, True, x, tx))
        values = ",\n".join(f"  ({literal(a)},{w})" for a, w in
                             sorted(rows.items(), key=lambda p: tuple(reversed(p[0]))))
        s += f"""def {label} : Batch ColdJoin.Key := [
{values}
]

theorem {label}_eq :
    charges 16 priced6 {args} = {label} := by
  refine Rates.quoted fees0{e}{late}2 16 0 {e} {late} false true {x} {tx} _ _
    Selection.selected0{e}{late}_2_eq ?_
  decide +kernel

"""
    s += """noncomputable def extended : Profile 16 priced6 :=
  let b := complete
"""
    for _, e, late, _, x, _ in data:
        s += f"  let b := put b _ _ wide{e}{late}_{x}_eq\n"
    return s + f"""  b

noncomputable def wideBook (u : Nat) : Profile u priced6 := share u extended

end {NS}
"""


if __name__ == "__main__":
    sizes, data = compare()
    assert sizes == (4855, 5001, 30, 16, 16, 62)
    if len(sys.argv) == 1:
        print(sizes)
    elif sys.argv[1] == "lean":
        print(emit(data), end="")
