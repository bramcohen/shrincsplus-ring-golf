"""Compare the two key tests and check the seven joint-moment budgets."""

import ast
from fractions import Fraction
from pathlib import Path
import re
import subprocess

PIN = "27432a7b26b9420f273042dc172511eec85b27ba"
HERE = Path(__file__).resolve().parent
FIELDS = ("leaf", "branch", "suffix", "top")


def source(name):
    return subprocess.check_output(["git", "-C", HERE, "show", PIN + ":" + name], text=True)


def lean(module):
    return source(f"src/{module}.lean")


def literals(script, names):
    # Only read top-level constant data, without importing the image generators.
    module = ast.parse(source(f"generators/{script}_image_2752.py"))
    values = {}
    for stmt in module.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
            lhs = stmt.targets[0]
            if isinstance(lhs, ast.Name) and lhs.id in names:
                assert lhs.id not in values
                values[lhs.id] = ast.literal_eval(stmt.value)
    assert set(values) == set(names)
    return values


def census():
    body = lean("Uniform2752ScreenCensus").split("def data ", 1)[1].split("def newV", 1)[0]
    rows = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([\d,\s]+)⟩", body)]
    assert len(rows) == 4 and all(len(row) == 8 for row in rows)
    sign = literals("sign", ("SUM", "NX", "CT", "LENGTH", "WIDTH"))
    owner = literals("owner", ("OFFERS",))
    trees = literals("ht3", ("ROWS",))["ROWS"]
    assert [row[0] for row in rows] == sign["SUM"] == [435, 396, 434, 397]
    assert [row[1] for row in rows] == [owner["OFFERS"]] + [tree[0][2] for tree in trees[:3]]
    assert [row[1] for row in rows] == [722181, 898520, 1090041, 1328199]
    assert [row[2] for row in rows] == sign["NX"]
    assert [row[5] for row in rows] == sign["CT"] == [54398, 55563, 55713, 55304]
    assert [row[7] for row in rows] == [9039, 8241, 8614, 6735]
    for i, (target, _, nx, _, _, _, _, _) in enumerate(rows):
        # Coefficient of z^target in the product of the digit polynomials.
        counts = [1] + [0] * target
        for j in range(sign["LENGTH"][i]):
            width = sign["WIDTH"][i] - int(i == 3 and j == 0)
            counts = [sum(counts[max(0, s - width + 1):s + 1]) for s in range(target + 1)]
        assert counts[target] == nx
    return rows


def compare(rows):
    old = lean("Alias29JointWord")
    old_nx = list(map(int, re.findall(r"=> (\d+)", old.split("def N_HTX ", 1)[1].splitlines()[0])))
    assert old_nx == [rows[0][2], rows[1][2]] * 2
    assert "if l%2=0 then 435 else 396" in lean("Alias29DpMath")
    assert "if l%2 = 0 then 54398 else 55563" in lean("Alias29PreBlocks")
    assert "[898520,1064219,1328199,1,722181]" in lean("Alias29SrContext")
    assert "accU (skipOK (layer i))" in lean("Alias29ColumnFamilyExactCut")
    assert "abbrev K_HIT_144 : Nat := 128070" in old
    profiles = lean("Alias29Cycles").split("def profiles ", 1)[1]
    profiles = ast.literal_eval(profiles.split(":=", 1)[1].split("def bits ", 1)[0].strip())
    join = lean("Uniform2752JoinTails").split("def widths ", 1)[1]
    widths = [list(map(int, row.split(","))) for row in re.findall(r"#v\[([\d, ]+)\]", join)[:3]]
    assert len(widths) == 3
    for i, current in enumerate(widths):
        assert len(current) == 9 and current[0] == rows[i + 1][1]
        previous = profiles[i] + [1] * (8 - len(profiles[i]))
        assert all(u != v for u, v in zip(current[1:], previous, strict=True))
    assert "theorem mTop_one_ne : mTop 1 ≠ (Uniform2752.CountScreen.data 2).offers" in lean("Uniform2752OffersTree")
    assert "def size : Sizes := ⟨2754⟩" in lean("Uniform2754ImagesKeptBytes")
    assert "def size : Sizes := ⟨2752⟩" in lean("Verification2752")
    x = rows[2][2]
    carries = []
    for nx, ct in ((old_nx[2], 54398), (x, rows[2][5])):
        assert 0 <= x < 128070 * nx * ct <= 2**144
        carries.append(x // nx % ct)
    assert carries == [0, 1]
    print("Layer 2 at x = newNX 2, carries before and after", *carries)


def check_moments(rows):
    spec = lean("MomentKeyMass")
    for test, expected in (("strong", [614407, 82, 2, 0]), ("usable", [614407, 145, 12, 5])):
        block = spec.split("def " + test + " ", 1)[1].split("def ", 1)[0]
        caps = re.findall(r"x\.(\w+)\.card ≤ (\d+)", block)
        assert caps == list(zip(FIELDS, map(str, expected), strict=True))
    laws = re.findall(r"h(\d+) : Joint keys \(fun x => \(a x\)\.(\w+)\) \(2\^(\d+)-1\) (\d+)", spec)
    assert [int(h) for h, *_ in laws] == list(range(7))
    assert [f for _, f, *_ in laws] == list(FIELDS) + list(FIELDS[1:])
    assert [int(k) for *_, k in laws] == [110, 58, 3, 1, 121, 13, 6]
    line = lean("Uniform2753ScreenRates").split("def bits ", 1)[1].splitlines()[0]
    bits = list(map(int, re.findall(r"=> (\d+)", line)))
    assert bits == [19, 23, 28, 34]
    assert "((data i).share / 10000 : ℚ) / 2 ^ bits i" in lean("Uniform2752CarryTable")
    for h, field, b, order in laws:
        i = FIELDS.index(field)
        assert int(b) == bits[i]
        d = 2 ** bits[i] - 1
        p = Fraction(rows[i][7], 10000 * 2 ** bits[i])
        extra = Fraction(10000 - rows[i][7], 10000 * 2 ** bits[i])
        assert (p + extra) * d < 1 and (p * d) ** int(order) < 1
        print("h" + h, field, "d", d, "order", order, "share", p, "extra", extra)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    data = census()
    compare(data)
    check_moments(data)
