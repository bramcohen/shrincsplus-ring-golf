"""Check compact specifications against the original books and every ratio field."""
import ast
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).parent))
import Uniform2754WorkerThreeEarlyRates as rates

PIN = "2a3215ed5da29177fb4c67402fa3bcd2501de380"


PAIRED = "c49b01e21d4a2e9f43ee329d2cab34458030e72d"


def read(name, ref=PIN):
    return subprocess.check_output(["git", "show", ref + ":src/" + name + ".lean"]).decode()


def pack(xs):
    if not xs:
        return 0
    a = xs[0] // 16
    assert 0 < a < 4096
    n = a
    for j, x in enumerate(xs):
        assert x // 16 == a-j and x % 16
        n += (x % 16) << (12 + 4*j)
    assert xs == [16*(n % 4096 - j) + ((n >> (12 + 4*j)) % 16)
                  for j in range(((n >> 12).bit_length()+3)//4)]
    return n


BOOK = """def unpackCodes (p : Nat) : List Nat :=
  let n := p >>> 12
  if n = 0 then [] else
    (List.range (n.log2 / 4 + 1)).map fun j =>
      16 * (p % 4096 - j) + ((n >>> (4*j)) % 16)

def unpackRows (xs : List (Nat × Nat)) : List (List Nat × List Nat) :=
  xs.map fun (a,b) => (unpackCodes a, unpackCodes b)
"""

RATIO = """def unpackRatio (p : Nat × Nat) :
    Nat × Nat × Nat × List Nat × List Nat × List Nat :=
  let (r,d) := p
  let value := fun J : List Nat => (chosenInt r J d).toNat / 2048^J.length
  let one := smallWeights.map fun w => value [w]
  let parts := (List.range d).map fun i =>
    let J := ([1,1,2,2] : List Nat).take (i+1)
    let a := value J
    let b := (J.map fun w => one.getD w.log2 0).prod
    let g := Nat.gcd a b
    (a/g,b/g)
  (r,d,value [],one,parts.map Prod.fst,parts.map Prod.snd)
"""

HEADER = """import Mathlib.Tactic.Eval
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option Elab.async false
"""


def ratio_source(rows):
    src = read("Uniform2752SweepSelectionCert")
    before = src.split("def ratioTable :")[0]
    after = src[src.index("theorem ratios_ok"):]
    inputs = ",\n".join("    (" + ",".join(row.split(",")[:2]) + ")" for row in rows)
    return ("import Mathlib.Tactic.Eval\n" + before + RATIO + """
def ratioTable : Array RatioData :=
  let rows := eval% List.map unpackRatio [
""" + inputs + """
  ]
  (rows.map fun (r,d,m,xs,ns,ds) => (⟨r,d,m,xs,ns,ds⟩ : RatioData)).toArray

""" + after)


def stage(out, rows):
    target = Path(out)
    target.mkdir()
    names = ["Uniform2752LargeFirstBook" + str(q) for q in range(29, 46)]
    names.append("Uniform2752LargeFirstCheck")
    original = compact = 0
    for name in names + ["Uniform2752SweepSelectionCert"]:
        new = ratio_source(rows) if name.endswith("Cert") else read(name, PAIRED)
        if name.endswith("Cert"):
            assert new.split("theorem ratios_ok")[1] == read(name, PAIRED).split("theorem ratios_ok")[1]
        else:
            assert read(name, PAIRED + "^") == read(name)
        original += len(read(name).encode())
        compact += len(new.encode())
        (target / (name + ".lean")).write_text(new)
    print("paired", original, compact, original - compact)


def pilot(out, books, rows):
    target = Path(out)
    code = HEADER + BOOK
    for q, original, encoded in books:
        code += f"def book{q} := eval% unpackRows {encoded}\n"
        code += f"theorem check{q} : book{q} = {original} := rfl\n"
    (target / "CheckBookFields2752.lean").write_text(code)
    source = read("Uniform2752SweepSelection")
    code = HEADER
    for name in ("smallWeightMults", "totalSmallPow", "remPow", "rawInt",
                 "cumulantInt", "mixedInt", "chosenInt", "smallWeights"):
        body = source.split("def " + name + " ", 1)[1].split("\n\n", 1)[0]
        body = body.replace("J.map fun w =>", "J.map fun (w : Nat) =>")
        code += "def " + name + " " + body.replace("ℕ", "Nat").replace("ℤ", "Int") + "\n"
    inputs = ",".join("(" + ",".join(row.split(",")[:2]) + ")" for row in rows)
    expected = ",".join("(" + row + ")" for row in rows)
    table = ratio_source(rows)
    record = table[table.index("structure RatioData"):table.index("theorem ratios_ok")]
    array = code + record.replace("ℕ", "Nat")
    array += "def view (e : RatioData) := (e.r, e.d, e.M, e.one, e.rNum, e.rDen)\n"
    array += f"theorem checkArray : ratioTable.toList.map view = [{expected}] := rfl\n"
    (target / "CheckRatioArray2752.lean").write_text(array)
    code += RATIO
    code += f"def fields := eval% List.map unpackRatio [{inputs}]\n"
    code += f"theorem checkFields : fields = [{expected}] := rfl\n"
    (target / "CheckRatioFields2752.lean").write_text(code)


def paired(out, books):
    source = read("Uniform2752LargeFirstCheck", PAIRED)
    code = HEADER + "def decXs " + source.split("def decXs ")[1].split("\nend ")[0].replace("ℕ", "Nat")
    for q, original, _ in books:
        src = read("Uniform2752LargeFirstBook" + str(q), PAIRED)
        expression = src.split("def xs : List (List ℕ × List ℕ) := ")[1].split("\ndef K")[0]
        code += f"def book{q} := {expression}\n"
        code += f"theorem check{q} : book{q} = {original} := rfl\n"
    (Path(out) / "CheckPairedBooks2752.lean").write_text(code)


def main():
    books = []
    original = compact = codes = nonempty = 0
    for q in range(29, 46):
        src = read("Uniform2752LargeFirstBook" + str(q))
        text = src.split("def xs : List (List ℕ × List ℕ) := ")[1].split("\ndef K")[0].strip()
        rows = ast.literal_eval(text)
        assert len(rows) == 44
        pairs = []
        for a, b in rows:
            pairs.append(f"({hex(pack(a))},{hex(pack(b))})")
            codes += len(a) + len(b)
            nonempty += bool(a) + bool(b)
        original += len(text)
        encoded = "[" + ",".join(pairs) + "]"
        books.append((q, text, encoded))
        compact += len(encoded)
    print("books", original, compact, codes, nonempty, flush=True)
    tab = read("Uniform2752SweepSelectionCert").split("def ratioTable : Array RatioData := #[")[1].split("\n]")[0]
    matches = Counter()
    rows = re.findall("⟨([^⟩]+)⟩", tab)
    assert len(rows) == 166
    for row in rows:
        r, d, m, one, ns, ds = ast.literal_eval(row)
        assert m == rates.chosen(r, [], d)
        assert one == [rates.chosen(r, [w], d) for w in rates.SMALL]
        assert len(ns) == d
        for i, (n, den) in enumerate(zip(ns, ds, strict=True), 1):
            for j in rates.small_sets(d):
                if len(j) == i and Fraction(rates.chosen(r, j, d),
                                           prod(one[w.bit_length()-1] for w in j)) == Fraction(n, den):
                    assert (n, den) == Fraction(n, den).as_integer_ratio()
                    assert list(j) == [1, 1, 2, 2][:i]
                    matches[i, tuple(j)] += 1
                    break
            else:
                raise ValueError((r, d, i))
    print("ratios", sorted(matches.items()))
    if len(sys.argv) == 3 and sys.argv[1] == "--stage":
        stage(sys.argv[2], rows)
    if len(sys.argv) == 3 and sys.argv[1] == "--pilot":
        pilot(sys.argv[2], books, rows)
    if len(sys.argv) == 3 and sys.argv[1] == "--paired":
        paired(sys.argv[2], books)


if __name__ == "__main__":
    main()
