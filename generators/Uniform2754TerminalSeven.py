"""Regenerate the terminal tables for load seven outside the Lean source tree."""
import argparse
import hashlib
import json
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"
NATIVE = "Uniform2754ChainOrderedProofNative"
PREFIX = "Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel"
MEMO = PREFIX + ".Memo"
ORDERED = "Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered"
OPTIONS = """open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
"""


def imports(*modules):
    return "".join(f"import {NATIVE}{m}\n" for m in modules)


def split(d):
    ns = PREFIX + ".Gather.Split.LastEight"
    out = f"""import Uniform2754ChainFootprintSplitSuggest
import Uniform2754ChainOrderedProofNativeReuse

namespace {ns}
open Sparse
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

"""
    for e in range(d + 1):
        l = d - e
        out += (f"def v{e}x{l} : {{ z : Line // Check 8 16 8 {e} {l} true z }} := "
                f"⟨eval% candidate 8 8 {e} {l} true, by decide +kernel⟩\n")
    return out + f"end {ns}\n"


def deck(rows):
    ns = PREFIX + ".Block5N3"
    out = f"""-- LowDeck
import Uniform2754ChainPrefixProofMatRow
namespace {ns}
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
"""
    table = "def table : Deck := fun e l i o t =>\n"
    for e in range(4):
        for l in range(4 - e):
            out += f"def row{e}x{l} (i o : Bool) (t : ℕ) : ℕ × ℕ :=\n"
            for a, b, i, o, t, radix, z in rows:
                if (e, l) == (a, b):
                    out += (f"  if i={str(bool(i)).lower()} ∧ o={str(bool(o)).lower()} "
                            f"∧ t={t} then ({radix},{z}) else\n")
            out += "  (1,0)\n"
            table += f"  if e={e} ∧ l={l} then row{e}x{l} i o t else\n"
    return out + table + f"""  (1,0)
def Correct (e l : ℕ) := ∀ (i o : Bool) (t : Fin 3),
  table e l i o t.val =
    (radixFor 16 8 e l (3-(e+l)) i o t, slab 16 8 e l (3-(e+l)) i o t)
end {ns}
"""


def rates(c, rows):
    ns = MEMO + f".Rates6c{c}"
    out = imports("RateBook") + f"namespace {ns}\nopen {ORDERED}\n" + OPTIONS
    table = f"def rows : Rows {c} := fun k i e l =>\n  match k,i,e,l with\n"
    for j, (k, i, e, l, a, b) in enumerate(rows):
        flag = str(bool(i)).lower()
        out += (f"def slot{j} := build {c} {k} {flag} {e} {l} "
                f"[{','.join(a)}] [{','.join(b)}] (by decide +kernel)\n")
        table += f"  | {k},{flag},{e},{l} => some slot{j}\n"
    return out + table + f"  | _,_,_,_ => none\n#print axioms rows\nend\nend {ns}\n"


def pack(keys):
    if len(keys) != len(set(keys)) or any(not 0 <= k < 2**26 for k in keys):
        raise ValueError("Expected distinct 26-bit terminal keys")
    return hex(sum(k << (26 * j) for j, k in enumerate(keys)))


def batches(keys, command, indent=""):
    chunks = [keys[j:j+16] for j in range(0, len(keys), 16)]
    return (",\n" + indent).join(f"{command} {len(row)} {pack(row)}" for row in chunks)


def combined(c, keys, n=7):
    if n == 8 and c == 1:
        out = imports("Capsule", "Frame", "HeadBank8")
    elif c < 2:
        out = imports("Frame", f"HeadBank{n}", "Narrow")
        method, bank = "fast", f"Rates{n}c{c}"
    elif n == 8:
        out = imports("Capsule", "Frame", "Lines8")
    else:
        out = imports("BankD7", "Brief", "Frame")
        method, bank = "view", "ThirdBank7"
    for b in (8, 9, 10):
        date = 4*b + c
        ns = MEMO + f".FramesQ{n}T{date+1}BP"
        fine, pool = keys[str(b)]
        args = f"{date} {b} {c}"
        out += f"namespace {ns}\nopen {ORDERED}\n" + OPTIONS
        if n == 8 and c == 1:
            out += f"""def frozen := freezeCaps 8 {date}
def S := Contract.early frozen {b} 1 16 (cache 1 Rates8c1.rows)
theorem checked (u : ℕ) : S = Census.readySheet {args} u 8 := by
  rw [S,Contract.earlyEq frozen {b} 1 16 (by decide) (cacheEq 1 Rates8c1.rows),widthEq {args} 16 u 8 (by decide)]
"""
        elif n == 8 and c == 2:
            out += f"""def frozen := freezeCaps 8 {date}
def S := Contract.late frozen {b} 2 16 Lines8.X Lines8.table
theorem checked (u : ℕ) : S = Census.readySheet {args} u 8 := by
  rw [S,Contract.lateEq frozen {b} 2 16 (by decide) Lines8.ok Lines8.tableOK,widthEq {args} 16 u 8 (by decide)]
"""
        else:
            out += f"""def S := Brief.{method} {args} 16 {n} (cache {c} {bank}.rows)
theorem checked (u : ℕ) : S = Census.readySheet {args} u {n} := by
  rw [S,Brief.{method}Eq {args} 16 {n} (by decide) (cacheEq {c} {bank}.rows),widthEq {args} 16 u {n} (by decide)]
"""
        out += f"""def keptBatches : List (Frame (fineCheck S)) := [
{batches(fine, "lastFine S")}]
def kept := concat keptBatches
theorem keptEq (u : ℕ) : ∀ x ∈ kept, (Census.readySheet {args} u {n}).kept x.1 x.2.1=x.2.2 := by
  rw [←checked]
  exact concatOK keptBatches
#print axioms keptEq
def otherBatches : List (Frame (poolCheck S)) := [
{batches(pool, "lastPool S")}]
def other := concat otherBatches
theorem otherEq (u : ℕ) : ∀ x ∈ other, (Census.readySheet {args} u {n}).other x.1 x.2.1 x.2.2.1=x.2.2.2 := by
  rw [←checked]
  exact concatOK otherBatches
#print axioms otherEq
end
end {ns}
"""
    return out


# The paged fourth-date lookup groups by x and tag activity before y+z and k.
def grouped(key):
    k, x, y, z = ((key >> shift) & 31 for shift in (1, 6, 11, 16))
    tag = key >> 21
    active = int(tag // 3 % 3 > 0) + int(tag // 9 > 0)
    return x, tag % 3 > 0, active, y + z, k, key % 2, key


def columns(b, keys, n=7, width=8, stride=16):
    date = b*4 + 3
    ns = MEMO + f".Portable.Q{n}P{date}"
    fine, pool = keys[str(b)]
    fine = sorted(fine, key=grouped)
    return imports("PoolSeries", "Reverse", "Paged") + f"""namespace {ns}
open {ORDERED}
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 20000000
set_option Elab.async false
open Contract
def frozen := freezeCaps {n} {date}
poolSeries frozen memoPool {n} {stride}
def columns := saveReverse memoPool
macro "fourthFine{n}x{b} " s:ident : term =>
  `(pagedFine $s {width} {len(fine)} {pack(fine)})
macro "fourthPool{n}x{b} " s:ident : term =>
  `([{batches(pool, 'lastPool $s', '  ')}])
#print axioms memoPool
end
end {ns}
"""


def tables(data):
    yield "Uniform2754ChainPrefixProofDeckB5N3", deck(data["deck"])
    for d in range(9):
        yield f"Uniform2754ChainFootprintSplitEightD{d}", split(d)
    for c in range(2):
        yield NATIVE + f"Rates6c{c}", rates(c, data[f"rates{c}"])
    for c in range(3):
        yield NATIVE + f"CombinedQ7C{c}", combined(c, data["keys"])
    for b in (8, 9, 10):
        yield NATIVE + f"PortableQ7P{4*b+3}Columns", columns(b, data["keys"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = json.loads((DATA / "Uniform2754TerminalSeven.json").read_text())
    files = {m + ".lean": body.encode() for m, body in tables(data)}
    manifest = "".join(f"{hashlib.sha256(files[f]).hexdigest()}  {f}\n" for f in sorted(files))
    if manifest != (DATA / "Uniform2754TerminalSeven.sha256").read_text():
        raise ValueError("Terminal modules differ from the SHA-256 manifest")
    args.output.mkdir(parents=True, exist_ok=True)
    for name, body in files.items():
        (args.output / name).write_bytes(body)


if __name__ == "__main__":
    main()
