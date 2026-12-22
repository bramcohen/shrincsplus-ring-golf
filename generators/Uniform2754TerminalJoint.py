"""Regenerate joint terminal certificates. Load n imports banks for load n-1.
Only window keys are input. Lean computes and checks the terminal amounts.
"""
import argparse
import hashlib
import json
from pathlib import Path

from Uniform2754TerminalSeven import (
    DATA, MEMO, NATIVE, OPTIONS, ORDERED, PREFIX, batches, columns, grouped, imports, pack,
)


def banks(n):
    yield f"HeadBank{n}", imports("Shell", "HeadBank", f"HeadBank{n-1}") + f"""namespace {MEMO}
open {ORDERED}
{OPTIONS}namespace Rates{n}c0
shellHeadRates {n} 0
def rows : Rows 0 := fun k i e l =>
  if k+e={n} ∧ l=0 then layer k i else Rates{n-1}c0.rows k i e l
#print axioms rows
end Rates{n}c0
namespace Rates{n}c1
shellHeadRates {n} 1
def rows : Rows 1 := fun k i e l =>
  if k+e={n} ∧ l=0 then layer k i else Rates{n-1}c1.rows k i e l
#print axioms rows
end Rates{n}c1
end
end {MEMO}
"""
    yield f"BankD{n}", imports("Shell", "Frozen", f"BankD{n-1}") + f"""namespace {MEMO}.ThirdBank{n}
open {ORDERED}
{OPTIONS}shellThirdRates {n}
def deck (e l : ℕ) (i : Bool) := if e+l={n} then layer e i else ThirdBank{n-1}.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end {MEMO}.ThirdBank{n}
"""
    yield f"Lines{n}", imports("Shell", "PackedBook", f"BankD{n}", f"Lines{n-1}") + f"""namespace {MEMO}.Lines{n}
open {ORDERED}
{OPTIONS}open Contract
def X := cache 2 ThirdBank{n}.rows
def G := Contract.sheet X
theorem ok : X=Ending.sliced 2 := cacheEq 2 ThirdBank{n}.rows
def prolong {{H Y : Grid}} (B : Stored H) (h : H=Y) : Stored Y where
  get k i d o j := ⟨(B.get k i d o j).value, by rw [(B.get k i d o j).checked,h]⟩
def prior : Stored G := prolong Lines{n-1}.bank (congrArg Contract.sheet (Lines{n-1}.ok.trans ok.symm))
shellThirdCells {n}
def table := stored bank
theorem tableOK : table=Contract.sheet X := storedEq bank
#print axioms tableOK
end
end {MEMO}.Lines{n}
"""
    yield f"HeadStore{n}", store(n)


def store(n):
    out = imports("Shell", "HeadRoll", f"HeadBank{n}")
    if n > 9:
        out += imports(f"HeadStore{n-1}")
    out += f"namespace {MEMO}\nopen {ORDERED}\n" + OPTIONS + "open Contract\n"
    for c in range(2):
        out += f"""namespace Top{n}R{c}
def X := cache {c} Rates{n}c{c}.rows
def H := headAt X
theorem ok : X=Ending.sliced {c} := cacheEq {c} Rates{n}c{c}.rows
"""
        if n == 9:
            arms = []
            for d in range(n+1):
                for k in range(d+1):
                    name = f"t{k}x{d-k}"
                    out += f"def {name} := headPair H {k} {d-k}\n"
                    arms.append(f"  | {k},{d-k} => some ({name} i)\n")
            out += "def bank : HeadBank H := fun k i e =>\n  match k,e with\n"
            out += "".join(arms) + "  | _,_ => none\n"
        else:
            prev = f"Top{n-1}R{c}"
            out += f"""def prior : HeadBank H := prevBank {prev}.bank (congrArg headAt ({prev}.ok.trans ok.symm))
shellHeadCells {n}
"""
        out += f"""def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top{n}R{c}
"""
    return out + f"end\nend {MEMO}\n"


def keyset(n, keys):
    out = imports("NineFamily") + f"namespace {MEMO}\n"
    for b in (8, 9, 10):
        fine, pool = keys[str(b)]
        fine = sorted(fine, key=grouped)
        out += f"""-- window {n} {b}
macro "fine{n}x{b} " s:ident w:num : term =>
  `(pagedFine $s $w {len(fine)} {pack(fine)})
macro "pool{n}x{b} " s:ident : term =>
  `([{batches(pool, 'lastPool $s', '     ')}])
"""
    return out + f"end {MEMO}\n"


def earlier(n, t, b, c):
    stem = f"CombinedQ{n}C{c}"
    name = stem if b == 10 else f"{stem}B{b}"
    p = 4*b+c
    ns = MEMO + f".FramesQ{n}T{p+1}BP"
    header = f"namespace {ns}\nopen {ORDERED}\n" + OPTIONS
    yield name + "Columns", imports("PoolSeries", "Reverse") + header + f"""open Contract
def frozen := freezeCaps {n} {p}
poolSeries frozen memoPool {n} {stride(n)}
def columns := saveReverse memoPool
#print axioms columns
end
end {ns}
"""
    out = imports(f"KeySet{n}", name + "Columns")
    if c < 2:
        out += imports("AfterSheet", f"HeadStore{n}")
        method, bank = "headSheet", f"Top{n}R{c}"
    else:
        out += imports(f"Lines{n}", "Rolling")
        method, bank = "rollSheet", f"Lines{n}"
    if b == 10:
        out += imports(stem + "B8", stem + "B9")
    yield name, out + header + f"""def S := Contract.{method} columns {t} {b} {c} 16 {bank}.X {bank}.table
theorem checked (u : ℕ) : S = Census.selectedSheet {t} {p} {b} {c} u {n} := by
  rw [S,Contract.{method}Eq columns {t} {b} {c} 16 (by decide) {bank}.ok {bank}.tableOK,Contract.width {t} {p} {b} {c} 16 u {n} (by decide)]
def keptBatches : List (Frame (fineCheck S)) := fine{n}x{b} S {min(4, width(n))}
def otherBatches : List (Frame (poolCheck S)) := pool{n}x{b} S
def kept := concat keptBatches
def other := concat otherBatches
def row : Sparse.Index.TerminalRow {n} {p} :=
  Sparse.Index.TerminalRow.ofBatches (S:=S) checked keptBatches otherBatches
#print axioms row
end
end {ns}
"""


def nine(n, t):
    out = "import Uniform2754ChainPrefixProofIndexFinish\n"
    out += imports("Ceiling", *(f"CombinedQ{n}C{c}" for c in range(3)))
    return out + f"""namespace {PREFIX}.Sparse.Index
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 500000
set_option Elab.async false


namespace Nine{n}
def family : NineFamily {n} :=
  ⟨Memo.FramesQ{n}T33BP.row,
   Memo.FramesQ{n}T34BP.row,
   Memo.FramesQ{n}T35BP.row,
   Memo.FramesQ{n}T37BP.row,
   Memo.FramesQ{n}T38BP.row,
   Memo.FramesQ{n}T39BP.row,
   Memo.FramesQ{n}T41BP.row,
   Memo.FramesQ{n}T42BP.row,
   Memo.FramesQ{n}T43BP.row⟩
def terminals := family.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (terminals p) (selectedSheet {t} p (blockAt p) (p.val%4) u {n}) :=
  family.terminalPrices u p hp h

theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (allowRounded {n} (terminals p)) (rounded {n} (terminals p) (selectedSheet {t} p (blockAt p) (p.val%4) u {n})) :=
  family.roundedPrices u p hp h
#print axioms roundedPrices
end Nine{n}
end
end {PREFIX}.Sparse.Index
"""


def fourth(ns, source, body):
    return source + f"namespace {ns}\nopen {ORDERED}\nopen Finset\n" + OPTIONS + body + f"end\nend {ns}\n"


def page(n, b, t):
    p = 4*b+3
    ns = MEMO + f".Portable.Q{n}P{p}"
    source = imports("JointFourthSheet", "Reuse")
    source += "import Uniform2754ChainPrefixProofDeckB5N3Ready\n"
    source += "import Uniform2754ChainFootprintUniversalCharge\n"
    source += imports(f"PortableQ{n}P{p}Columns")
    return fourth(ns, source, f"""def smallX := Rim.cut Block5N3.table 3 3
theorem smallXOk : smallX = Ending.sliced 3 :=
  Rim.valid (n:=3) Block5N3.checked (by decide) (by decide)
def S := Joint.priced Gather.Universal.Late.fourth smallX memoPool {t} {b}
def U := UniversalPages.cached memoPool {b}
def F : List (Frame (fineCheck S)) := fourthFine{n}x{b} S
def M : List (Frame (poolCheck U)) := fourthPool{n}x{b} U
def page := Sparse.fromRows (concat F) (concat M)
theorem poolBound : ∀ x ∈ concat M, x.2.1+x.2.2.1 ≤ {n} := by decide +kernel
theorem price (u : ℕ) :
    Sparse.Checks page (Joint.target Gather.Universal.Late.fourth {t} {n} {p} u) :=
  Joint.frames (b:={b}) (X:=smallX) memoPool u smallXOk rfl rfl F M
    (UniversalPages.selected_entries memoPool {t} {b} u (by decide) (by decide) M poolBound)
#print axioms price
""")


def join(n, t):
    names = [f"Memo.Portable.Q{n}P{p}" for p in (35, 39, 43)]
    vals = ",\n   ".join([s+".page" for s in names] + [s+".price" for s in names])
    ns = PREFIX + f".Sparse.Index.Final{n}"
    source = imports("UniversalJoin", f"Nine{n}", *(f"PortableJointQ{n}P{p}" for p in (35, 39, 43)))
    return fourth(ns, source, f"""open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
def sheets := Memo.Joint.target Gather.Universal.Late.fourth {t} {n}
theorem earlier (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) (h : p.val%4≠3) :
    Checks (Nine{n}.terminals p) (sheets p u) := by
  rw [sheets,Memo.Joint.earlier _ _ _ _ _ h]
  exact Nine{n}.terminalPrices u p hp h
def joined : Joined sheets :=
  ⟨Nine{n}.terminals,earlier,
   {vals}⟩
def terminals := joined.terminals
theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (terminals p) (sheets p u) := joined.terminalPrices u p hp
theorem roundedPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (allowRounded {n} (terminals p)) (rounded {n} (terminals p) (sheets p u)) :=
  joined.roundedPrices {n} u p hp
#print axioms roundedPrices
""")


def width(n):
    return 8 if n <= 16 else 4 if n <= 18 else 2 if n <= 21 else 1


def stride(n):
    return min(16, max(2, (7 * 28**4) // (2 * n**4)))


def tables(n, keys):
    t = 4 if n < 20 else 3
    yield from banks(n)
    yield f"KeySet{n}", keyset(n, keys)
    for b in (8, 9, 10):
        for c in range(3):
            yield from earlier(n, t, b, c)
        p = 4*b+3
        yield f"PortableQ{n}P{p}Columns", columns(b, keys, n, width(n), stride(n))
        yield f"PortableJointQ{n}P{p}", page(n, b, t)
    yield f"Nine{n}", nine(n, t)
    yield f"PortableJointJoin{n}", join(n, t)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--through", type=int, choices=range(9, 29), default=9)
    args = parser.parse_args()
    data = json.loads((DATA / "Uniform2754TerminalJoint.json").read_text())
    files = {NATIVE + m + ".lean": body.encode()
             for n in range(9, 29) for m, body in tables(n, data[str(n)])}
    manifest = "".join(f"{hashlib.sha256(files[f]).hexdigest()}  {f}\n" for f in sorted(files))
    if manifest != (DATA / "Uniform2754TerminalJoint.sha256").read_text():
        raise ValueError("Joint terminal modules differ from the SHA-256 manifest")
    args.output.mkdir(parents=True, exist_ok=True)
    for n in range(9, args.through+1):
        for m, _ in tables(n, data[str(n)]):
            name = NATIVE + m + ".lean"
            (args.output / name).write_bytes(files[name])


if __name__ == "__main__":
    main()
