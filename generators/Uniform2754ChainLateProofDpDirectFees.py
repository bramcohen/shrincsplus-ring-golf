"""Emit kernel checks for the proposed twelve-date direct bounds.

The scalar inputs are upper-bound targets, not evidence for the recurrence.
The recurrence and small-load inequalities are premises of weightedDirect.
"""
import argparse
import csv
from pathlib import Path

NS = ("Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple."
      "Repair.Lag.Physical.Late.Rows")
MODULE = "Uniform2754ChainLateProofDpDirectFees"
INPUT = Path(__file__).resolve().parents[1] / "data" / "Uniform2754LateDirect.csv"
# Whole-cell allowances for loads 3 through 6, padded for the two zero loads.
EARLY = [
    [0, 0, 78, 745299, 3870819, 8189112],
    [0, 0, 6, 39544, 596996, 2774833],
    [0, 0, 1, 320, 8515, 109062],
]


def read(path):
    rows = {}
    with path.open(newline="") as source:
        for row in csv.DictReader(source):
            key = int(row["k"]), int(row["n"])
            pair = int(row["numerator"]), int(row["ticks"])
            if key in rows or min(pair) < 0:
                raise ValueError(f"Invalid direct row {key}")
            rows[key] = pair
    if rows.keys() != {(k, n) for k in range(3) for n in range(7, 29)}:
        raise ValueError("Expected widths 0..2 and loads 7..28")
    return rows


def generate(rows):
    out = f"""import Uniform2754ChainLateProofDpDirectScalar

namespace {NS}
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
"""
    for field, name in enumerate(["directNumerator", "directTicks"]):
        out += f"\ndef {name} (k : Fin 3) (i : Fin 28) :=\n  let v : List ℕ := match k.val with\n"
        for k in range(3):
            prefix = [0] * 6 if field == 0 else EARLY[k]
            values = prefix + [rows[k, n][field] for n in range(7, 29)]
            terms = [hex(x) if field == 0 and x else str(x) for x in values]
            out += f"    | {k} => [" + ",\n      ".join(terms) + "]\n"
        out += "    | _ => []\n  v.getD i.val 0\n"
    return out + f"""
theorem directTotals : (∑ k, ∑ i, directTicks k i) = 709744959 := by decide +kernel

theorem directAmounts : DirectAmountsFit directNumerator directTicks := by decide +kernel

#print axioms directTotals
#print axioms directAmounts
end {NS}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    content = generate(read(INPUT))
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / f"{MODULE}.lean").write_text(content)
