"""Generate the integer prefix omissions and their weighted Lean check."""
import argparse
import csv
from pathlib import Path

HEAD = """import Uniform2754OrderedStartOverflowTotals

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Batch OrderedViews
noncomputable section
set_option maxHeartbeats 9200000
set_option maxRecDepth 50000
set_option Elab.async false
set_option exponentiation.threshold 512

namespace Start.Pooled

def omitted : ℕ → ℕ → ℕ
"""

TAIL = """  | _, _ => 0

def omittedFee : ℚ :=
  ∑ k : Fin 3, ∑ n ∈ loads,
    commonPrice k n * (Load.unitCap k * ((omitted k.val n : ℚ) / 2^256))

theorem omission_limit : omittedFee ≤ 3 / 2^20 := by decide +kernel

#print axioms omission_limit
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
"""


def generate(source, out):
    remaining = {(k, n) for k in range(3) for n in range(29, 54)}
    data = {}
    with source.open(newline="") as stream:
        rows = csv.reader(stream)
        if next(rows) != ["k", "n", "loss_num"]:
            raise ValueError("unexpected header")
        for row in rows:
            k, n, num = map(int, row)
            if (k, n) not in remaining or num < 0:
                raise ValueError(row)
            remaining.remove((k, n))
            data[k, n] = num
    if remaining:
        raise ValueError(f"missing omissions for {sorted(remaining)}")
    body = "".join(f"  | {k}, {n} => {num}\n" for (k, n), num in sorted(data.items()))
    out.mkdir(exist_ok=True, parents=True)
    (out / "Uniform2754OrderedStartLoss.lean").write_text(HEAD + body + TAIL)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loss", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    generate(args.loss, args.out)
