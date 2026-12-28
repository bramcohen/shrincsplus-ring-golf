"""Emit the 66 high-load numerators, with the existing low-load ticks."""

from contextlib import redirect_stdout
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_rounded_pool import evaluate, replay

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "generators"))
from Uniform2754ChainLateProofDpDirectFees import EARLY, NS


def source(cells):
    total = sum(map(sum, EARLY)) + sum(t for _, t in cells.values())
    assert total <= 723_609_753
    out = f"""import Uniform2754ChainLateProofDpDirectScalar

namespace {NS}.Six
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
"""
    for j, name in enumerate(("numerator", "ticks")):
        out += f"\ndef {name} (k : Fin 3) (i : Fin 28) :=\n  let v : List ℕ := match k.val with\n"
        for k in range(3):
            values = (EARLY[k] if j else [0]*6) + [cells[k, n][j] for n in range(7, 29)]
            terms = [str(v) if j or not v else hex(v) for v in values]
            out += f"    | {k} => [" + ",\n      ".join(terms) + "]\n"
        out += "    | _ => []\n  v.getD i.val 0\n"
    return out + f"""
theorem totals : (∑ k, ∑ i, ticks k i) = {total} := by decide +kernel

theorem amounts : DirectAmountsFit numerator ticks := by decide +kernel

end {NS}.Six
"""


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with redirect_stdout(sys.stderr):
        data, _, _, _ = evaluate(replay.R.generate(verify=True))
    print(source(data), end="")
