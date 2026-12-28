"""Generate an isolated prefix certificate for one of the six rate families."""

import sys


def generate(f, sample=False):
    assert 0 <= f <= 5
    out = """import LateDirectTables
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

"""
    if sample:
        out += "set_option profiler true\n"
    if f == 0:
        out += "theorem root_ok : column detailTable 0 0 0 false = true := by decide +kernel\n"
    else:
        for e in ([0, 4] if sample else range(11)):
            for i in ("false", "true"):
                out += f"""
theorem row{f}_{e}_{i} :
    every (fun l => column detailTable {f} {e} l {i}) {11-e} = true := by decide +kernel
"""
        if not sample:
            out += f"""
theorem rows{f} (e l : Nat) (h : e+l ≤ 10) (i : Bool) :
    column detailTable {f} e l i = true := by
  match e with
"""
            for e in range(11):
                out += f"""  | {e} =>
    cases i
    · exact every_ok row{f}_{e}_false l (by omega)
    · exact every_ok row{f}_{e}_true l (by omega)
"""
            out += "  | n+11 => omega\n"
    return out + "\nend Uniform2754.LateProduct.Fast.Bank\n"


if __name__ == "__main__":
    print(generate(int(sys.argv[1]), "--sample" in sys.argv[2:]), end="")
