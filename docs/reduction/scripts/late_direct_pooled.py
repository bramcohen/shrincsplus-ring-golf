"""Generate the pooled comparisons for one prefix family."""

import sys


def generate(f):
    if not 1 <= f <= 5:
        raise ValueError("Expect a pooled family from 1 through 5")
    out = """import LateDirectTables
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

"""
    for d in range(29):
        for i in ("false", "true"):
            out += f"""theorem sum{f}_{d}_{i} :
    (Sums.test poolTable {f} {d} {i} false &&
     Sums.test poolTable {f} {d} {i} true) = true := by decide +kernel

"""
    out += f"""theorem sums{f} (d : Nat) (h : d ≤ 28) (i o : Bool) :
    Sums.test poolTable {f} d i o = true := by
  have select (a b : Bool) (ok : (a && b) = true) : (if o then b else a) = true := by
    rw [Bool.and_eq_true] at ok
    cases o
    · exact ok.1
    exact ok.2
  have both : (Sums.test poolTable {f} d i false && Sums.test poolTable {f} d i true) = true := by
    match d with
"""
    for d in range(29):
        out += f"""    | {d} =>
      cases i
      · exact sum{f}_{d}_false
      · exact sum{f}_{d}_true
"""
    out += """    | n+29 => omega
  have picked := select _ _ both
  cases o <;> exact picked

end Uniform2754.LateProduct.Fast.Bank
"""
    return out


if __name__ == "__main__":
    print(generate(int(sys.argv[1])), end="")
