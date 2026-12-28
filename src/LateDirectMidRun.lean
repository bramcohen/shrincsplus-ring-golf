import LateDirectTwinRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

def middle (D A n k bits Z : Nat) (P : Nat → Nat) :=
  total (fun d => if 6-k ≤ d then
    if d < 11-k then times (digit Z bits d * (D^(n-d) * A^(n-(k+d)))) (P d)
    else 0
    else 0) (n+1)

def midBudget (D A n bits B : Nat) := (n+1) * (2^bits * (D^n * A^n) * B)

end Uniform2754.LateProduct.Fast.Bank.Run
