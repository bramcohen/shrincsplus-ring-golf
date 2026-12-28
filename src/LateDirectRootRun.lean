import LateDirectWire
import Mathlib.Data.Nat.Choose.Basic

namespace Uniform2754.LateProduct.Fast.Bank.Run

def seed (k : Nat) : State := ⟨k,0,0,0,0,0,0⟩

def opening (P : Prices) (u n : Nat) (X : Values) (k : Nat) :=
  den u 0 ^ n * ((16*radix 0)^(n-k) *
    product P.fine 0 k 0 0 false (next n 0 X 3 (seed k) 0))

def start (T : Tape) (P : Prices) (u n N : Nat) :=
  let f := opening P u n (T.full n 1)
  every (fun k => decide (f k < T.marker)) (n+1) &&
    decide (total (fun k => n.choose k * (u-1)^(n-k) *
      charge u 0 n ((T.bill 0).fine false 3 (seed k)) (f k)) (n+1) ≤ N)

end Uniform2754.LateProduct.Fast.Bank.Run
