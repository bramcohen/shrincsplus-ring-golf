import Uniform2754LateProductRateBoxEq
import Uniform2754LateProductRateFoldRead
import Uniform2754LateProductRateFixedRead

/-! LateFormula2752. Evaluate signed boxes directly without a fixed matrix bank. -/
namespace Uniform2754.LateProduct.Fast
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

def formulaRate (u b e l : ℕ) (i o : Bool) (t : ℕ) :=
  (2^544, Box.eval u b e l i o t)

theorem formula_read {u b k e l t s : ℕ} {i o : Bool}
    (hb : b < 8) (h : k+e+l ≤ 28) (ht : t < 3) (hs : s ≤ k+e+l) :
    Raw.readRate (formulaRate u b e l i o t) k s = K u b k e l i o t s := by
  rw [formulaRate, Box.eval_eq, Fold.eval_eq (e := e) (l := l) hb (by omega) ht]
  exact fixed_read hb h ht hs

#print axioms formula_read
end Uniform2754.LateProduct.Fast
