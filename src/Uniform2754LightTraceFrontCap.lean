import Uniform2754LightClippedSum
import Uniform2754LightFitStripSum

/-! UNTESTED. The ordinary prefix of `clippedSum` for `b > 1` is bounded by ceilings of each `stripCell` at `x < min (q+1-k) (10-k)`; the wild
suffix is kept separate. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The prefix `sumTo (stripCell q i k d b) m` with `m = min (q+1-k) (10-k)` is at most `cap` from termwise ceilings. -/
theorem clippedPrefix_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) (ceil : Nat → Nat) (cap : Nat)
    (hk : ∀ x, x < min (q+1-k) (10-k) → stripCell q i k d b x ≤ ceil x)
    (hsum : sumTo ceil (min (q+1-k) (10-k)) ≤ cap) :
    sumTo (stripCell q i k d b) (min (q+1-k) (10-k)) ≤ cap :=
  Nat.le_trans (sumTo_le_sumTo _ ceil _ hk) hsum

#print axioms clippedPrefix_le

end Uniform2754.LightNumericBill
