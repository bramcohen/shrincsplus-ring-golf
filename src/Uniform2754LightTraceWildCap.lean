import Uniform2754LightClippedSum
import Uniform2754LightFitStripSum

/-! UNTESTED. The conditional wild suffix of `clippedSum` is bounded by the wild count times summed `bareCell` ceilings at offset `m`, over the
exact range `n - m`. When the wild count is zero no `bareCell` proof is needed. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The wild suffix at offset `m` over `n - m` cells is at most `d.wild b * cap` from termwise ceilings, the ceilings being needed
only when `d.wild b` is not zero. -/
theorem wildSuffix_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b m n : Nat) (ceil : Nat → Nat) (cap : Nat)
    (hk : d.wild b ≠ 0 → ∀ j, j < n - m → bareCell q i k d b (m+j) ≤ ceil j)
    (hsum : d.wild b ≠ 0 → sumTo ceil (n - m) ≤ cap) :
    (if d.wild b = 0 then 0 else d.wild b * sumTo (fun j => bareCell q i k d b (m+j)) (n-m)) ≤ d.wild b * cap := by
  by_cases z : d.wild b = 0
  · rw [if_pos z]
    exact Nat.zero_le _
  · rw [if_neg z]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (sumTo_le_sumTo _ ceil _ (hk z)) (hsum z))

#print axioms wildSuffix_le

end Uniform2754.LightNumericBill
