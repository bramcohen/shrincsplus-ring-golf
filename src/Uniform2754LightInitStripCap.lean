import Uniform2754LightInitCompact

/-! UNTESTED. The stage one trace sum bound with a compact witness per active column `x` and the actual total of the ceilings: no equality of the full
`StripInputs` is assumed, only the `initialCell` agreement at each column with its own witness. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `traceSum` at `b = 1` from one compact witness `dC x` per column. -/
theorem traceSum_one_perColumn_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (dC : Nat → StripInputs)
    (ceil : Nat → Nat) (cap : Nat)
    (hcell : ∀ x, x < q+1-k → initialCell q i k d x = initialCell q i k (dC x) x)
    (hk : ∀ x, x < q+1-k → initialCell q i k (dC x) x ≤ ceil x)
    (hsum : sumTo ceil (q+1-k) ≤ cap) : traceSum q i k d 1 ≤ cap := by
  apply traceSum_one_le q i k d ceil cap _ hsum
  intro x hx
  rw [hcell x hx]
  exact hk x hx

#print axioms traceSum_one_perColumn_le
end Uniform2754.LightNumericBill
