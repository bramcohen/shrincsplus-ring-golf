import Uniform2754LightTraceInitialCap

/-! UNTESTED. The stage one trace sum cap transferred to compact inputs: when the compact witness `dC` has the same `initialCell` on the range, its
ceilings bound the actual `traceSum`. The cell agreement is a premise because `initialCell` reads its inputs through private helpers of `TraceSum`;
the root slice, wild count, counts, menu and lanes at stage one are what that premise has to establish. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `traceSum` at `b = 1` from ceilings of the compact witness. -/
theorem traceSum_one_compact_le (q : Nat) (i : Fin 3) (k : Nat) (d dC : StripInputs) (ceil : Nat → Nat) (cap : Nat)
    (hcell : ∀ x, x < q+1-k → initialCell q i k d x = initialCell q i k dC x)
    (hk : ∀ x, x < q+1-k → initialCell q i k dC x ≤ ceil x)
    (hsum : sumTo ceil (q+1-k) ≤ cap) : traceSum q i k d 1 ≤ cap := by
  apply traceSum_one_le q i k d ceil cap _ hsum
  intro x hx
  rw [hcell x hx]
  exact hk x hx

#print axioms traceSum_one_compact_le

end Uniform2754.LightNumericBill
