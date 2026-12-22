import Uniform2754LightInitViewCell
import Uniform2754LightInitStripCap

/-! UNTESTED. The `initialCell` agreement assumed in `InitCompact` and `InitStripCap` discharged from field level facts, through the public view and
without touching `TraceSum`. With a zero wild count only the root slice, menu, lanes and root count facts are needed. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `initialCell` agreement from field level facts. -/
theorem initialCell_eq_fields (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x : Nat)
    (hr : ∀ a, d.ordinary 1 x 0 0 a 0 0 = d'.ordinary 1 x 0 0 a 0 0) (hw : d.wild 1 = d'.wild 1)
    (hm : d.menu 1 = d'.menu 1) (hl : d.lanes 1 = d'.lanes 1)
    (hroot : k+x ≤ q → ∀ n e, d.counts 1 x 0 0 0 0 n e = d'.counts 1 x 0 0 0 0 n e)
    (hcounts : d.wild 1 ≠ 0 → ∀ y, y < q+1-k-x → ∀ c, c < (if y == 0 then 1 else 2) →
      ∀ z, z < q+1-k-x-y → ∀ e, e < (if z == 0 then 1 else 2) →
        ∀ n f, d.counts 1 x y z c e n f = d'.counts 1 x y z c e n f) :
    initialCell q i k d x = initialCell q i k d' x := by
  rw [initialCell_view, initialCell_view]
  exact initialCellView_eq q i k d d' x hr hw hm hl hroot hcounts

/-- UNTESTED. The stage one trace sum bound with one compact witness per column, the cell agreement given by field level facts. -/
theorem traceSum_one_fields_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (dC : Nat → StripInputs)
    (ceil : Nat → Nat) (cap : Nat)
    (hr : ∀ x, x < q+1-k → ∀ a, d.ordinary 1 x 0 0 a 0 0 = (dC x).ordinary 1 x 0 0 a 0 0)
    (hw : ∀ x, x < q+1-k → d.wild 1 = (dC x).wild 1)
    (hm : ∀ x, x < q+1-k → d.menu 1 = (dC x).menu 1) (hl : ∀ x, x < q+1-k → d.lanes 1 = (dC x).lanes 1)
    (hroot : ∀ x, x < q+1-k → k+x ≤ q → ∀ n e, d.counts 1 x 0 0 0 0 n e = (dC x).counts 1 x 0 0 0 0 n e)
    (hcounts : ∀ x, x < q+1-k → d.wild 1 ≠ 0 → ∀ y, y < q+1-k-x → ∀ c, c < (if y == 0 then 1 else 2) →
      ∀ z, z < q+1-k-x-y → ∀ e, e < (if z == 0 then 1 else 2) →
        ∀ n f, d.counts 1 x y z c e n f = (dC x).counts 1 x y z c e n f)
    (hk : ∀ x, x < q+1-k → initialCell q i k (dC x) x ≤ ceil x)
    (hsum : sumTo ceil (q+1-k) ≤ cap) : traceSum q i k d 1 ≤ cap :=
  traceSum_one_perColumn_le q i k d dC ceil cap
    (fun x hx => initialCell_eq_fields q i k d (dC x) x (hr x hx) (hw x hx) (hm x hx) (hl x hx) (hroot x hx) (hcounts x hx))
    hk hsum

#print axioms initialCell_eq_fields
#print axioms traceSum_one_fields_le
end Uniform2754.LightNumericBill
