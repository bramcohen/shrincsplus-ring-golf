import Uniform2754LightInitViewTail

/-! UNTESTED. `initialCellView` from the first term at `y = 0` and the later terms at `y >= 1`, with no assumed `initialCell` equality. With a zero wild
count only the first term data are demanded. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The stage one cell of two inputs from the root slice, wild count, menu and lanes, the root counts and, only for a nonzero wild count,
the finite `bareDigit` count data at every active `y`. -/
theorem initialCellView_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x : Nat)
    (hr : ∀ a, d.ordinary 1 x 0 0 a 0 0 = d'.ordinary 1 x 0 0 a 0 0) (hw : d.wild 1 = d'.wild 1)
    (hm : d.menu 1 = d'.menu 1) (hl : d.lanes 1 = d'.lanes 1)
    (hroot : k+x ≤ q → ∀ n e, d.counts 1 x 0 0 0 0 n e = d'.counts 1 x 0 0 0 0 n e)
    (hcounts : d.wild 1 ≠ 0 → ∀ y, y < q+1-k-x → ∀ c, c < (if y == 0 then 1 else 2) →
      ∀ z, z < q+1-k-x-y → ∀ e, e < (if z == 0 then 1 else 2) →
        ∀ n f, d.counts 1 x y z c e n f = d'.counts 1 x y z c e n f) :
    initialCellView q i k d x = initialCellView q i k d' x := by
  simp only [initialCellView, hw]
  apply viewHeadTail_congr
  · intro hn
    exact viewFirst_eq q i k d d' x 0 hr hw hm hl (fun _ h => hroot h)
      (fun hne c hc z hz e he n f => hcounts hne 0 (by omega) c hc z hz e he n f)
  · intro hne j hj
    exact viewLater_eq q i k d d' x (j+1) hm hl
      (fun c hc z hz e he n f => hcounts (by rw [hw]; exact hne) (j+1) (by omega) c hc z hz e he n f)

#print axioms initialCellView_eq
end Uniform2754.LightNumericBill
