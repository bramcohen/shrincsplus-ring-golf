import Uniform2754LightInitViewHead

/-! UNTESTED. The remaining stage one sum through the public view: the later part `viewLater` from the finite `bareDigit` support, and the whole
`initialCellView` from the first term at `y = 0` and the later terms at `y >= 1`. With a zero wild count the later part is not read, so no positive
`y` data is demanded. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `viewLater` from the menu, lanes and counts agreeing on the finite `bareDigit` domain at `y`. -/
theorem viewLater_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x y : Nat)
    (hm : d.menu 1 = d'.menu 1) (hl : d.lanes 1 = d'.lanes 1)
    (hc : ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < q+1-k-x-y → ∀ e, e < (if z == 0 then 1 else 2) →
      ∀ n f, d.counts 1 x y z c e n f = d'.counts 1 x y z c e n f) :
    viewLater q i k d x y = viewLater q i k d' x y := by
  simp only [viewLater, hm, hl]
  apply sumTo_congr_lt
  intro a ha
  apply sumTo_congr_lt
  intro c hc'
  have e : bareDigit q k x (d.counts 1 x) y c = bareDigit q k x (d'.counts 1 x) y c := by
    funext n f
    exact bareDigit_congr q k x _ _ y c n f fun z hz e he => hc c hc' z hz e he n f
  rw [e]

/-- UNTESTED. The head-and-tail form depends on its parts only where it reads them: the head when the range is nonempty, the tail terms only for a
nonzero wild count. -/
theorem viewHeadTail_congr (r : Nat) (f f' g g' : Nat → Nat) (n : Nat)
    (hf : n ≠ 0 → f 0 = f' 0) (hg : r ≠ 0 → ∀ j, j < n - 1 → g (j+1) = g' (j+1)) :
    viewHeadTail r f g n = viewHeadTail r f' g' n := by
  unfold viewHeadTail
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn, hf hn]
    by_cases hr : r = 0
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr, sumTo_congr_lt _ (fun j => g' (j+1)) (n-1) (fun j hj => hg hr j hj)]

#print axioms viewLater_eq
#print axioms viewHeadTail_congr

end Uniform2754.LightNumericBill
