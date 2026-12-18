import Uniform2754HighSourceOrbitOrders
import Alias29WeightedSelection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling Reentry.Partial.Flex.Wide
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
attribute [local instance] trails enumerateOrders
variable (L : List Rolling.Step) (H c a d : ℕ) {e : Weights}
    [DecidableEq (Wire L H c a d e)]

theorem blendCover {I : Type} (S : Finset I) (weight : I → ℚ)
    (positive : ∀ i∈S,0 ≤ weight i) (mass : 1 ≤ ∑ i∈S,weight i)
    (hits : I → Wire L H c a d e → ℕ) (r : I → Trail L)
    (reorder : ∀ i, orders L (r i) → Wire L H c a d e)
    (same : ∀ i∈S,∀ o,orderCount L (reorder i o).2=orderCount L (r i))
    (copies : ∀ i∈S,∀ w,(univ.filter (fun o => reorder i o=w)).card ≤ hits i w)
    (pay : Wire L H c a d e → ℚ)
    (cost : ∀ w,∑ i∈S,weight i*hits i w ≤ pay w) :
    1 ≤ ∑ w,pay w / orderCount L w.2 := by
  calc
    1 ≤ ∑ i∈S,weight i := mass
    _ ≤ ∑ i∈S,∑ w : Wire L H c a d e,weight i*hits i w / orderCount L w.2 := by
      apply sum_le_sum
      intro i hi
      simp_rw [mul_div_assoc,←mul_sum]
      exact le_mul_of_one_le_right (positive i hi)
        (coverOrders L H c a d (hits i) (r i) (reorder i) (same i hi) (copies i hi))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro w _
      rw [←sum_div]
      exact div_le_div_of_nonneg_right (cost w) (by positivity)

theorem quotaCover {I : Type} (S : Finset I) (width : I → ℚ) (target : ℚ)
    (positive : ∀ i∈S,0 ≤ width i) (need : 0 < target) (mass : target ≤ ∑ i∈S,width i)
    (hits : I → Wire L H c a d e → ℕ) (r : I → Trail L)
    (reorder : ∀ i, orders L (r i) → Wire L H c a d e)
    (same : ∀ i∈S,∀ o,orderCount L (reorder i o).2=orderCount L (r i))
    (copies : ∀ i∈S,∀ w,(univ.filter (fun o => reorder i o=w)).card ≤ hits i w)
    (pay : Wire L H c a d e → ℚ)
    (cost : ∀ w,∑ i∈S,min 1 (width i / target)*hits i w ≤ pay w) :
    1 ≤ ∑ w,pay w / orderCount L w.2 :=
  blendCover L H c a d S (fun i => min 1 (width i/target))
    (fun i m => le_min zero_le_one (div_nonneg (positive i m) need.le))
    (Reentry.Partial.Flex.Wide.Selection.fractional S width target need positive mass)
    hits r reorder same copies pay cost
#print axioms quotaCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
