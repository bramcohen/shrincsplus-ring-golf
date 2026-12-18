import Uniform2754ChainOrderedProofPromote
import Uniform2754ChainOrderedProofCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {I : Type} [DecidableEq I]

theorem pairOrder (A : Finset I) (r : I → ℚ) (m i : ℕ) :
    (m.factorial:ℚ) * (∑ X ∈ A.powersetCard m,
      (∏ a ∈ X, r a) * orderedCost (A \ X) r i) = orderedCost A r (m+i) := by
  have card : ((m+i).choose m:ℚ) * m.factorial * i.factorial = (m+i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ m+i by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  unfold orderedCost
  rw [←card]
  simp_rw [mul_left_comm (∏ a ∈ _, r a) (i.factorial:ℚ)]
  rw [←mul_sum,pairSum]
  ring

def activeCost (A B : Finset I) (r : I → ℚ) (m f : ℕ) :=
  ∑ i ∈ range (f+1), (f.choose i:ℚ) * orderedCost A r (m+i) * orderedCost B r (f-i)

theorem pricedOrder (A B : Finset I) (sep : Disjoint A B) (r : I → ℚ) (m f : ℕ) :
    (m.factorial:ℚ) * (∑ X ∈ A.powersetCard m,
      (∏ a ∈ X, r a) * orderedCost ((A \ X) ∪ B) r f) = activeCost A B r m f := by
  have eq (X : Finset I) := orderedCombine (A \ X) B (sep.mono_left sdiff_subset) r f
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  unfold activeCost
  refine sum_congr rfl fun i _ => ?_
  rw [←pairOrder]
  simp_rw [mul_sum,sum_mul]
  refine sum_congr rfl fun X _ => ?_
  ring
#print axioms pricedOrder
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
