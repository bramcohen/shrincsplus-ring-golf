import Uniform2754HighSourceOrderedEventOrdTransferTally
import Uniform2754HighSourceOrderedEventOrdTransferMixed

/-! A positive incoming edge contributes one copy at its base price.
The remaining copies use the radius, or q when the other edge is closed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def parentCost (q : ℝ) (M a b : ℕ) :=
  ∑ m ∈ range M, q^m * (tally (allocations (m+1)) a b : ℝ)

theorem parentCost_eq (q : ℝ) (M a b : ℕ) :
    parentCost q M a b = partialMass q M a b := by
  simp only [parentCost,tally_eq,partialMass]

theorem parentCost_left {q : ℝ} (hq : 0 ≤ q) (M a : ℕ) :
    parentCost q M (a+1) 0 ≤ q^a := by
  rw [parentCost_eq]
  exact (partial_le hq _ _ _).trans_eq (by rw [hiddenMass])

theorem parentCost_right {q : ℝ} (hq : 0 ≤ q) (M b : ℕ) :
    parentCost q M 0 (b+1) ≤ q^b := by
  rw [parentCost_eq]
  exact (partial_le hq _ _ _).trans_eq (by rw [hiddenMass])

theorem parentCost_both {q : ℝ} (hq : 0 ≤ q) (M a b : ℕ) :
    parentCost q M (a+1) (b+1) ≤ (1+2*q)*radius q^a*radius q^b := by
  rw [mul_assoc,← pow_add]
  exact allocation_bound hq M a b

/-- The bound from the two-copy letter also pays for every larger
child multiplicity. The two parents may have different base costs. -/
theorem compressed_child {e q v l r a b c : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hq : e*(l+r) ≤ q) (hv : e*(a*l + b*r + c) ≤ v*q)
    (L R : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hL : ∀ i, L i ≤ a*l^i) (hR : ∀ i, R i ≤ b*r^i)
    (hB : ∀ i j, B i j ≤ c*l^i*r^j) (n : ℕ) :
    e^(n+1)*(L (n+1) + R (n+1) + ∑ i ∈ range (n+1), B i (n-i)) ≤ v*q^(n+1) := by
  refine le_trans ?_ (scaled_child hl hr ha hb hc he hq hv n)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg he _)
  refine add_le_add (add_le_add (hL _) (hR _)) ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => (hB i (n-i)).trans_eq (mul_assoc _ _ _)

#print axioms compressed_child
#print axioms parentCost_both
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
