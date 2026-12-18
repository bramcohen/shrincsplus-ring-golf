import Uniform2754OutsideTripleInteriorWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- Best spaced subset of the first m positions. -/
def spaced (g : ℕ) (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | x+1 => max (spaced g w x) (w x + spaced g w (x-(g-1)))
termination_by m => m
decreasing_by all_goals omega

theorem spacedNN (g : ℕ) (w : ℕ → ℚ) (m : ℕ) : 0 ≤ spaced g w m := by
  induction m with
  | zero => rw [spaced]
  | succ i ih => rw [spaced];exact le_max_of_le_left ih

/-- A block can carry arbitrary nonnegative masses summing to at most A.
Increments of the best spaced subset value are dual prices for the blocks. -/
theorem spacedBound {g M : ℕ} (hg : 0 < g) (w q : ℕ → ℚ) {A : ℚ}
    (nn : ∀ x < M, 0 ≤ q x)
    (block : ∀ t < M, (∑ x ∈ range M, if t ≤ x ∧ x < t+g then q x else 0) ≤ A) :
    (∑ x ∈ range M, w x * q x) ≤ spaced g w M * A := by
  let B := spaced g w
  let δ := fun t => B (t+1) - B t
  have pos (t) : 0 ≤ δ t := by
    apply sub_nonneg.mpr
    change spaced g w t ≤ spaced g w (t+1)
    conv => rhs; rw [spaced]
    exact le_max_left _ _
  have total (m) : (∑ t ∈ range m,δ t) = B m := by
    unfold δ
    rw [sum_range_sub,show B 0=0 by unfold B;rw [spaced],sub_zero]
  have partialSum (m) (h : m ≤ M) :
      (∑ t∈ range M,if t < m then δ t else 0) = B m := by
    rw [←sum_filter,show ((range M).filter fun t => t < m) = range m by
      ext i;simp only [mem_filter,mem_range];omega,total]
  have paid (x) (hx : x < M) :
      w x * q x ≤ ∑ t ∈ range M, δ t * (if t ≤ x ∧ x < t+g then q x else 0) := by
    have step (t) : δ t * (if t ≤ x ∧ x < t+g then q x else 0) =
        ((if t < x+1 then δ t else 0) - (if t < x-(g-1) then δ t else 0)) * q x := by
      split_ifs <;> first | omega | ring
    simp_rw [step]
    rw [←sum_mul,sum_sub_distrib,partialSum _ hx,partialSum _ (by omega)]
    apply mul_le_mul_of_nonneg_right _ (nn x hx)
    apply le_sub_iff_add_le.mpr
    change w x + B (x-(g-1)) ≤ spaced g w (x+1)
    conv => rhs; rw [spaced]
    exact le_max_right _ _
  apply le_trans (sum_le_sum fun x hx => paid x (mem_range.mp hx))
  rw [sum_comm]
  simp only [←mul_sum]
  apply le_trans (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (block t (mem_range.mp ht)) (pos t))
  rw [←sum_mul,total]

#print axioms spacedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
