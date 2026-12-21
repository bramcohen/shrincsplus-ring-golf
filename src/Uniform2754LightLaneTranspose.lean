import Uniform2754LightEvalCached

/-! UNTESTED. Reindex the split lanes by the cold counts i = p-t,
j = D-k. Retain the raw guards, so this needs no support assumptions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Reuse
noncomputable section
set_option maxHeartbeats 2600000

private theorem extendLaneSum (n N : ℕ) (hn : n ≤ N) (f : ℕ → ℕ) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ range (N+1), if i ≤ n then f i else 0 := by
  rw [← sum_filter]
  have he : (range (N+1)).filter (fun i => i ≤ n) = range (n+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he]

private theorem laneTriangle (N : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ p ∈ range (N+1), ∑ t ∈ range (p+1), f p t) =
    ∑ i ∈ range (N+1), ∑ t ∈ range (N-i+1), f (i+t) t := by
  have row (p : ℕ) (hp : p ∈ range (N+1)) :
      (∑ t ∈ range (p+1), f p t) =
        ∑ i ∈ range (N+1), if i ≤ p then f p (p-i) else 0 := by
    rw [← extendLaneSum p N (Nat.le_of_lt_succ (mem_range.mp hp)) (fun i => f p (p-i))]
    exact (sum_range_reflect (f p) (p+1)).symm
  rw [sum_congr rfl row, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  let g := fun p => if i ≤ p then f p (p-i) else 0
  have split := sum_range_add g i (N-i+1)
  rw [show i+(N-i+1) = N+1 by omega] at split
  have hz : ∑ p ∈ range i, g p = 0 := by
    refine sum_eq_zero fun p hp => ?_
    exact if_neg (Nat.not_le.mpr (mem_range.mp hp))
  rw [hz, zero_add] at split
  refine split.trans (sum_congr rfl fun t _ => ?_)
  simp [g]

def hotKernel (b A : ℕ) (hot quiet : ℕ → ℕ → ℕ)
    (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) (i j : ℕ) :=
  ∑ t ∈ range (min 25 b-i+1),
    if t ≤ A ∧ i+A ≤ b ∧ j ≤ b-(i+t) then
      ∑ k ∈ range (b-(i+t)-j+1),
        (hot t k * fee (i+t) t false (j+k) k + quiet t k * fee (i+t) t true (j+k) k)
    else 0

theorem evalLanes_transpose (b A : ℕ) (cold hot quiet : ℕ → ℕ → ℕ)
    (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) :
    evalLanes b A cold hot quiet fee =
      ∑ i ∈ range (min 25 b+1), ∑ j ∈ range (b+1), cold i j * hotKernel b A hot quiet fee i j := by
  simp only [evalLanes, lightSumTo_eq, lanePay_eq]
  rw [laneTriangle]
  refine sum_congr rfl fun i _ => ?_
  simp only [hotKernel, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ≤ A ∧ i+t+A ≤ b+t
  · rw [if_pos ht, laneTriangle, extendLaneSum (b-(i+t)) b (Nat.sub_le _ _)]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ≤ b-(i+t)
    · rw [if_pos hj, if_pos (show t ≤ A ∧ i+A ≤ b ∧ j ≤ b-(i+t) by omega), mul_sum]
      simp only [Nat.add_sub_cancel]
    · rw [if_neg hj, if_neg (show ¬ (t ≤ A ∧ i+A ≤ b ∧ j ≤ b-(i+t)) by omega), mul_zero]
  · rw [if_neg ht]
    symm
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg (show ¬ (t ≤ A ∧ i+A ≤ b ∧ j ≤ b-(i+t)) by omega), mul_zero]

#print axioms evalLanes_transpose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
