import Uniform2752RetainPicks
import Uniform2752RetainBinomial
import Mathlib.Tactic.GCongr

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def rates (N g m : ℕ) : List ℕ :=
  let y := min N g
  let z := min y m
  List.replicate z 4 ++ (List.replicate (y-z) 2 ++ List.replicate (N-y) 1)

theorem length_rates (N g m : ℕ) : (rates N g m).length = N := by
  simp only [rates, List.length_append, List.length_replicate]
  omega

theorem last_bin (n x w r : ℕ) :
    (∑ e ∈ range (n+1), (n.choose e : ℚ) * (1:ℚ)^e *
      (if x+(w+e)=r then (1:ℚ) else 0)) =
    if x+w ≤ r then (n.choose (r-(x+w)) : ℚ) else 0 := by
  by_cases h : x+w ≤ r
  · rw [if_pos h]
    by_cases b : r-(x+w) ≤ n
    · rw [sum_eq_single_of_mem (r-(x+w)) (mem_range.mpr (by omega))]
      · simp [show x+(w+(r-(x+w)))=r by omega]
      intro i _ ne
      simp [show x+(w+i) ≠ r by omega]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < r-(x+w)), Nat.cast_zero]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    simp [show x+(w+i) ≠ r by omega]
  rw [if_neg h]
  apply sum_eq_zero
  intro i _
  simp [show x+(w+i) ≠ r by omega]

theorem mass_rates (N g m r : ℕ) : mass (rates N g m) r = (picks N g m r : ℚ) := by
  unfold mass rates picks
  simp only [pick_append, pick_replicate, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [Nat.cast_one, last_bin]
  split <;> push_cast <;> ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
