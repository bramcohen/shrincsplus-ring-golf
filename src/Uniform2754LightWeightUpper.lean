import Uniform2754LightWeightPass

/-! UNTESTED. A zero arrival contributes nothing for every proposed weight. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem tablePass_le_paired {u b q : ℕ} {p : Menu} {i j : Bool} {T W : WeightTable}
    (w : Window) (hw : domain q w)
    (live : ∀ n ≤ q-w.k-w.x, ∀ e ≤ n, T (firstZero w) n e ≠ 0 →
      laneWeight u b q p i j w n e ≤ W (weightKey q n w) n e) :
    tablePass u b q p i j w (T (firstZero w)) ≤ pairedPass u b q T W w := by
  have ref : pairedPass u b q T (laneWeight u b q p i j) w =
      tablePass u b q p i j w (T (firstZero w)) :=
    pairedPass_table w hw (fun n _ e _ _ => laneWeight_key u b q p i j w n e)
  rw [← ref]
  unfold pairedPass
  rw [lightSumTo_eq, lightSumTo_eq]
  refine sum_le_sum fun n hn => Nat.mul_le_mul_left _ ?_
  rw [lightSumTo_eq, lightSumTo_eq]
  refine sum_le_sum fun e he => ?_
  by_cases zero : T (firstZero w) n e = 0
  · simp only [zero, if_pos rfl, le_refl]
  · simp only [if_neg zero, laneWeight_key]
    exact Nat.mul_le_mul_left _ (live n (Nat.le_of_lt_succ (mem_range.mp hn))
      e (Nat.le_of_lt_succ (mem_range.mp he)) zero)

#print axioms tablePass_le_paired
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
