import SourceFlagOrder2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired PhysicalRanks
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-! SourceLean2752.md, Evaluate the flag comparison at a single coefficient. -/
variable (u : ℕ) (b : Fin 11) (m : Mask)

def probe (j i : ℕ) : ℚ := if i=j then 1 else 0

theorem probe_nonneg (j i : ℕ) : 0 ≤ probe j i := by
  unfold probe
  split <;> norm_num

theorem probe_eq (n : ℚ) (k l t j : ℕ) (hj : j ≤ k+l+t) :
    evalPowers u b m n k (l+t) t (probe j) = axis u b m n k l t j := by
  rw [unpack, sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp [probe]
  · intro i _ hi
    simp [probe, hi]

theorem late_axis (n : ℚ) (k l t j : ℕ) (hj : j ≤ k+l+t) :
    applyFlags (status k l t) (chosen k l t) (lastBlock k l t) u b m n (probe j) =
    axis u b m n k l t j := by
  rw [actual_flags, probe_eq _ _ _ _ _ _ _ _ hj]

theorem early_axis (n : ℚ) (k l t j : ℕ) (hj : j ≤ k+l+t) :
    applyFlags (status k l t) (chosen k l t) (fun _ => False) u b m n (probe j) =
    axis u b m n k (l+t) 0 j := by
  rw [early_flags]
  exact probe_eq u b m n k (l+t) 0 j (by omega)

theorem axis_le (n : ℚ) (hn : 0 ≤ n) (k l t j : ℕ) (hj : j ≤ k+l+t) :
    axis u b m n k l t j ≤ axis u b m n k (l+t) 0 j := by
  rw [← late_axis u b m n k l t j hj, ← early_axis u b m n k l t j hj]
  exact flags_le _ _ _ _ _ _ _ hn _ (probe_nonneg j)

theorem plain_le (k l t j : ℕ) (hj : j ≤ k+l+t) :
    plain u b m k l t j ≤ plain u b m k (l+t) 0 j :=
  axis_le u b m 1 (by norm_num) k l t j hj

theorem split_le (k l t j : ℕ) (hj : j ≤ k+l+t) (z : Bool) :
    splitTag u b m k l t j z ≤ splitTag u b m k (l+t) 0 j z := by
  cases z
  · exact axis_le u b m 0 le_rfl k l t j hj
  have h := flags_gap (status k l t) (chosen k l t) (lastBlock k l t) u b m
    (probe j) (probe_nonneg j)
  rw [late_axis _ _ _ _ _ _ _ _ hj, late_axis _ _ _ _ _ _ _ _ hj,
    early_axis _ _ _ _ _ _ _ _ hj, early_axis _ _ _ _ _ _ _ _ hj] at h
  exact div_le_div_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 2)

#print axioms probe_nonneg
#print axioms probe_eq
#print axioms late_axis
#print axioms early_axis
#print axioms axis_le
#print axioms plain_le
#print axioms split_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
