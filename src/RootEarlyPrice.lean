import RootGamePool
import RootGameCompare
namespace Short2755.Primary.RootGame
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit
open Grid.Join.CoverageSplit.RootInactive (both pooled kept room)
open _root_.Short2755.Primary.Grid.Join.Measure
open Finset
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

def cutoff : ℚ := 2^62
def spill (x : ℚ) := x * max 0 (x-cutoff)

theorem allowance (w : Row) (hw : w ∈ tightTable) :
    (cutoff+2)*Flex.budget w ≤ 306/1000*(w.second*scale^2) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem byPrice (x : ℚ) (hx : 0 ≤ x) :
    x^2 ≤ (cutoff+2)*price x + spill x := by
  have hd : d .equal = 346367/500000 := by decide +kernel
  have hn : 0 ≤ spill x := mul_nonneg hx (le_max_left _ _)
  unfold price clip
  by_cases h : x ≤ 2*d .equal
  · rw [min_eq_left h,hd]
    unfold cutoff
    norm_num
    linarith only [hn,sq_nonneg x]
  rw [min_eq_right (le_of_not_ge h),hd]
  rw [hd] at h
  by_cases e : x ≤ cutoff
  · unfold cutoff at *
    nlinarith only [hn,not_le.mp h, mul_nonneg
      (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr e)]
  have hp : x*(x-cutoff) ≤ spill x := mul_le_mul_of_nonneg_left (le_max_right _ _) hx
  unfold cutoff at *
  linarith only [hp,not_le.mp e]
#print axioms allowance
#print axioms byPrice
end
end Short2755.Primary.RootGame
