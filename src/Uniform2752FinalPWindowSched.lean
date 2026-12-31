import Uniform2754HeaderPWindows
import Uniform2752FinalPMeanCap
import Uniform2754DrawPScale
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
 (InScanH InScan5713 MeanCapEnds meanCapEnds_5713 tighterMeanCapP)
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
theorem windowRows (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
  1 ≤ r ∧ r ≤ 3114/1000 ∧ r*40000 + r*r*3200 + 1 ≤ 160000 := by
 simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
 rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
theorem poolCost {cap heavy r a b : ℚ} (hr : 1 ≤ r) (sum : a + b ≤ cap) (high : b ≤ heavy) :
  (r*a + r*r*b)/10^6 ≤ pooled cap heavy r := by
 unfold pooled
 have pos := mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hr)
 refine div_le_div_of_nonneg_right ?_ (by norm_num)
 linarith only [mul_le_mul_of_nonneg_left sum (zero_le_one.trans hr),
  mul_le_mul_of_nonneg_left high pos]
#print axioms windowRows
#print axioms poolCost
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
