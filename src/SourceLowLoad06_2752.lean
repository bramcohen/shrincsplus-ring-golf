import SourceFinalCheck2752

/-! Per-load `decide +kernel` certificate for load `q = 6` (`t = 5`), covering both direct
(`zeroNat 5`) and walk (`finalWidths 5`). Timed probe module for VM scheduling. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem directLoad06 :
    decide (zeroNat 5 * 2^512 ≤ directLimit 5 * directDen 5) = true := by
  decide +kernel

set_option profiler true in
theorem walkLoad06 : finalWidths 5 = true := by
  decide +kernel

theorem finalRow06 : finalRow 5 = true := by
  unfold finalRow
  rw [if_pos (by decide), if_pos (by decide), directLoad06, walkLoad06]
  rfl

#print axioms directLoad06
#print axioms walkLoad06
#print axioms finalRow06
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
