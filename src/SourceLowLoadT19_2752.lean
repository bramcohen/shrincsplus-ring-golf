import SourceFinalCheck2752

/-! Single-load `decide +kernel` certificate for `t = 19` (`q = 20`), covering both direct
(`zeroNat`) and walk (`finalWidths`). Isolated in its own module for Linux RSS headroom. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem directLoad_t19 :
    decide (zeroNat ⟨19, by decide⟩ * 2^512 ≤ directLimit ⟨19, by decide⟩ * directDen ⟨19, by decide⟩) = true := by
  decide +kernel

set_option profiler true in
theorem walkLoad_t19 : finalWidths ⟨19, by decide⟩ = true := by
  decide +kernel

theorem finalRow_t19 : finalRow ⟨19, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_pos (by decide), directLoad_t19, walkLoad_t19]
  rfl

#print axioms directLoad_t19
#print axioms walkLoad_t19
#print axioms finalRow_t19
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
