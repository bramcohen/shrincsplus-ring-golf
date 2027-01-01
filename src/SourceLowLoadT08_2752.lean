import SourceFinalCheck2752

/-! Single-load `decide +kernel` certificate for `t = 8` (`q = 9`), covering both direct
(`zeroNat`) and walk (`finalWidths`). Isolated in its own module for Linux RSS headroom. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem directLoad_t08 :
    decide (zeroNat ⟨8, by decide⟩ * 2^512 ≤ directLimit ⟨8, by decide⟩ * directDen ⟨8, by decide⟩) = true := by
  decide +kernel

set_option profiler true in
theorem walkLoad_t08 : finalWidths ⟨8, by decide⟩ = true := by
  decide +kernel

theorem finalRow_t08 : finalRow ⟨8, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_pos (by decide), directLoad_t08, walkLoad_t08]
  rfl

#print axioms directLoad_t08
#print axioms walkLoad_t08
#print axioms finalRow_t08
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
