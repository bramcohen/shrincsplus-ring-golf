import SourceFinalCheck2752

/-! Single-load `decide +kernel` certificate for `t = 27` (`q = 28`), covering both direct
(`zeroNat`) and walk (`finalWidths`). Isolated in its own module for Linux RSS headroom. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem directLoad_t27 :
    decide (zeroNat ⟨27, by decide⟩ * 2^512 ≤ directLimit ⟨27, by decide⟩ * directDen ⟨27, by decide⟩) = true := by
  decide +kernel

set_option profiler true in
theorem walkLoad_t27 : finalWidths ⟨27, by decide⟩ = true := by
  decide +kernel

theorem finalRow_t27 : finalRow ⟨27, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_pos (by decide), directLoad_t27, walkLoad_t27]
  rfl

#print axioms directLoad_t27
#print axioms walkLoad_t27
#print axioms finalRow_t27
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
