import SourceFinalCheck2752

/-! Single-load `decide +kernel` certificate for `t = 16` (`q = 17`), covering both direct
(`zeroNat`) and walk (`finalWidths`). Isolated in its own module for Linux RSS headroom. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem directLoad_t16 :
    decide (zeroNat ⟨16, by decide⟩ * 2^512 ≤ directLimit ⟨16, by decide⟩ * directDen ⟨16, by decide⟩) = true := by
  decide +kernel

set_option profiler true in
theorem walkLoad_t16 : finalWidths ⟨16, by decide⟩ = true := by
  decide +kernel

theorem finalRow_t16 : finalRow ⟨16, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_pos (by decide), directLoad_t16, walkLoad_t16]
  rfl

#print axioms directLoad_t16
#print axioms walkLoad_t16
#print axioms finalRow_t16
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
