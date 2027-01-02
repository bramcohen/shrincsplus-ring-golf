import SourceFinalCheck2752

/-! Single-load `decide +kernel` certificate for `t = 11` (`q = 12`), covering both direct
(`zeroNat`) and walk (`finalWidths`). Isolated in its own module for Linux RSS headroom. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

set_option profiler true in
theorem directLoad_t11 :
    decide (zeroNat ⟨11, by decide⟩ * 2^512 ≤ directLimit ⟨11, by decide⟩ * directDen ⟨11, by decide⟩) = true := by
  decide +kernel

set_option profiler true in
theorem walkLoad_t11 : finalWidths ⟨11, by decide⟩ = true := by
  decide +kernel

theorem finalRow_t11 : finalRow ⟨11, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_pos (by decide), directLoad_t11, walkLoad_t11]
  rfl

#print axioms directLoad_t11
#print axioms walkLoad_t11
#print axioms finalRow_t11
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
