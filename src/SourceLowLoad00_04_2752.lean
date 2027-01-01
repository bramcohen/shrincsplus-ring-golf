import SourceFinalCheck2752

/-! Per-load `finalRow` certificates for `t = 0..4` (`q = 1..5`, no `finalWidths`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem finalRow_t00 : finalRow ⟨0, by decide⟩ = true := by
  unfold finalRow
  rw [if_neg (by decide), if_neg (by decide)]
  rfl

theorem finalRow_t01 : finalRow ⟨1, by decide⟩ = true := by
  unfold finalRow
  rw [if_neg (by decide), if_neg (by decide)]
  rfl

theorem directLoad_t02 :
    decide (zeroNat ⟨2, by decide⟩ * 2^512 ≤ directLimit ⟨2, by decide⟩ * directDen ⟨2, by decide⟩) = true := by
  decide +kernel

theorem finalRow_t02 : finalRow ⟨2, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_neg (by decide), directLoad_t02]
  rfl

theorem directLoad_t03 :
    decide (zeroNat ⟨3, by decide⟩ * 2^512 ≤ directLimit ⟨3, by decide⟩ * directDen ⟨3, by decide⟩) = true := by
  decide +kernel

theorem finalRow_t03 : finalRow ⟨3, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_neg (by decide), directLoad_t03]
  rfl

theorem directLoad_t04 :
    decide (zeroNat ⟨4, by decide⟩ * 2^512 ≤ directLimit ⟨4, by decide⟩ * directDen ⟨4, by decide⟩) = true := by
  decide +kernel

theorem finalRow_t04 : finalRow ⟨4, by decide⟩ = true := by
  unfold finalRow
  rw [if_pos (by decide), if_neg (by decide), directLoad_t04]
  rfl

#print axioms finalRow_t00
#print axioms finalRow_t01
#print axioms finalRow_t02
#print axioms finalRow_t03
#print axioms finalRow_t04
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
