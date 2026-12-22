import Uniform2754ChainWarmProofAfterNine
import Uniform2754ChainWarmProofTraceLagHornerAnyQ10Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ11Load

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

theorem afterEleven : Funded 11 (939062982519/10^9) := by
  have h10 := afterNine.advance (q := 9) L10.load10
  have h11 := h10.advance (q := 10) L11.load11
  have cost : (936815578798/10^9 : ℚ) + (2562917908/10^9 - groupedCaps 9) +
      (7066327100/10^9 - groupedCaps 10) = 939062982519/10^9 := by decide +kernel
  rw [cost] at h11
  exact h11

#print axioms afterEleven
