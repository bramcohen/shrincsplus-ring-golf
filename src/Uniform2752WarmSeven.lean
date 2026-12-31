import Uniform2752WarmTickets
import Uniform2754ChainWarmProofFiveTightPrice
import Uniform2754ChainWarmProofSixPrice
import Uniform2754ChainWarmProofSevenPackedPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Tickets
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

theorem afterSevenTickets : Funded 7 (936621657791 / 10^9) := by
  have h5 := afterFour.advance (q := (4 : Fin 28)) FiveTightPool.loadFiveTight
  have h6 := h5.advance (q := (5 : Fin 28)) SixPool.loadSix
  have h7 := h6.advance (q := (6 : Fin 28)) SevenPool.Packed.loadSeven
  have cost : (931712105248/10^9 : ℚ) +
      (362714329/10^9 - groupedCaps 4) + (670876215/10^9 - groupedCaps 5) +
      (3953141624/10^9 - groupedCaps 6) = 936621657791/10^9 := by decide +kernel
  rw [cost] at h7
  exact h7

#print axioms afterSevenTickets

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Tickets
