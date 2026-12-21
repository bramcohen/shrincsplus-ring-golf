import Uniform2754OrderedCoverageSize2Low

namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem sizeRowsTwoHigh : ∀ i < 38, sizeRowTwo (60 + i) := by decide +kernel

theorem sizeCoverageAt_2 : SizeCoverageAt 2 := by
  intro i hi
  change sizeRowTwo i
  by_cases h : i < 60
  · exact sizeRowsTwoLow i h
  have q := sizeRowsTwoHigh (i - 60) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 60 ≤ i)] at q

#print axioms sizeRowsTwoHigh
#print axioms sizeCoverageAt_2

end Uniform2754.PriceBridge
