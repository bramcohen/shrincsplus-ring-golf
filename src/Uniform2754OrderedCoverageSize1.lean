import Uniform2754OrderedMenuOfCoverage

namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem sizeCoverageAt_1 : SizeCoverageAt 1 := by decide +kernel

#print axioms sizeCoverageAt_1

end Uniform2754.PriceBridge
