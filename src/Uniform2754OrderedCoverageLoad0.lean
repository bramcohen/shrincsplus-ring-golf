import Uniform2754OrderedCoverage

namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem coverageB_0 : coverageB 0 = true := by decide +kernel
theorem coverageAt_0 : CoverageAt 0 := coverageB_sound coverageB_0

#print axioms coverageB_0
#print axioms coverageAt_0

end Uniform2754.PriceBridge
