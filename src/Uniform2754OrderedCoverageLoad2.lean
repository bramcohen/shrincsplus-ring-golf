import Uniform2754OrderedCoverage

namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem coverageB_2 : coverageB 2 = true := by decide +kernel
theorem coverageAt_2 : CoverageAt 2 := coverageB_sound coverageB_2

#print axioms coverageB_2
#print axioms coverageAt_2

end Uniform2754.PriceBridge
