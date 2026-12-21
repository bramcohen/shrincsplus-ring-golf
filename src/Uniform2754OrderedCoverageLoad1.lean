import Uniform2754OrderedCoverage

namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem coverageB_1 : coverageB 1 = true := by decide +kernel
theorem coverageAt_1 : CoverageAt 1 := coverageB_sound coverageB_1

#print axioms coverageB_1
#print axioms coverageAt_1

end Uniform2754.PriceBridge
