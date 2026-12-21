import Uniform2754OrderedCoverage
import Uniform2754OrderedMenuOfCoverage
/-!
UNTESTED (not built by the author), and it may FAIL: this is the evaluation of `Coverage` on the archived table.
If it fails, the table does not project every cell with load 54..73 at dates 27..32, and the ordered menu needs a
higher load cap for them (or those rows must be added).  Kept apart from `OrderedCoverage` so the failure is
isolated.  Consumer: closes the load side of the `menu` hypothesis for `j = 26..31` if it holds.

No `sorry`.
-/
namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem coverageB_0 : coverageB 0 = true := by decide +kernel
theorem coverageAt_0 : CoverageAt 0 := coverageB_sound coverageB_0
theorem coverageB_1 : coverageB 1 = true := by decide +kernel
theorem coverageAt_1 : CoverageAt 1 := coverageB_sound coverageB_1
theorem coverageB_2 : coverageB 2 = true := by decide +kernel
theorem coverageAt_2 : CoverageAt 2 := coverageB_sound coverageB_2

theorem coverage_holds : Coverage := by
  intro k
  fin_cases k
  · exact coverageAt_0
  · exact coverageAt_1
  · exact coverageAt_2

theorem sizeCoverageAt_0 : SizeCoverageAt 0 := by decide +kernel
theorem sizeCoverageAt_1 : SizeCoverageAt 1 := by decide +kernel
theorem sizeCoverageAt_2 : SizeCoverageAt 2 := by decide +kernel

theorem size_coverage_holds : SizeCoverage := by
  intro k
  fin_cases k
  · exact sizeCoverageAt_0
  · exact sizeCoverageAt_1
  · exact sizeCoverageAt_2

#print axioms coverageB_0
#print axioms coverageB_1
#print axioms coverageB_2
#print axioms coverageAt_0
#print axioms coverageAt_1
#print axioms coverageAt_2
#print axioms coverage_holds
#print axioms sizeCoverageAt_0
#print axioms sizeCoverageAt_1
#print axioms sizeCoverageAt_2
#print axioms size_coverage_holds

end Uniform2754.PriceBridge
