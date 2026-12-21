import Uniform2754OrderedCoverageLoad0
import Uniform2754OrderedCoverageLoad1
import Uniform2754OrderedCoverageLoad2
import Uniform2754OrderedCoverageSize0
import Uniform2754OrderedCoverageSize1
import Uniform2754OrderedCoverageSize2

/- Separate the kernel evaluations by class and bound. Class 2 also needs
   two load ranges for the size bound to keep each evaluation within budget. -/
namespace Uniform2754.PriceBridge

theorem coverage_holds : Coverage := by
  intro k
  fin_cases k
  · exact coverageAt_0
  · exact coverageAt_1
  · exact coverageAt_2

theorem size_coverage_holds : SizeCoverage := by
  intro k
  fin_cases k
  · exact sizeCoverageAt_0
  · exact sizeCoverageAt_1
  · exact sizeCoverageAt_2

#print axioms coverage_holds
#print axioms size_coverage_holds

end Uniform2754.PriceBridge
