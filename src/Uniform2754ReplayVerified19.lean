import Uniform2754FinalRoutes
import Uniform2754Load19Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes19 : SizeBundle 19 := bundleOf Integer.Recover.Load19.sizeAll
theorem checkedValues19 : rowOK 18 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load19.result
  · exact Integer.Recover.Load19.W32.result
  · exact Integer.Recover.Load19.W64.result

open External.Final2754
theorem route19 : External.Final2754.Route 5119 := .next checkedSizes19 checkedValues19
#print axioms route19
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
