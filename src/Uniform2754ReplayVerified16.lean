import Uniform2754ReplayVerified19
import Uniform2754Load16Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes16 : SizeBundle 16 := bundleOf Integer.Recover.Load16.sizeAll
theorem checkedValues16 : rowOK 15 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load16.result
  · exact Integer.Recover.Load16.W32.result
  · exact Integer.Recover.Load16.W64.result

open External.Final2754
theorem route16 : External.Final2754.Route 5299 := .fallback checkedSizes16 checkedValues16 checkedSizes19 checkedValues19
#print axioms route16
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
