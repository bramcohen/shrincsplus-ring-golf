import Uniform2754ReplayVerified15
import Uniform2754ReplaySeven
import Uniform2754Load21Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes21 : SizeBundle 21 := bundleOf Integer.Recover.Load21.sizeAll
theorem checkedValues21 : rowOK 20 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load21.result
  · exact Integer.Recover.Load21.W32.result
  · exact Integer.Recover.Load21.W64.result

theorem route21 : replayOK seven :=
  sevenOK checkedSizes21 checkedValues21 route15
#print axioms route21
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
