import Uniform2754ReplayVerified20
import Uniform2754ReplaySeven
import Uniform2754Load15Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes15 : SizeBundle 15 := bundleOf Integer.Recover.Load15.sizeAll
theorem checkedValues15 : rowOK 14 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load15.result
  · exact Integer.Recover.Load15.W32.result
  · exact Integer.Recover.Load15.W64.result

theorem route15 : replayOK six :=
  sixOK checkedSizes15 checkedValues15 route20
#print axioms route15
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
