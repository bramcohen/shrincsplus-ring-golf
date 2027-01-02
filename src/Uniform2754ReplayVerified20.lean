import Uniform2754ReplayVerified16
import Uniform2754ReplayFive
import Uniform2754Load20Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes20 : SizeBundle 20 := bundleOf Integer.Recover.Load20.sizeAll
theorem checkedValues20 : rowOK 19 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load20.result
  · exact Integer.Recover.Load20.W32.result
  · exact Integer.Recover.Load20.W64.result

theorem route20 : replayOK five :=
  fiveOK checkedSizes20 checkedValues20 checkedSizes16 checkedValues16 checkedSizes19 checkedValues19
#print axioms route20
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
