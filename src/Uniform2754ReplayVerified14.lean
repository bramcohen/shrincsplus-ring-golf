import Uniform2754ReplayVerified21
import Uniform2754ReplayEight
import Uniform2754Load14Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes14 : SizeBundle 14 :=
  ⟨Integer.Recover.Load14.size1u16,
   Integer.Recover.Load14.size2u16,
   Integer.Recover.Load14.size3u16,
   Integer.Recover.Load14.size4u16,
   Integer.Recover.Load14.size5u16,
   Integer.Recover.Load14.size6u16,
   Integer.Recover.Load14.size7u16,
   Integer.Recover.Load14.size8u16,
   Integer.Recover.Load14.size9u16,
   Integer.Recover.Load14.size10u16,
   Integer.Recover.Load14.size10u32,
   Integer.Recover.Load14.size10u64⟩
theorem checkedValues14 : rowOK 13 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load14.result
  · exact Integer.Recover.Load14.W32.result
  · exact Integer.Recover.Load14.W64.result

theorem route14 : replayOK eight :=
  eightOK checkedSizes14 checkedValues14 route21
#print axioms route14
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
