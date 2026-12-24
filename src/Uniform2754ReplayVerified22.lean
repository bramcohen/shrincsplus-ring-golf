import Uniform2754ReplayVerified14
import Uniform2754ReplayNine
import Uniform2754Load22Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes22 : SizeBundle 22 :=
  ⟨Integer.Recover.Load22.size1u16,
   Integer.Recover.Load22.size2u16,
   Integer.Recover.Load22.size3u16,
   Integer.Recover.Load22.size4u16,
   Integer.Recover.Load22.size5u16,
   Integer.Recover.Load22.size6u16,
   Integer.Recover.Load22.size7u16,
   Integer.Recover.Load22.size8u16,
   Integer.Recover.Load22.size9u16,
   Integer.Recover.Load22.size10u16,
   Integer.Recover.Load22.size10u32,
   Integer.Recover.Load22.size10u64⟩
theorem checkedValues22 : rowOK 21 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load22.result
  · exact Integer.Recover.Load22.W32.result
  · exact Integer.Recover.Load22.W64.result

theorem route22 : replayOK nine :=
  nineOK checkedSizes22 checkedValues22 route14
#print axioms route22
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
