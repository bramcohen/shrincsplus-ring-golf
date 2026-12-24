import Uniform2754ReplayVerified22
import Uniform2754ReplayTen
import Uniform2754Load23Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes23 : SizeBundle 23 :=
  ⟨Integer.Recover.Load23.size1u16,
   Integer.Recover.Load23.size2u16,
   Integer.Recover.Load23.size3u16,
   Integer.Recover.Load23.size4u16,
   Integer.Recover.Load23.size5u16,
   Integer.Recover.Load23.size6u16,
   Integer.Recover.Load23.size7u16,
   Integer.Recover.Load23.size8u16,
   Integer.Recover.Load23.size9u16,
   Integer.Recover.Load23.size10u16,
   Integer.Recover.Load23.size10u32,
   Integer.Recover.Load23.size10u64⟩
theorem checkedValues23 : rowOK 22 := by
  intro k
  fin_cases k
  · exact Integer.Recover.Load23.result
  · exact Integer.Recover.Load23.W32.result
  · exact Integer.Recover.Load23.W64.result

theorem route23 : replayOK ten :=
  tenOK checkedSizes23 checkedValues23 route22
#print axioms route23
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
