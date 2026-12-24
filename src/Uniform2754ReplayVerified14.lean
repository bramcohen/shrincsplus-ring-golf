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
theorem baseFits14w16 : baseFits 16 14 := by
  unfold baseFits
  rw [←Integer.Recover.Load14.B11]
  decide +kernel
theorem baseFits14w32 : baseFits 32 14 := by
  unfold baseFits
  rw [←Integer.Recover.Load14.W32.GK]
  decide +kernel
theorem baseFits14w64 : baseFits 64 14 := by
  unfold baseFits
  rw [←Integer.Recover.Load14.W64.GK]
  decide +kernel
theorem checkedValues14 : rowOK 13 := by
  intro k
  fin_cases k
  · exact ⟨baseFits14w16, Integer.Recover.Load14.result⟩
  · exact ⟨baseFits14w32, Integer.Recover.Load14.W32.result⟩
  · exact ⟨baseFits14w64, Integer.Recover.Load14.W64.result⟩

theorem route14 : replayOK eight :=
  eightOK checkedSizes14 checkedValues14 route21
#print axioms route14
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
