import Uniform2754ReplayVerified15
import Uniform2754ReplaySeven
import Uniform2754Load21Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes21 : SizeBundle 21 :=
  ⟨Integer.Recover.Load21.size1u16,
   Integer.Recover.Load21.size2u16,
   Integer.Recover.Load21.size3u16,
   Integer.Recover.Load21.size4u16,
   Integer.Recover.Load21.size5u16,
   Integer.Recover.Load21.size6u16,
   Integer.Recover.Load21.size7u16,
   Integer.Recover.Load21.size8u16,
   Integer.Recover.Load21.size9u16,
   Integer.Recover.Load21.size10u16,
   Integer.Recover.Load21.size10u32,
   Integer.Recover.Load21.size10u64⟩
theorem baseFits21w16 : baseFits 16 21 := by
  unfold baseFits
  rw [←Integer.Recover.Load21.B11]
  decide +kernel
theorem baseFits21w32 : baseFits 32 21 := by
  unfold baseFits
  rw [←Integer.Recover.Load21.W32.GK]
  decide +kernel
theorem baseFits21w64 : baseFits 64 21 := by
  unfold baseFits
  rw [←Integer.Recover.Load21.W64.GK]
  decide +kernel
theorem checkedValues21 : rowOK 20 := by
  intro k
  fin_cases k
  · exact ⟨baseFits21w16, Integer.Recover.Load21.result⟩
  · exact ⟨baseFits21w32, Integer.Recover.Load21.W32.result⟩
  · exact ⟨baseFits21w64, Integer.Recover.Load21.W64.result⟩

theorem route21 : replayOK seven :=
  sevenOK checkedSizes21 checkedValues21 route15
#print axioms route21
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
