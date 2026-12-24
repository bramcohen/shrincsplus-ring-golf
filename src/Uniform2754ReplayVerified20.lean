import Uniform2754ReplayVerified16
import Uniform2754ReplayFive
import Uniform2754Load20Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes20 : SizeBundle 20 :=
  ⟨Integer.Recover.Load20.size1u16,
   Integer.Recover.Load20.size2u16,
   Integer.Recover.Load20.size3u16,
   Integer.Recover.Load20.size4u16,
   Integer.Recover.Load20.size5u16,
   Integer.Recover.Load20.size6u16,
   Integer.Recover.Load20.size7u16,
   Integer.Recover.Load20.size8u16,
   Integer.Recover.Load20.size9u16,
   Integer.Recover.Load20.size10u16,
   Integer.Recover.Load20.size10u32,
   Integer.Recover.Load20.size10u64⟩
theorem baseFits20w16 : baseFits 16 20 := by
  unfold baseFits
  rw [←Integer.Recover.Load20.B11]
  decide +kernel
theorem baseFits20w32 : baseFits 32 20 := by
  unfold baseFits
  rw [←Integer.Recover.Load20.W32.GK]
  decide +kernel
theorem baseFits20w64 : baseFits 64 20 := by
  unfold baseFits
  rw [←Integer.Recover.Load20.W64.GK]
  decide +kernel
theorem checkedValues20 : rowOK 19 := by
  intro k
  fin_cases k
  · exact ⟨baseFits20w16, Integer.Recover.Load20.result⟩
  · exact ⟨baseFits20w32, Integer.Recover.Load20.W32.result⟩
  · exact ⟨baseFits20w64, Integer.Recover.Load20.W64.result⟩

theorem route20 : replayOK five :=
  fiveOK checkedSizes20 checkedValues20 checkedSizes16 checkedValues16 checkedSizes19 checkedValues19
#print axioms route20
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
