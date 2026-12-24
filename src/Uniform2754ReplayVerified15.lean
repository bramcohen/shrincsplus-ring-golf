import Uniform2754ReplayVerified20
import Uniform2754ReplaySeven
import Uniform2754Load15Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes15 : SizeBundle 15 :=
  ⟨Integer.Recover.Load15.size1u16,
   Integer.Recover.Load15.size2u16,
   Integer.Recover.Load15.size3u16,
   Integer.Recover.Load15.size4u16,
   Integer.Recover.Load15.size5u16,
   Integer.Recover.Load15.size6u16,
   Integer.Recover.Load15.size7u16,
   Integer.Recover.Load15.size8u16,
   Integer.Recover.Load15.size9u16,
   Integer.Recover.Load15.size10u16,
   Integer.Recover.Load15.size10u32,
   Integer.Recover.Load15.size10u64⟩
theorem baseFits15w16 : baseFits 16 15 := by
  unfold baseFits
  rw [←Integer.Recover.Load15.B11]
  decide +kernel
theorem baseFits15w32 : baseFits 32 15 := by
  unfold baseFits
  rw [←Integer.Recover.Load15.W32.GK]
  decide +kernel
theorem baseFits15w64 : baseFits 64 15 := by
  unfold baseFits
  rw [←Integer.Recover.Load15.W64.GK]
  decide +kernel
theorem checkedValues15 : rowOK 14 := by
  intro k
  fin_cases k
  · exact ⟨baseFits15w16, Integer.Recover.Load15.result⟩
  · exact ⟨baseFits15w32, Integer.Recover.Load15.W32.result⟩
  · exact ⟨baseFits15w64, Integer.Recover.Load15.W64.result⟩

theorem route15 : replayOK six :=
  sixOK checkedSizes15 checkedValues15 route20
#print axioms route15
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
