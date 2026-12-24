import Uniform2754ReplayVerified19
import Uniform2754Load16Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes16 : SizeBundle 16 :=
  ⟨Integer.Recover.Load16.size1u16,
   Integer.Recover.Load16.size2u16,
   Integer.Recover.Load16.size3u16,
   Integer.Recover.Load16.size4u16,
   Integer.Recover.Load16.size5u16,
   Integer.Recover.Load16.size6u16,
   Integer.Recover.Load16.size7u16,
   Integer.Recover.Load16.size8u16,
   Integer.Recover.Load16.size9u16,
   Integer.Recover.Load16.size10u16,
   Integer.Recover.Load16.size10u32,
   Integer.Recover.Load16.size10u64⟩
theorem baseFits16w16 : baseFits 16 16 := by
  unfold baseFits
  rw [←Integer.Recover.Load16.B11]
  decide +kernel
theorem baseFits16w32 : baseFits 32 16 := by
  unfold baseFits
  rw [←Integer.Recover.Load16.W32.GK]
  decide +kernel
theorem baseFits16w64 : baseFits 64 16 := by
  unfold baseFits
  rw [←Integer.Recover.Load16.W64.GK]
  decide +kernel
theorem checkedValues16 : rowOK 15 := by
  intro k
  fin_cases k
  · exact ⟨baseFits16w16, Integer.Recover.Load16.result⟩
  · exact ⟨baseFits16w32, Integer.Recover.Load16.W32.result⟩
  · exact ⟨baseFits16w64, Integer.Recover.Load16.W64.result⟩

open External.Final2754
theorem route16 : External.Final2754.Route 5299 := .fallback checkedSizes16 checkedValues16 checkedSizes19 checkedValues19
#print axioms route16
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
