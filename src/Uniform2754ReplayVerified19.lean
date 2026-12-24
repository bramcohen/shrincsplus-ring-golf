import Uniform2754FinalRouteType
import Uniform2754Load19Sizes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open _root_.Alias29
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000
theorem checkedSizes19 : SizeBundle 19 :=
  ⟨Integer.Recover.Load19.size1u16,
   Integer.Recover.Load19.size2u16,
   Integer.Recover.Load19.size3u16,
   Integer.Recover.Load19.size4u16,
   Integer.Recover.Load19.size5u16,
   Integer.Recover.Load19.size6u16,
   Integer.Recover.Load19.size7u16,
   Integer.Recover.Load19.size8u16,
   Integer.Recover.Load19.size9u16,
   Integer.Recover.Load19.size10u16,
   Integer.Recover.Load19.size10u32,
   Integer.Recover.Load19.size10u64⟩
theorem baseFits19w16 : baseFits 16 19 := by
  unfold baseFits
  rw [←Integer.Recover.Load19.B11]
  decide +kernel
theorem baseFits19w32 : baseFits 32 19 := by
  unfold baseFits
  rw [←Integer.Recover.Load19.W32.GK]
  decide +kernel
theorem baseFits19w64 : baseFits 64 19 := by
  unfold baseFits
  rw [←Integer.Recover.Load19.W64.GK]
  decide +kernel
theorem checkedValues19 : rowOK 18 := by
  intro k
  fin_cases k
  · exact ⟨baseFits19w16, Integer.Recover.Load19.result⟩
  · exact ⟨baseFits19w32, Integer.Recover.Load19.W32.result⟩
  · exact ⟨baseFits19w64, Integer.Recover.Load19.W64.result⟩

open External.Final2754
theorem route19 : External.Final2754.Route 5119 := .next checkedSizes19 checkedValues19
#print axioms route19
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
