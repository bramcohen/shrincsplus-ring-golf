import Uniform2754ChainBinsPlane
import Uniform2754SmallPlane4
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2400000
def line4 (x : ℕ) := (List.range 10).all fun y => slab 4 Dense.S4.data x y
theorem line4_0 : line4 0 = true := by decide +kernel
theorem line4_1 : line4 1 = true := by decide +kernel
theorem line4_2 : line4 2 = true := by decide +kernel
theorem line4_3 : line4 3 = true := by decide +kernel
theorem line4_4 : line4 4 = true := by decide +kernel
theorem line4_5 : line4 5 = true := by decide +kernel
theorem line4_6 : line4 6 = true := by decide +kernel
theorem line4_7 : line4 7 = true := by decide +kernel
theorem line4_8 : line4 8 = true := by decide +kernel
theorem line4_9 : line4 9 = true := by decide +kernel
theorem plane4 : checkedPlane 4 Dense.S4.data = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].all line4 = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,line4_0,line4_1,line4_2,line4_3,line4_4,line4_5,line4_6,line4_7,line4_8,line4_9]
#print axioms plane4
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
