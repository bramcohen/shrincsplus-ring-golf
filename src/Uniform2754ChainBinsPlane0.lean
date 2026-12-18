import Uniform2754ChainBinsPlane
import Uniform2754SmallPlane0
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2400000
def line0 (x : ℕ) := (List.range 9).all fun y => slab 0 Dense.S0.data x y
theorem line0_0 : line0 0 = true := by decide +kernel
theorem line0_1 : line0 1 = true := by decide +kernel
theorem line0_2 : line0 2 = true := by decide +kernel
theorem line0_3 : line0 3 = true := by decide +kernel
theorem line0_4 : line0 4 = true := by decide +kernel
theorem line0_5 : line0 5 = true := by decide +kernel
theorem line0_6 : line0 6 = true := by decide +kernel
theorem line0_7 : line0 7 = true := by decide +kernel
theorem line0_8 : line0 8 = true := by decide +kernel
theorem plane0 : checkedPlane 0 Dense.S0.data = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].all line0 = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,line0_0,line0_1,line0_2,line0_3,line0_4,line0_5,line0_6,line0_7,line0_8]
#print axioms plane0
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
