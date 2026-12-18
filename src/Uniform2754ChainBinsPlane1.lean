import Uniform2754ChainBinsPlane
import Uniform2754SmallPlane1
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2400000
def line1 (x : ℕ) := (List.range 8).all fun y => slab 1 Dense.S1.data x y
theorem line1_0 : line1 0 = true := by decide +kernel
theorem line1_1 : line1 1 = true := by decide +kernel
theorem line1_2 : line1 2 = true := by decide +kernel
theorem line1_3 : line1 3 = true := by decide +kernel
theorem line1_4 : line1 4 = true := by decide +kernel
theorem line1_5 : line1 5 = true := by decide +kernel
theorem line1_6 : line1 6 = true := by decide +kernel
theorem line1_7 : line1 7 = true := by decide +kernel
theorem plane1 : checkedPlane 1 Dense.S1.data = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7].all line1 = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,line1_0,line1_1,line1_2,line1_3,line1_4,line1_5,line1_6,line1_7]
#print axioms plane1
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
