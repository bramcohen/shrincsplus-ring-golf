import Uniform2754ChainBinsPlane
import Uniform2754SmallPlane2
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2400000
def line2 (x : ℕ) := (List.range 8).all fun y => slab 2 Dense.S2.data x y
theorem line2_0 : line2 0 = true := by decide +kernel
theorem line2_1 : line2 1 = true := by decide +kernel
theorem line2_2 : line2 2 = true := by decide +kernel
theorem line2_3 : line2 3 = true := by decide +kernel
theorem line2_4 : line2 4 = true := by decide +kernel
theorem line2_5 : line2 5 = true := by decide +kernel
theorem line2_6 : line2 6 = true := by decide +kernel
theorem line2_7 : line2 7 = true := by decide +kernel
theorem plane2 : checkedPlane 2 Dense.S2.data = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7].all line2 = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,line2_0,line2_1,line2_2,line2_3,line2_4,line2_5,line2_6,line2_7]
#print axioms plane2
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
