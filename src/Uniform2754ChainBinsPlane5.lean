import Uniform2754ChainBinsPlane
import Uniform2754SmallPlane5
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2400000
def line5 (x : ℕ) := (List.range 9).all fun y => slab 5 Dense.S5.data x y
theorem line5_0 : line5 0 = true := by decide +kernel
theorem line5_1 : line5 1 = true := by decide +kernel
theorem line5_2 : line5 2 = true := by decide +kernel
theorem line5_3 : line5 3 = true := by decide +kernel
theorem line5_4 : line5 4 = true := by decide +kernel
theorem line5_5 : line5 5 = true := by decide +kernel
theorem line5_6 : line5 6 = true := by decide +kernel
theorem line5_7 : line5 7 = true := by decide +kernel
theorem line5_8 : line5 8 = true := by decide +kernel
theorem plane5 : checkedPlane 5 Dense.S5.data = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].all line5 = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,line5_0,line5_1,line5_2,line5_3,line5_4,line5_5,line5_6,line5_7,line5_8]
#print axioms plane5
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
