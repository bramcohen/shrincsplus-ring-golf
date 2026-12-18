import Uniform2754ChainBinsPlane
import Uniform2754SmallPlane3
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 2400000
def line3 (x : ℕ) := (List.range 8).all fun y => slab 3 Dense.S3.data x y
theorem line3_0 : line3 0 = true := by decide +kernel
theorem line3_1 : line3 1 = true := by decide +kernel
theorem line3_2 : line3 2 = true := by decide +kernel
theorem line3_3 : line3 3 = true := by decide +kernel
theorem line3_4 : line3 4 = true := by decide +kernel
theorem line3_5 : line3 5 = true := by decide +kernel
theorem line3_6 : line3 6 = true := by decide +kernel
theorem line3_7 : line3 7 = true := by decide +kernel
theorem plane3 : checkedPlane 3 Dense.S3.data = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7].all line3 = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,line3_0,line3_1,line3_2,line3_3,line3_4,line3_5,line3_6,line3_7]
#print axioms plane3
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
