import Uniform2754SmallPlane
import Uniform2754SmallPlane1
namespace Uniform2754.Small.Packed.Dense.S1
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
theorem row0 : replay 1 8 data 0 = true := by decide +kernel
theorem row1 : replay 1 8 data 1 = true := by decide +kernel
theorem row2 : replay 1 8 data 2 = true := by decide +kernel
theorem row3 : replay 1 8 data 3 = true := by decide +kernel
theorem row4 : replay 1 8 data 4 = true := by decide +kernel
theorem row5 : replay 1 8 data 5 = true := by decide +kernel
theorem row6 : replay 1 8 data 6 = true := by decide +kernel
theorem row7 : replay 1 8 data 7 = true := by decide +kernel
theorem row8 : replay 1 8 data 8 = true := by decide +kernel
theorem passed (k : ℕ) (hk : k ≤ 8) : replay 1 8 data k = true := by
  interval_cases k
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
#print axioms passed
end Uniform2754.Small.Packed.Dense.S1
