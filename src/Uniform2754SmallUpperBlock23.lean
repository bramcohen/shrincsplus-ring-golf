import Uniform2754SmallUpper230
import Uniform2754SmallUpper231
import Uniform2754SmallUpper232
import Uniform2754SmallUpper233
import Uniform2754SmallUpper234
import Uniform2754SmallUpper235
import Uniform2754SmallUpper236
import Uniform2754SmallUpper237
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w23 : whole 2 3 = goal 2 3 := by
  change stack 3 [band 2 3 0,band 2 3 1,band 2 3 2,band 2 3 3,band 2 3 4,band 2 3 5,band 2 3 6,band 2 3 7] = _
  rw [b230,b231,b232,b233,b234,b235,b236,b237]
  decide +kernel
#print axioms w23
end Uniform2754.Small.Digits.Upper
